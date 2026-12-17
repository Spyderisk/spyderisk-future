{-# LANGUAGE DataKinds #-}

-- | __The causal model, read from the Turtle a generation run writes.__
--
-- Two graphs go in — the domain model's Turtle (a structural and a causal part, read as one graph) and the generated
-- @causal_model.ttl@ — and what comes out is the model half of an exchange
-- file as 'Declarations', plus the two statements the value half carries: each
-- class's population and which classes are correlated.  'Declarations' are
-- what 'Spyderisk.Exchange.Model.buildExchange' builds the typed graphs from,
-- so the model that results is the one a file with the same declarations
-- would have given.
--
-- == The mapping
--
-- In the table, a /domain type/ is a subject of the domain graph outside the
-- core namespace that has a core kind (below); /class/ is a node of the causal
-- model; @tok(x)@ is a name made from an IRI by 'tokenName'.
--
-- @
--   RDF                                                  declaration
--   ---------------------------------------------------  ---------------------------------
--   domain type T of core kind K                         type   tok(T) K
--   (B undermines W), both domain types                  arrow  undermines__tok(B)__tok(W)
--                                                               B W UnderminesEdge
--   class C, subClassOf a domain type T                  class  tok(C) tok(T)
--   (CS has_control X)                                   edge   hasControl__tok(CS)__tok(X)
--                                                               hasControl CS X
--   (Th caused_by_failure CS)                            edge   causedByFailure__.. CausedByEdge
--   (Th triggered_by CS)                                 edge   triggeredBy__..     TriggeredByEdge
--   (Th has_role R), (R role_has_cause X), X not a CS    edge   causedBy__..        CausedByEdge
--   (Th has_role R), (R role_has_effect X)               edge   induces__..         InducesEdge
--   behaviour B, attribute W of one asset prefix,        edge   undermines__..      UnderminesEdge
--     B undermines W as types
--   C cardinality Singleton | NonSingleton               population PSingleton | PMany
--   C population_correlation Correlated                  correlated
-- @
--
-- A /core kind/ is found from the class hierarchy of the two graphs together:
-- the first of @Threat@, @AssetBehaviour@, @AssetTrustworthiness@,
-- @AssetControl@, @ControlStrategy@ (in the core namespace) among a type's
-- superclasses and itself.  An edge's domain relation is declared on first use,
-- named @rel__tok(sourceType)__tok(targetType)@.
--
-- A population or a correlation is read only on a class an edge touches, since
-- the calculator reads no other; a correlation only on a class that is neither
-- a threat nor a behaviour, since only an exogenous class's population is read
-- that way.  Assets, @involves@ and roles are not read.
--
-- Anything the mapping does not name is ignored, with two exceptions, both
-- reported: a class with more than one direct domain type, since the reading
-- would otherwise depend on the order of the file; and a predicate in the core
-- namespace that the mapping neither reads nor knowingly passes over
-- ('crUnread'), since that is what a misspelt one looks like.
module Spyderisk.Turtle.Causal
  ( CausalReading(..)
  , Cardinality(..)
  , readCausal
  , tokenName
  , localName
  ) where

import Control.Monad (forM_, when)
import Control.Monad.State.Strict
import Data.List (find, isPrefixOf, isSuffixOf, nub, sort)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (fromMaybe, isJust)
import qualified Data.Set as Set
import Data.Set (Set)

import Math.TypedGraph (EdgeId(..), NodeId(..))
import Spyderisk.Exchange.Model (Declarations(..))
import Spyderisk.Exchange.Syntax (Defect(..))
import Spyderisk.Model.Core
       ( assetBehaviourNode, assetControlNode, assetTWAttributeNode
       , causedByEdge, controlStrategyNode, hasControlEdge, inducesEdge
       , threatNode, triggeredByEdge, underminesEdge )
import Spyderisk.Model.Sort (Eid(..), Nid(..), Sort(..))
import Spyderisk.Turtle.Graph

-- | A class's declared cardinality.
data Cardinality = Singleton | NonSingleton
  deriving (Eq, Ord, Show)

-- | What a causal model in Turtle says.
data CausalReading = CausalReading
  { crDeclarations :: Declarations
  , crPopulations  :: Map String Cardinality
    -- ^ By class name; only classes an edge touches, and only those that
    -- declare a cardinality.
  , crCorrelated   :: Set String
    -- ^ By class name.
  , crUnread       :: [String]
    -- ^ Every predicate of the causal graph in the core namespace that the
    -- mapping neither reads nor knowingly passes over, by IRI.  A misspelt
    -- predicate lands here and nowhere else.
  } deriving (Show)

-- ---------------------------------------------------------------------------
-- Vocabulary

score, rdfsSubClassOf :: String
score = "http://ontology.spyderisk.org/ns/core#"
rdfsSubClassOf = "http://www.w3.org/2000/01/rdf-schema#subClassOf"

sc :: String -> String
sc = (score ++)

coreParents :: [(String, String)]
coreParents =
  [ (sc "Threat",               kind threatNode)
  , (sc "AssetBehaviour",       kind assetBehaviourNode)
  , (sc "AssetTrustworthiness", kind assetTWAttributeNode)
  , (sc "AssetControl",         kind assetControlNode)
  , (sc "ControlStrategy",      kind controlStrategyNode)
  ]

kind :: Nid 'Core -> String
kind n = let NodeId k = unNid n in k

edgeKind :: Eid 'Core -> String
edgeKind e = let EdgeId k = unEid e in k

-- ---------------------------------------------------------------------------
-- Names

-- | The part of an IRI a name is made from: after the last @#@; or for the
-- generated @urn:threatclass:@ and @urn:role:@ IRIs the rest, with @:@ as @-@;
-- or after the last @/@.
localName :: String -> String
localName iri
  | '#' `elem` iri                    = afterLast '#' iri
  | "urn:threatclass:" `isPrefixOf` iri = map colon (drop (length "urn:threatclass:") iri)
  | "urn:role:" `isPrefixOf` iri      = "role-" ++ map colon (drop (length "urn:role:") iri)
  | '/' `elem` iri                    = afterLast '/' iri
  | otherwise                         = iri
  where
    colon c = if c == ':' then '-' else c
    afterLast ch = reverse . takeWhile (/= ch) . reverse

-- | 'localName', as one token: spaces become underscores.
tokenName :: String -> String
tokenName = map (\c -> if c == ' ' then '_' else c) . localName

-- ---------------------------------------------------------------------------
-- The reading

data St = St
  { stArrows    :: Map String (String, String, String)
  , stClasses   :: Map String String            -- class name -> type name
  , stEdges     :: Map String (String, String, String)
  , stClassType :: Map String String            -- class IRI -> domain type IRI
  , stClassKind :: Map String String            -- class IRI -> core kind
  , stProblems  :: [Defect]
  }

type M = State St

-- | Read a causal model from the domain graph and the causal graph.
--
-- \(O(n \log n)\) for \(n\) triples.
readCausal :: Graph -> Graph -> Either [Defect] CausalReading
readCausal domainG causalG
  | null (stProblems final) = Right reading
  | otherwise               = Left (reverse (stProblems final))
  where
    merged = domainG <> causalG

    direct :: Map String (Set String)
    direct = Map.fromListWith Set.union
      [ (s, Set.singleton o) | (Iri s, Iri o) <- pairsOf merged rdfsSubClassOf ]

    supers :: String -> Set String
    supers x = go Set.empty (Set.toList (Map.findWithDefault Set.empty x direct))
      where
        go seen [] = seen
        go seen (y : ys)
          | Set.member y seen = go seen ys
          | otherwise = go (Set.insert y seen)
                           (Set.toList (Map.findWithDefault Set.empty y direct) ++ ys)

    coreKindFor :: String -> Maybe String
    coreKindFor iri =
      let ps = Set.insert iri (supers iri)
      in case [ k | (p, k) <- coreParents, Set.member p ps ] of
           (k : _) -> Just k
           []      -> Nothing

    domainTypes :: Map String String
    domainTypes = Map.fromList
      [ (s, k) | Iri s <- allSubjects domainG
      , not (score `isPrefixOf` s)
      , Just k <- [coreKindFor s] ]

    isThreat = (== Just (kind threatNode)) . flip Map.lookup domainTypes

    underminesPairs :: [(String, String)]
    underminesPairs = nub
      [ (b, w) | (Iri b, Iri w) <- pairsOf domainG (sc "undermines")
      , Map.member b domainTypes, Map.member w domainTypes ]

    initial = St
      { stArrows = Map.fromList
          [ (undermName b w, (tokenName b, tokenName w, edgeKind underminesEdge))
          | (b, w) <- underminesPairs ]
      , stClasses = Map.empty, stEdges = Map.empty
      , stClassType = Map.empty, stClassKind = Map.empty, stProblems = [] }

    undermName b w = "undermines__" ++ tokenName b ++ "__" ++ tokenName w

    -- Declare a class if it has a domain type; its name, or Nothing.
    ensureClass :: String -> M (Maybe String)
    ensureClass ci = do
      st <- get
      if Map.member ci (stClassType st) then pure (Just (tokenName ci)) else do
        let cands  = [ p | p <- Set.toAscList (supers ci), Map.member p domainTypes ]
            typed  = [ p | p <- iris (objectsOf domainG ci rdfsSubClassOf
                                        <> objectsOf causalG ci rdfsSubClassOf)
                         , Map.member p domainTypes ]
        case (cands, typed) of
          ([], _) -> pure Nothing
          (_, ts@(_ : _ : _)) -> do
            problem ("the class " ++ ci ++ " has several direct domain types: "
                       ++ unwords ts)
            pure Nothing
          (c : _, _) -> do
            let dt = case typed of (t : _) -> t; [] -> c
                k  = domainTypes Map.! dt
            modify' $ \s -> s
              { stClasses   = Map.insertWith (\_ old -> old) (tokenName ci) (tokenName dt) (stClasses s)
              , stClassType = Map.insert ci dt (stClassType s)
              , stClassKind = Map.insert ci k (stClassKind s) }
            pure (Just (tokenName ci))

    problem msg = modify' $ \s -> s { stProblems = Defect 0 "" msg : stProblems s }

    dtypeOf ci = gets ((Map.! ci) . stClassType)
    kindOf ci  = gets (Map.lookup ci . stClassKind)

    ensureArrow rel sd td ek = do
      let name = rel ++ "__" ++ tokenName sd ++ "__" ++ tokenName td
      modify' $ \s -> s { stArrows = Map.insertWith (\_ old -> old) name
                                       (tokenName sd, tokenName td, ek) (stArrows s) }
      pure name

    addEdge prefix arrow src tgt = do
      let base = prefix ++ "__" ++ tokenName src ++ "__" ++ tokenName tgt
      es <- gets stEdges
      let name = fromMaybe base $ find (not . (`Map.member` es))
                   (base : [ base ++ "__" ++ show i | i <- [2 :: Int ..] ])
      modify' $ \s -> s { stEdges = Map.insert name (arrow, tokenName src, tokenName tgt) (stEdges s) }

    -- one typed edge from a threat to a class, if the class has a type
    link prefix ek threatT src cls = do
      m <- ensureClass cls
      when (isJust m) $ do
        ct    <- dtypeOf cls
        arrow <- ensureArrow prefix threatT ct ek
        addEdge prefix arrow src cls

    run :: M ()
    run = do
      let threats = sort (nub [ s | (Iri s, Iri o) <- pairsOf causalG rdfsSubClassOf, isThreat o ])
          propKinds = map kind [assetBehaviourNode, assetTWAttributeNode, assetControlNode, controlStrategyNode]
      forM_ threats ensureClass
      forM_ [ s | (Iri s, Iri o) <- pairsOf causalG rdfsSubClassOf
                , Just k <- [Map.lookup o domainTypes], k `elem` propKinds ] ensureClass

      forM_ [ (cs, x) | (Iri cs, Iri x) <- pairsOf causalG (sc "has_control") ] $ \(cs, x) -> do
        a <- ensureClass cs
        b <- if isJust a then ensureClass x else pure Nothing
        when (isJust a && isJust b) $ do
          cd <- dtypeOf cs; xd <- dtypeOf x
          arrow <- ensureArrow "hasControl" cd xd (edgeKind hasControlEdge)
          addEdge "hasControl" arrow cs x

      forM_ threats $ \th -> do
        known <- gets (Map.member th . stClassType)
        when known $ do
          tt <- dtypeOf th
          forM_ (iris (objectsOf causalG th (sc "caused_by_failure"))) $
            link "causedByFailure" (edgeKind causedByEdge) tt th
          forM_ (iris (objectsOf causalG th (sc "triggered_by"))) $
            link "triggeredBy" (edgeKind triggeredByEdge) tt th
          forM_ (iris (objectsOf causalG th (sc "has_role"))) $ \role -> do
            forM_ (iris (objectsOf causalG role (sc "role_has_cause"))) $ \cause -> do
              m <- ensureClass cause
              k <- kindOf cause
              when (isJust m && k /= Just (kind controlStrategyNode)) $
                link "causedBy" (edgeKind causedByEdge) tt th cause
            forM_ (iris (objectsOf causalG role (sc "role_has_effect"))) $
              link "induces" (edgeKind inducesEdge) tt th

      -- A behaviour undermines the attribute of the same asset prefix.
      st <- get
      let byType = Map.fromListWith (++)
            [ (dt, [ci]) | (ci, dt) <- Map.toList (stClassType st)
            , Map.lookup ci (stClassKind st) `elem`
                map Just [kind assetBehaviourNode, kind assetTWAttributeNode] ]
          prefixOf prop ci =
            let ln = localName ci; suffix = '-' : tokenName prop
            in if suffix `isSuffixOf` ln then Just (take (length ln - length suffix) ln) else Nothing
      forM_ underminesPairs $ \(b, w) -> do
        let twByPrefix = Map.fromList
              [ (p, t) | t <- sort (Map.findWithDefault [] w byType), Just p <- [prefixOf w t] ]
            arrow = undermName b w
        forM_ (sort (Map.findWithDefault [] b byType)) $ \bi ->
          case prefixOf b bi >>= (`Map.lookup` twByPrefix) of
            Just ti -> addEdge "undermines" arrow bi ti
            Nothing -> pure ()

    final = execState run initial

    reading =
      let touched = Set.fromList (concat [ [s, t] | (_, s, t) <- Map.elems (stEdges final) ])
          classes = [ (ci, k) | (ci, k) <- Map.toList (stClassKind final)
                              , Set.member (tokenName ci) touched ]
          cards ci = objectsOf causalG ci (sc "cardinality")
          pops = Map.fromList
            [ (tokenName ci, c) | (ci, _) <- classes
            , Just c <- [ if Set.member (Iri (sc "NonSingleton")) (cards ci) then Just NonSingleton
                          else if Set.member (Iri (sc "Singleton")) (cards ci) then Just Singleton
                          else Nothing ] ]
          corr = Set.fromList
            [ tokenName ci | (ci, k) <- classes
            , k `notElem` [kind threatNode, kind assetBehaviourNode]
            , Set.member (Iri (sc "Correlated")) (objectsOf causalG ci (sc "population_correlation")) ]
      in CausalReading
           { crDeclarations = Declarations
               { declTypes = Map.toList (Map.fromList
                   [ (tokenName s, k) | (s, k) <- Map.toList domainTypes ])
               , declArrows = [ (n, s, t, k) | (n, (s, t, k)) <- Map.toList (stArrows final) ]
               , declIsa = [], declArrowIsa = []
               , declClasses = Map.toList (stClasses final)
               , declEdges = [ (n, a, s, t, Nothing) | (n, (a, s, t)) <- Map.toList (stEdges final) ]
               }
           , crPopulations = pops
           , crCorrelated  = corr
           , crUnread      = unread
           }

    unread = sort (nub [ p | (_, p, _) <- triplesOf causalG
                           , score `isPrefixOf` p
                           , drop (length score) p `notElem` knownPredicates ])

-- | The core predicates a causal model uses: those the mapping reads, and
-- those it knowingly passes over (what a role is called, which asset fills
-- it, whether it is unique, and the asset-property links).
knownPredicates :: [String]
knownPredicates =
  [ "population_correlation", "cardinality", "has_role", "role_has_cause"
  , "role_has_effect", "caused_by_failure", "triggered_by", "has_control"
  , "role_name", "role_uniqueness", "role_fulfilled_by", "has_asset_property" ]

