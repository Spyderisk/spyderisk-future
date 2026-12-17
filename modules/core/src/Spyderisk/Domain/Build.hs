{-# LANGUAGE DataKinds #-}

-- | __Between the tables and a domain model.__
--
-- @
--   toDomainModel    DomainSource -> DomainModel     build the typed graphs and rules
--   fromDomainModel  DomainModel  -> DomainSource    read the tables back off
--   renderStructural StructuralSource -> String      a Haskell module that states a part
--   renderCausal     CausalSource -> String          likewise
-- @
--
-- "Spyderisk.Domain.Source" has the tables and their grammar.
--
-- == Laws
--
-- [R1 the tables round trip]
--   @fromDomainModel@ of a built model is the tables it was built from, in
--   normal form: nodes and edges by name, subtyping as its covering pairs, rules
--   named after what they add.
--   Checked in "Test.Spyderisk.DomainBuildSpec".
-- [R2 the model is the same model]
--   a domain read back generates the same structural and causal models as the
--   one it was printed from, on the same tangible model.
--   Checked in "Test.Spyderisk.DomainBuildSpec".
module Spyderisk.Domain.Build
  ( toDomainModel
  , fromDomainModel
  , renderStructural
  , renderCausal
  ) where

import Control.Monad (foldM, unless)
import Data.List (intercalate, nub, partition, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Preorder (Preorder, toList, toPreorder, trivialPreorder, unsafeDAG)
import Math.Quiver (addArrow, addObject, emptyQuiver)
import Math.TypedGraph
import qualified Math.TypedGraph.Rewrite as R
import Math.TypedGraph.Union (Connector(..), ConnectorEnd(..))
import Spyderisk.Domain.Source (CausalSource, DomainSource, StructuralSource)
import qualified Spyderisk.Domain.Source as S
import Spyderisk.Model.Core
import Spyderisk.Model.Domain
import Spyderisk.Model.Sort (Eid(..), Nid(..))
import qualified Spyderisk.Vocab.Cardinality as C

-- ---------------------------------------------------------------------------
-- Names

arityOf :: String -> Maybe Arity
arityOf "OneToOne"  = Just C.OneToOne
arityOf "OneToMany" = Just C.OneToMany
arityOf "ManyToOne" = Just C.ManyToOne
arityOf "AnyAny"    = Just C.AnyAny
arityOf _           = Nothing

uniquenessNamed :: String -> Maybe Uniqueness
uniquenessNamed "UniqueRole"     = Just UniqueRole
uniquenessNamed "NonUniqueRole"  = Just NonUniqueRole
uniquenessNamed "ProhibitedRole" = Just ProhibitedRole
uniquenessNamed _                = Nothing

signNamed :: String -> Maybe R.Sign
signNamed "Require" = Just R.Require
signNamed "Forbid"  = Just R.Forbid
signNamed _         = Nothing

-- ---------------------------------------------------------------------------
-- Building

-- | Build a domain model from its tables.  Every defect found in the tables
-- is reported, each naming what it is about; a model that does not close, or a
-- rule that is ill-formed, is reported as the one thing it can be told as.
--
-- \(O(n \log n)\) in the size of the tables, plus the cost of building each
-- rule's patterns.
toDomainModel :: DomainSource -> Either [String] DomainModel
toDomainModel src = do
  checked
  let structNodes = [ (NodeId n, NodeId k) | (n, k) <- S.structuralNodes sp ]
      causalNodes = [ (NodeId n, NodeId k) | (n, k) <- S.causalNodes cp ]
      edgesOf es = [ (EdgeId e, NodeId s, NodeId t, EdgeId k) | (e, s, t, k) <- es ]
      structIds = Set.fromList (map fst structNodes)
      endOf n | Set.member n structIds = FromFirst n
              | otherwise              = FromSecond n
      connectors = [ Connector e k (endOf s) (endOf t) | (e, s, t, k) <- edgesOf (S.connectors cp) ]
  sg <- orFail "the structural part is ill-typed: a node or edge is not of a structural kind, or an edge has an end that is not declared"
          (buildHalf structNodes (edgesOf (S.structuralEdges sp))
                     (preorderOf (S.structuralIsa sp) NodeId)
                     (preorderOf (S.structuralEdgeIsa sp) EdgeId) structuralCoreModel)
  cg <- orFail "the causal part is ill-typed: a node or edge is of a structural kind, or an edge has an end that is not a causal node"
          (buildHalf causalNodes (edgesOf (S.causalEdges cp)) trivialPreorder trivialPreorder causalCoreModel)
  ann <- annotation
  rl  <- roleAnn
  dm0 <- orFail "the domain graph does not close, or an asset relation type has no arity"
           (mkDomainModel sg cg connectors ann rl [] [])
  sRules <- mapM (ruleOver (structuralGraph dm0)) (S.structuralRules sp)
  cRules <- mapM (ruleOver (domainGraph dm0)) (S.causalRules cp)
  orFail "the domain model is ill-formed with its rules: a rule adds a node that is not \
         \causal, or no population can be derived for what it creates"
    (mkDomainModel sg cg connectors ann rl sRules cRules)
  where
    orFail msg = maybe (Left [msg]) Right

    sp = S.structural src
    cp = S.causal src
    allNodes = S.structuralNodes sp ++ S.causalNodes cp
    allEdges = S.structuralEdges sp ++ S.causalEdges cp ++ S.connectors cp

    checked = do
      let ns = Set.fromList (map fst allNodes)
          es = Set.fromList [ e | (e, _, _, _) <- allEdges ]
          sns = Set.fromList (map fst (S.structuralNodes sp))
          bad = concat
            [ [ "the node " ++ n ++ " has unknown core kind " ++ k
              | (n, k) <- allNodes, NodeId k `Set.notMember` coreNodes ]
            , [ "the edge " ++ e ++ " has unknown core kind " ++ k
              | (e, _, _, k) <- allEdges, EdgeId k `Set.notMember` coreEdges ]
            , [ "the edge " ++ e ++ " names the undeclared node " ++ x
              | (e, s, t, _) <- allEdges, x <- [s, t], x `Set.notMember` ns ]
            , [ "structuralIsa names " ++ x ++ ", which is not a structural node"
              | (a, b) <- S.structuralIsa sp, x <- [a, b], x `Set.notMember` sns ]
            , [ "structuralEdgeIsa names the undeclared edge " ++ x
              | (a, b) <- S.structuralEdgeIsa sp, x <- [a, b], x `Set.notMember` es ]
            , [ "two nodes are named " ++ n | n <- dupes (map fst allNodes) ]
            , [ "two edges are named " ++ e | e <- dupes [ e | (e, _, _, _) <- allEdges ] ]
            ]
      unless (null bad) (Left bad)

    coreNodes = qObjects (tgBase (anchoredCore :: CoreModel))
    coreEdges = Map.keysSet (qArrows (tgBase (anchoredCore :: CoreModel)))

    annotation = do
      vs <- mapM (\(n, a) -> maybe (Left ["the arity of " ++ n ++ " is " ++ a ++ ", which is not an arity"])
                                   (\x -> Right (NodeId n, x)) (arityOf a)) (S.arities sp)
      pure NodeAnnotation { annValues = Map.fromList vs }

    roleAnn = do
      vs <- mapM (\(e, u) -> maybe (Left ["the uniqueness of " ++ e ++ " is " ++ u ++ ", which is not a uniqueness"])
                                  (\x -> Right (Eid (EdgeId e), x)) (uniquenessNamed u)) (S.roles cp)
      pure (Map.fromList vs)

preorderOf :: Ord a => [(String, String)] -> (String -> a) -> Preorder a
preorderOf [] _ = trivialPreorder
preorderOf ps mk = toPreorder (unsafeDAG [ (mk c, mk p) | (c, p) <- ps ])

dupes :: [String] -> [String]
dupes xs = [ x | (x, n) <- Map.toList (Map.fromListWith (+) [ (x, 1 :: Int) | x <- xs ]), n > 1 ]

buildHalf
  :: IsTypedGraph t
  => [(NodeId, NodeId)] -> [(EdgeId, NodeId, NodeId, EdgeId)]
  -> Preorder NodeId -> Preorder EdgeId -> t -> Maybe (SimpleTypedGraph t)
buildHalf ns es order arrOrder tgt = do
  baseQ  <- foldM (\q (n, _)       -> addObject n q)    emptyQuiver ns
  baseQ' <- foldM (\q (e, s, t, _) -> addArrow e s t q) baseQ       es
  mkTypedGraph
    LaxQuiverHom
      { lhSrc    = PQuiver baseQ' order arrOrder
      , lhTrg    = PQuiver (tgBase tgt) (tgPreorder tgt) (tgArrPreorder tgt)
      , lhObjMap = fromList ns
      , lhArrMap = fromList [ (e, k) | (e, _, _, k) <- es ]
      }
    tgt

-- A pattern, typed over a graph.
patternOver :: IsTypedGraph t => t -> S.Pattern -> Maybe (TypedGraph PlainMap t)
patternOver dg (S.Pattern ns es) = do
  let nts = [ (NodeId n, NodeId t) | (n, t) <- ns ]
      ets = [ (EdgeId e, NodeId s, NodeId t, EdgeId k) | (e, s, t, k) <- es ]
  baseQ  <- foldM (\q (n, _)       -> addObject n q)    emptyQuiver nts
  baseQ' <- foldM (\q (e, s, t, _) -> addArrow e s t q) baseQ       ets
  mkTypedGraph
    LaxQuiverHom
      { lhSrc    = PQuiver baseQ' trivialPreorder trivialPreorder
      , lhTrg    = PQuiver (tgBase dg) (tgPreorder dg) (tgArrPreorder dg)
      , lhObjMap = fromList nts
      , lhArrMap = fromList [ (e, k) | (e, _, _, k) <- ets ]
      }
    dg

-- The embedding of one pattern into another that keeps every name.
byName :: IsTypedGraph t => TypedGraph PlainMap t -> TypedGraph PlainMap t -> Maybe InjHom
byName a b = do
  let ba = tgBase a
  plain <- mkQuiverHom ba (tgBase b)
             (fromList [ (n, n) | n <- Set.toList (qObjects ba) ] :: PlainMap NodeId NodeId)
             (fromList [ (e, e) | e <- Map.keys (qArrows ba) ] :: PlainMap EdgeId EdgeId)
  mkInjQuiverHom plain

distinctOf :: [(String, String)] -> R.DistinctConstraints
distinctOf ps = R.mkDistinctConstraints (Set.fromList [ (NodeId a, NodeId b) | (a, b) <- ps ])

-- One rule, over a graph.
ruleOver :: IsTypedGraph t => t -> S.RuleSource -> Either [String] (R.Rule PlainMap t)
ruleOver dg r = maybe (Left ["the rule " ++ show (S.ruleName r) ++ " does not build: a \
                             \pattern is ill-typed, or a pattern does not contain the \
                             \one it extends"]) Right $ do
  kLhs   <- patternOver dg (S.lhs r)
  kRhs   <- patternOver dg (S.rhs r)
  kEmb   <- byName kLhs kRhs
  kernel <- R.mkRule kLhs kRhs kEmb (distinctOf (S.distinct r))
  ms     <- mapM (\f -> do
                    fl <- patternOver dg (S.foldLhs f)
                    fr <- patternOver dg (S.foldRhs f)
                    fe <- byName fl fr
                    an <- byName kRhs fl
                    R.mkMultiRule kernel fl fr fe an (distinctOf (S.foldDistinct f))) (S.folds r)
  cs     <- mapM (\c -> do
                    g <- patternOver dg (S.condGraph c)
                    e <- byName kLhs g
                    s <- signNamed (S.condSign c)
                    R.mkAppCond kernel g e s) (S.conditions r)
  pure (R.withAppConds (R.withMultiRules kernel ms) cs)

-- ---------------------------------------------------------------------------
-- Reading back

-- | The tables of a domain model.  Fails on a rule whose embeddings are not
-- by name, which the tables cannot state.
--
-- Subtyping is written as its covering pairs, so that reading the tables
-- back and building from them gives the same preorder.
fromDomainModel :: DomainModel -> Either [String] DomainSource
fromDomainModel dm = do
  let dg = domainGraph dm
      base = tgBase dg
      kindN n = let NodeId k = unNid (domainNodeType dg (Nid n)) in k
      kindE e = let EdgeId k = unEid (domainEdgeType dg (Eid e)) in k
      ns = [ (n, kindN (NodeId n)) | NodeId n <- Set.toAscList (qObjects base) ]
      es = [ (e, s, t, kindE (EdgeId e)) | (EdgeId e, (NodeId s, NodeId t)) <- Map.toAscList (qArrows base) ]
      covering pairs = [ (c, p) | (c, p) <- pairs
                       , not (any (\(c', q) -> c' == c && q /= p && (q, p) `elem` pairs) pairs) ]
      nodeIsa = covering [ (c, p) | (NodeId c, NodeId p) <- toList (tgPreorder dg), c /= p ]
      edgeIsa' = covering [ (c, p) | (EdgeId c, EdgeId p) <- toList (tgArrPreorder dg), c /= p ]
  sr <- mapM (ruleFrom . getStructuralRule) (structuralRules dm)
  cr <- mapM (ruleFrom . getCausalRule) (causalRules dm)
  let isStruct (_, k) = isStructuralNode (Nid (NodeId k))
      (sNs, cNs) = partition isStruct ns
      kindsOf ks (_, _, _, k) = EdgeId k `elem` [ k' | Eid k' <- ks ]
      (conEs, restEs) = partition (kindsOf [hasPropertyEdge, involvesEdge]) es
      (sEs, cEs) = partition (kindsOf [assetRelationSrcEdge, assetRelationTrgEdge]) restEs
  pure S.DomainSource
    { S.name = "domain"
    , S.structural = S.StructuralSource
        { S.structuralNodes = sNs
        , S.structuralEdges = sEs
        , S.structuralIsa = sort nodeIsa
        , S.structuralEdgeIsa = sort edgeIsa'
        , S.arities = [ (n, show a) | (NodeId n, a) <- Map.toAscList (annValues (arityAnnotation dm)) ]
        , S.structuralRules = nameRules sr }
    , S.causal = S.CausalSource
        { S.causalNodes = cNs
        , S.causalEdges = cEs
        , S.connectors = conEs
        , S.roles = [ (e, show u) | (Eid (EdgeId e), u) <- Map.toAscList (roleAnnotation dm) ]
        , S.causalRules = nameRules cr }
    }

-- A rule's tables, unnamed.
ruleFrom :: IsTypedGraph t => R.Rule PlainMap t -> Either [String] S.RuleSource
ruleFrom r = do
  unless (byNameHom (R.embedding r)) (Left ["a rule's embedding is not by name"])
  fs <- mapM (\m -> do
                unless (byNameHom (R.mEmbedding m) && byNameHom (R.mKernel m))
                  (Left ["a fold's embedding is not by name"])
                pure S.FoldSource { S.foldLhs = patOf (R.mLhs m), S.foldRhs = patOf (R.mRhs m)
                                  , S.foldDistinct = pairsIn (R.mDistinct m) (R.mLhs m) }) (R.multiRules r)
  cs <- mapM (\c -> do
                unless (byNameHom (R.acEmbedding c)) (Left ["a condition's embedding is not by name"])
                pure S.CondSource { S.condSign = show (R.acSign c), S.condGraph = patOf (R.acGraph c) }) user
  pure S.RuleSource
    { S.ruleName = "", S.lhs = patOf (R.lhs r), S.rhs = patOf (R.rhs r)
    , S.distinct = pairsIn (R.distinct r) (R.lhs r)
    , S.folds = fs, S.conditions = cs }
  where
    -- mkRule attaches the unique-outgoing conditions itself, ahead of any the
    -- rule was given; they are rebuilt on reading, not stated.
    autoCount = maybe 0 (length . R.appConds)
                  (R.mkRule (R.lhs r) (R.rhs r) (R.embedding r) (R.distinct r))
    user = drop autoCount (R.appConds r)

patOf :: IsTypedGraph t => TypedGraph PlainMap t -> S.Pattern
patOf g = S.Pattern
  [ (n, t) | NodeId n <- Set.toAscList (qObjects b), let NodeId t = lhObj (fibMap g) (NodeId n) ]
  [ (e, s, t, k) | (EdgeId e, (NodeId s, NodeId t)) <- Map.toAscList (qArrows b)
                 , let EdgeId k = lhArr (fibMap g) (EdgeId e) ]
  where b = tgBase g

pairsIn :: IsTypedGraph t => R.DistinctConstraints -> TypedGraph PlainMap t -> [(String, String)]
pairsIn dc g = nub [ (a, b) | NodeId a <- Set.toAscList (qObjects (tgBase g))
                            , NodeId b <- Set.toAscList (R.distinctNeighbours dc (NodeId a)), a < b ]

byNameHom :: InjHom -> Bool
byNameHom e = and [ qhObj e n == n | n <- Set.toList (qObjects (qhSrc e)) ]
           && and [ qhArr e a == a | a <- Map.keys (qArrows (qhSrc e)) ]

-- Name each rule after the type of the first node it adds, and number a
-- second rule that adds the same.
nameRules :: [S.RuleSource] -> [S.RuleSource]
nameRules = reverse . snd . foldl step (Map.empty, [])
  where
    step (seen, acc) r =
      let S.Pattern ln _ = S.lhs r
          S.Pattern rn _ = S.rhs r
          base = case [ t | (n, t) <- rn, n `notElem` map fst ln ] of (t : _) -> t; [] -> "rule"
          k = Map.findWithDefault (0 :: Int) base seen + 1
          nm = if k == 1 then base else base ++ " #" ++ show k
      in (Map.insert base k seen, r { S.ruleName = nm } : acc)

-- ---------------------------------------------------------------------------
-- Writing a Haskell module

-- | A Haskell module that states the structural part, one element to a line.
-- It defines @structuralTables :: StructuralSource@.
renderStructural :: StructuralSource -> String
renderStructural sp = unlines $
  header "structuralTables" "StructuralSource" "structural part"
  ++ part [ ("structuralNodes", map show (S.structuralNodes sp))
          , ("structuralEdges", map show (S.structuralEdges sp))
          , ("structuralIsa", map show (S.structuralIsa sp))
          , ("structuralEdgeIsa", map show (S.structuralEdgeIsa sp))
          , ("arities", map show (S.arities sp))
          , ("structuralRules", map rule (S.structuralRules sp)) ]

-- | A Haskell module that states the causal part, one element to a line.
-- It defines @causalTables :: CausalSource@.
renderCausal :: CausalSource -> String
renderCausal cp = unlines $
  header "causalTables" "CausalSource" "causal part"
  ++ part [ ("causalNodes", map show (S.causalNodes cp))
          , ("causalEdges", map show (S.causalEdges cp))
          , ("connectors", map show (S.connectors cp))
          , ("roles", map show (S.roles cp))
          , ("causalRules", map rule (S.causalRules cp)) ]

header :: String -> String -> String -> [String]
header val ty what =
  [ "-- The " ++ what ++ " of a domain model, stated as tables.  Edit the tables, not the shape of this file."
  , "module Domain where"
  , ""
  , "import Spyderisk.Domain.Source"
  , ""
  , val ++ " :: " ++ ty
  , val ++ " = " ++ ty ]

part :: [(String, [String])] -> [String]
part fs = concat (zipWith (\c (nm, xs) -> (pad 2 ++ c ++ " " ++ nm ++ " =") : list 6 xs)
                          ("{" : repeat ",") fs)
          ++ [ pad 2 ++ "}" ]
  where
    list n [] = [ pad n ++ "[]" ]
    list n xs = zipWith (\c x -> pad n ++ c ++ " " ++ x) ("[" : repeat ",") xs ++ [ pad n ++ "]" ]

pad :: Int -> String
pad n = replicate n ' '

rule :: S.RuleSource -> String
rule r = intercalate "\n"
      [ "RuleSource"
      , "          { ruleName   = " ++ show (S.ruleName r)
      , "          , lhs        = " ++ pat 14 (S.lhs r)
      , "          , rhs        = " ++ pat 14 (S.rhs r)
      , "          , distinct   = " ++ show (S.distinct r)
      , "          , folds      = " ++ bracket (map foldS (S.folds r))
      , "          , conditions = " ++ bracket (map condS (S.conditions r))
      , "          }" ]
  where
    pat n (S.Pattern ns es) = "Pattern\n" ++ items (n + 2) ns ++ "\n" ++ items (n + 2) es
    items n [] = pad n ++ "[]"
    items n xs = intercalate "\n" (zipWith (\c x -> pad n ++ c ++ " " ++ show x) ("[" : repeat ",") xs)
                 ++ "\n" ++ pad n ++ "]"
    bracket xs = "[" ++ intercalate ", " xs ++ "]"
    foldS f = "FoldSource\n" ++ pad 16 ++ "{ foldLhs = " ++ pat 18 (S.foldLhs f) ++ "\n"
              ++ pad 16 ++ ", foldRhs = " ++ pat 18 (S.foldRhs f) ++ "\n"
              ++ pad 16 ++ ", foldDistinct = " ++ show (S.foldDistinct f) ++ " }"
    condS c = "CondSource " ++ show (S.condSign c) ++ " (" ++ pat 18 (S.condGraph c) ++ ")"
