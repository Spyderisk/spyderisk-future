{-# LANGUAGE DataKinds #-}

-- | __The populations and arities of a causal model, derived from those of the
-- tangible model.__
--
-- @
--   annotate   domain, structural model, populations.txt, causal model
--              ->  a population for each class, an arity for each edge
-- @
--
-- The causal model is the file a generation run wrote, from either engine. It
-- carries a population only as a bit and no arity at all, so what the
-- calculator needs is derived here from what the modeller stated about the
-- tangible model: a population for each asset class, and an arity for each
-- relation ("Spyderisk.Turtle.Populations").
--
-- == How
--
-- The Haskell generator is run on the structural model with those statements.
-- It records, for every class its rules create, how to count it, and for every
-- edge its arity; "Spyderisk.Model.Generate" is the derivation, here at
-- natural-number populations. Its classes and edges are then carried to the
-- names of the file being annotated.
--
-- == Why the names need carrying
--
-- The two engines write the same model under different names for a threat class
-- (they order its roles differently), so a name cannot be the key. What both
-- write, and agree on, is for each threat its domain type and what fills each of
-- its roles; for a property or a control strategy its own name, which the reader
-- itself relies on. A class of the file is matched to a class of the derivation
-- by that, and an edge by its kind and the classes at its two ends.
--
-- == What is refused
--
-- A class or an edge of the file that has no counterpart in the derivation is
-- reported, and nothing is written: the Haskell rules do not describe the
-- model that was given, and a population derived from them would be a guess.
-- The converse is a note, since the file may be missing a class the derivation
-- has (an optional role nobody filled).
--
-- Two edges between the same classes with different arities cannot be told
-- apart by their ends, and are reported.
--
-- Checked in "Test.Turtle.AnnotateSpec".
module Spyderisk.Turtle.Annotate
  ( annotate
  , canonKeys
  ) where

import Data.List (intercalate, nub, sort)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (mapMaybe)
import qualified Data.Set as Set

import Math.TypedGraph (EdgeId(..), NodeId(..), qArrows, qObjects, tgBase)
import Spyderisk.Exchange.Model (Declarations(..))
import Spyderisk.Exchange.Syntax (Defect(..))
import Spyderisk.Likelihood.Input.Grounding
       (Grounding, Incoherence(..), checkCoherence, groundWith, populationOf)
import Spyderisk.Model.Arity (RelationArities, causalArity, relationArity)
import Spyderisk.Model.Core (assetRelationTypeNode)
import Spyderisk.Model.Domain (DomainModel, domainNodeType, structuralGraph)
import Spyderisk.Model.Generate (generateCausalModelWide)
import Spyderisk.Model.Sort (Eid(..), Nid(..))
import Spyderisk.Model.System (systemNodeType)
import Spyderisk.Turtle.Annotations (Annotations(..))
import Spyderisk.Turtle.Causal
       (Cardinality(..), CausalReading(..), readCausal, tokenName)
import Spyderisk.Turtle.Graph
import Spyderisk.Turtle.Model (TangibleReading(..), readTangible)
import Spyderisk.Turtle.Populations (Populations(..))
import Spyderisk.Turtle.Write (CausalNames(..), causalNames, causalTriples)
import qualified Spyderisk.Vocab.Cardinality as V

score, rdfsSubClassOf :: String
score = "http://ontology.spyderisk.org/ns/core#"
rdfsSubClassOf = "http://www.w3.org/2000/01/rdf-schema#subClassOf"

-- | __A class's key, the same in both engines' files.__ A property or a
-- strategy is its IRI; a threat is its domain type and, for each role with a
-- filler, the role's name and the sorted fillers. Roles with no filler are
-- left out, since an optional role nobody filled is written by one engine and
-- not by the other.
--
-- \(O(n \log n)\) for \(n\) triples.
canonKeys :: Graph -> Map String String
canonKeys g = Map.fromList (map plain others ++ map threatKey threats)
  where
    hasRole  = [ s | (Iri s, _) <- pairsOf g (score ++ "has_role") ]
    threats  = nub hasRole
    classes  = nub [ s | (Iri s, Iri _) <- pairsOf g rdfsSubClassOf ]
    others   = [ c | c <- classes, c `notElem` threats ]
    plain c  = (c, "C|" ++ c)
    typeOfT t = sort (iris (objectsOf g t rdfsSubClassOf))
    roleName r = case [ x | Lit x <- Set.toList (objectsOf g r (score ++ "role_name")) ] of
      (x : _) -> x
      []      -> reverse (takeWhile (/= ':') (reverse r))
    threatKey t = (t, "T|" ++ unwords (typeOfT t) ++ "|" ++ intercalate ";"
      [ n ++ "=" ++ intercalate "," fs
      | (n, fs) <- sort
          [ (roleName r, sort (iris (objectsOf g r (score ++ "role_fulfilled_by"))))
          | r <- iris (objectsOf g t (score ++ "has_role")) ]
      , not (null fs) ])

-- | The local part of a prefixed name, @test1:Office@ to @Office@.
localOf :: String -> String
localOf c = case dropWhile (/= ':') c of
  (_ : rest) -> rest
  []         -> c

-- | Derive the annotations of a causal model. \(O(n \log n)\) in the size of the
-- two models.
annotate
  :: DomainModel
  -> Graph            -- ^ the domain model's Turtle
  -> Graph            -- ^ the structural model
  -> Populations      -- ^ what the modeller stated
  -> Graph            -- ^ the causal model to annotate
  -> Either [Defect] (Annotations, [String])
annotate dm domainG structuralG po causalG = do
  r <- either Left Right (readTangible dm structuralG)
  let tm      = trModel r
      nodes   = [ n | NodeId n <- Set.toList (qObjects (tgBase tm)) ]
      byLocal = Map.fromListWith (++) [ (localOf n, [n]) | n <- nodes ]
      isRel n = domainNodeType (structuralGraph dm) (systemNodeType tm (Nid (NodeId n)))
                  == assetRelationTypeNode
      problems = concat
        [ [ Defect 0 "" ("populations.txt names " ++ l ++ ", which is not a class of the model")
          | l <- Map.keys (poPopulations po), not (Map.member l byLocal) ]
        , [ Defect 0 "" ("populations.txt names " ++ l ++ ", which is ambiguous: " ++ unwords cs)
          | (l, cs@(_ : _ : _)) <- Map.toList byLocal
          , l `Map.member` poPopulations po || l `Map.member` poArities po ]
        , [ Defect 0 "" ("populations.txt gives " ++ l ++ " an arity, and it is not a relation")
          | l <- Map.keys (poArities po)
          , [c] <- [Map.findWithDefault [] l byLocal], not (isRel c) ]
        , [ Defect 0 "" ("populations.txt gives " ++ l ++ " a population, and it is a relation")
          | l <- Map.keys (poPopulations po)
          , [c] <- [Map.findWithDefault [] l byLocal], isRel c ]
        , [ Defect 0 "" ("populations.txt gives " ++ l ++ " an arity, and it is not a class of the model")
          | l <- Map.keys (poArities po), not (Map.member l byLocal) ]
        , [ Defect 0 "" ("the class " ++ n ++ " is not a singleton and populations.txt gives it no population")
          | (n, NonSingleton) <- Map.toList (trPopulations r)
          , not (isRel n), not (Map.member (localOf n) (poPopulations po)) ]
        ]
  if null problems then Right () else Left problems
  let start :: Grounding Int
      start = Map.fromList
        [ (Nid (NodeId n), k)
        | n <- nodes, not (isRel n)
        , Just k <- [ Map.lookup (localOf n) (poPopulations po)
                      `orElse` (case Map.lookup n (trPopulations r) of
                                  Just Singleton -> Just 1
                                  _              -> Nothing) ] ]
      relAr :: RelationArities
      relAr = Map.fromList
        [ (Nid (NodeId c), a)
        | (l, a) <- Map.toList (poArities po)
        , [c] <- [Map.findWithDefault [] l byLocal] ]
  let arrs  = qArrows (tgBase tm)
      rels  = [ (Nid (NodeId n), ar, Nid (NodeId s), Nid (NodeId t))
              | n <- nodes, isRel n
              , Just (_, NodeId s) <- [Map.lookup (EdgeId (n ++ "-src")) arrs]
              , Just (_, NodeId t) <- [Map.lookup (EdgeId (n ++ "-tgt")) arrs]
              , Just ar <- [relationArity dm tm relAr (Nid (NodeId n))] ]
      incoherent =
        [ Defect 0 "" ("the relation " ++ n ++ " is " ++ arityShown n
            ++ " between " ++ show (populationOf start src) ++ " instances of " ++ s
            ++ " and " ++ show (populationOf start trg) ++ " of " ++ t
            ++ ": counting its pairs from the two ends gives " ++ show a ++ " and " ++ show b
            ++ ", so no uniform wiring realises it")
        | Incoherence (Nid (NodeId n)) src@(Nid (NodeId s)) trg@(Nid (NodeId t)) a b <- checkCoherence start rels ]
      arityShown n = maybe "?" show (Map.lookup n (Map.fromList [ (r', ar) | (Nid (NodeId r'), ar, _, _) <- rels ]))
  if null incoherent then Right () else Left incoherent
  (full, recipes, arities) <-
    either (Left . map (Defect 0 "" . ("generation failed: " ++) . show)) Right
      (generateCausalModelWide dm relAr tm)
  pops <- either (Left . map (Defect 0 "" . ("generation failed: " ++) . show)) Right
            (groundWith recipes start)
  let card n = if n <= 1 then V.One else V.Many
      hsGraph = fromTriples
        (causalTriples dm structuralG full (Map.map card pops))
      hsKeys  = canonKeys hsGraph
      names   = causalNames dm structuralG full
      -- canonical key -> model node
      nodeOfKey = Map.fromList
        [ (k, n) | (n, i) <- Map.toList (cnClasses names), Just k <- [Map.lookup i hsKeys] ]
      -- (prefix, key of source, key of target) -> the arities the derivation gave
      hsEdges = Map.fromListWith (++)
        [ ((pre, ks, kt), [a])
        | (pre, si, ti, e) <- cnEdges names
        , Just ks <- [Map.lookup si hsKeys], Just kt <- [Map.lookup ti hsKeys]
        , Just a <- [causalArity arities (Eid (EdgeId e))] ]
      hsEdgeKeys = Set.fromList
        [ (pre, ks, kt)
        | (pre, si, ti, _) <- cnEdges names
        , Just ks <- [Map.lookup si hsKeys], Just kt <- [Map.lookup ti hsKeys] ]
  reading <- readCausal domainG causalG
  let decls    = crDeclarations reading
      fileKeys = canonKeys causalG
      tokenIri = Map.fromList
        [ (tokenName i, i) | i <- Map.keys fileKeys ]
      keyOfTok t = Map.lookup t tokenIri >>= (`Map.lookup` fileKeys)

      -- only a class an edge touches is read, so only those are annotated
      touched   = Set.fromList (concat [ [s, t] | (_, _, s, t, _) <- declEdges decls ])
      classToks = [ t | (t, _) <- declClasses decls, Set.member t touched ]
      popLines  = [ (t, populationOf pops (Nid (NodeId n)))
                  | t <- classToks, Just k <- [keyOfTok t], Just n <- [Map.lookup k nodeOfKey] ]
      noClass   = [ t | t <- classToks
                      , maybe True (\k -> not (Map.member k nodeOfKey)) (keyOfTok t) ]

      prefixOf = beforeDouble
      fileEdges = [ (name, (prefixOf name, keyOfTok s, keyOfTok t))
                  | (name, _, s, t, _) <- declEdges decls ]
      arityFor (_, (pre, Just ks, Just kt)) = case Map.lookup (pre, ks, kt) hsEdges of
        Just as -> case nub as of
          [a] -> Right (Just a)
          xs  -> Left (pre ++ " " ++ ks ++ " -> " ++ kt ++ ": " ++ show xs)
        Nothing -> Right Nothing
      arityFor _ = Right Nothing
      noEdge = [ name | (name, (pre, ks, kt)) <- fileEdges, pre /= "undermines"
                      , case (ks, kt) of
                          (Just a, Just b) -> not (Set.member (pre, a, b) hsEdgeKeys)
                          _                -> True ]
      results = [ (name, arityFor e) | e@(name, _) <- fileEdges ]
      conflicts = [ c | (_, Left c) <- results ]
      arityLines = [ (name, a) | (name, Right (Just a)) <- results ]
      missing = [ k | k <- Map.keys nodeOfKey
                    , k `notElem` mapMaybe keyOfTok classToks ]
      refusals = concat
        [ [ Defect 0 "" ("the causal model has the class " ++ t ++ ", which the Haskell rules do not derive from this structural model") | t <- noClass ]
        , [ Defect 0 "" ("the causal model has the edge " ++ e ++ ", which the Haskell rules do not derive") | e <- noEdge ]
        , [ Defect 0 "" ("two edges between the same classes have different arities: " ++ c) | c <- conflicts ] ]
      notes = [ "the Haskell rules derive a class the causal model does not have: " ++ drop 2 k
              | k <- missing ]
  if null refusals then Right () else Left refusals
  Right ( Annotations (Map.fromList popLines) (Map.fromList arityLines), notes )
  where
    orElse (Just x) _ = Just x
    orElse Nothing y  = y

-- | The part of an edge name before its first double underscore: its prefix.
beforeDouble :: String -> String
beforeDouble ('_' : '_' : _) = ""
beforeDouble (c : rest)      = c : beforeDouble rest
beforeDouble []              = ""
