-- | __The domain model, read from Turtle__ as the tables both formats state
-- ("Spyderisk.Domain.Compare").
--
-- A domain type is a subject, outside the core namespace, whose superclasses
-- lead to a core class; the first of these gives its core kind:
--
-- @
--   score:Asset                  AssetTypeNode
--   score:AssetRelation          AssetRelationTypeNode
--   score:Threat                 ThreatNode
--   score:AssetBehaviour         AssetBehaviourNode
--   score:AssetTrustworthiness   AssetTWAttributeNode
--   score:AssetControl           AssetControlNode
--   score:ControlStrategy        ControlStrategyNode
-- @
--
-- and a relation is a statement between two domain types:
--
-- @
--   (A has_asset_property P)        HasPropertyEdge         A -> P
--   (R links_from X)                AssetRelationSrcEdge    R -> X
--   (R links_to X)                  AssetRelationTrgEdge    R -> X
--   (T induces B)                   InducesEdge             T -> B
--   (T necessary_cause C)           CausedByEdge            T -> C
--   (T caused_by_failure S)         CausedByEdge            T -> S
--   (T triggered_by S)              TriggeredByEdge         T -> S
--   (S has_control K)               HasControlEdge          S -> K
--   (B undermines W)                UnderminesEdge           B -> W
-- @
--
-- Types are named by their prefixed names. Subtyping is @rdfs:subClassOf@
-- between two domain types, reduced to its covering pairs.
module Spyderisk.Turtle.Domain
  ( readDomainTables
  ) where

import Data.List (isPrefixOf, nub, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Spyderisk.Domain.Compare (DomainTables(..))
import Spyderisk.Exchange.Syntax (Defect(..))
import Spyderisk.Turtle.Graph

score, rdfsSubClassOf :: String
score = "http://ontology.spyderisk.org/ns/core#"
rdfsSubClassOf = "http://www.w3.org/2000/01/rdf-schema#subClassOf"

coreParents :: [(String, String)]
coreParents =
  [ (score ++ "Asset",                "AssetTypeNode")
  , (score ++ "AssetRelation",        "AssetRelationTypeNode")
  , (score ++ "Threat",               "ThreatNode")
  , (score ++ "AssetBehaviour",       "AssetBehaviourNode")
  , (score ++ "AssetTrustworthiness", "AssetTWAttributeNode")
  , (score ++ "AssetControl",         "AssetControlNode")
  , (score ++ "ControlStrategy",      "ControlStrategyNode") ]

relations :: [(String, String)]
relations =
  [ ("has_asset_property", "HasPropertyEdge")
  , ("links_from", "AssetRelationSrcEdge")
  , ("links_to", "AssetRelationTrgEdge")
  , ("induces", "InducesEdge")
  , ("necessary_cause", "CausedByEdge")
  , ("caused_by_failure", "CausedByEdge")
  , ("triggered_by", "TriggeredByEdge")
  , ("has_control", "HasControlEdge")
  , ("undermines", "UnderminesEdge") ]

-- | The tables a domain model in Turtle states.  \(O(n \log n)\).
readDomainTables :: Graph -> Either [Defect] DomainTables
readDomainTables g = Right DomainTables
  { dtNodes = sort [ (curie g t, k) | (t, k) <- Map.toList types ]
  , dtIsa   = sort (covering [ (curie g c, curie g p) | (c, p) <- subtyping ])
  , dtEdges = nub (sort
      [ (k, curie g s, curie g o)
      | (p, k) <- relations
      , (Iri s, Iri o) <- pairsOf g (score ++ p)
      , Map.member s types, Map.member o types ]) }
  where
    direct = Map.fromListWith Set.union
      [ (s, Set.singleton o) | (Iri s, Iri o) <- pairsOf g rdfsSubClassOf ]

    supers x = go Set.empty (Set.toList (Map.findWithDefault Set.empty x direct))
      where go seen [] = seen
            go seen (y : ys)
              | Set.member y seen = go seen ys
              | otherwise = go (Set.insert y seen) (Set.toList (Map.findWithDefault Set.empty y direct) ++ ys)

    kindOf x = case [ k | (p, k) <- coreParents, Set.member p (Set.insert x (supers x)) ] of
      (k : _) -> Just k
      []      -> Nothing

    types = Map.fromList
      [ (s, k) | Iri s <- allSubjects g, not (score `isPrefixOf` s), Just k <- [kindOf s] ]

    subtyping = [ (c, p) | (c, ps) <- Map.toList direct, Map.member c types
                         , p <- Set.toList ps, Map.member p types ]

    covering pairs = [ (c, p) | (c, p) <- pairs
                     , not (any (\(c', q) -> c' == c && q /= p && (q, p) `elem` pairs) pairs) ]
