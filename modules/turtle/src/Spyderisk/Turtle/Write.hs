{-# LANGUAGE DataKinds #-}

-- | __A generated model, written as Turtle__ in the shape the SPARQL pipeline
-- writes, so that the same readers read either.
--
-- == Structural
--
-- The tangible file's own triples, unchanged, and for each class the rules
-- derived: its type, its cardinality, and for a relation what it links.
--
-- == Causal
--
-- What "Spyderisk.Turtle.Causal" reads, and nothing it does not:
--
-- @
--   property p of asset a, type T    a-T  rdfs:subClassOf T ; cardinality ; population_correlation
--                                    a    has_asset_property a-T
--   control strategy c, controlling k   owner(k)-TClass  rdfs:subClassOf T ; has_control k
--   threat t involving assets        urn:threatclass:T:a1-a2…  rdfs:subClassOf T ; has_role r…
--     role (an involves edge)        urn:role:T:a1-a2…:name   role_fulfilled_by a ; role_uniqueness ;
--                                    role_has_cause x ; role_has_effect b
--     a control strategy that blocks t        caused_by_failure ; a trigger: triggered_by
-- @
--
-- A property class is named after its asset, @asset-Type@, because the reader
-- pairs a behaviour with the attribute it @undermines@ by that name, as the
-- SPARQL rules name them. A control strategy is named after the asset that has
-- its control and its kind, @asset-TypeClass@, which is what it is: one for each
-- asset and kind, shared by every threat that needs it, in the model as in the
-- file.
--
-- A population is the class's cardinality at the coarsest scale, 'Cardinality',
-- evaluated from the recipes generation recorded. A correlation is stated on
-- every property class, as the rule that generates property classes states
-- it, and a threat is independent.
--
-- What is /not/ written is what the SPARQL format has no word for: the arity
-- of an edge. A model read back from this file takes each edge's default.
module Spyderisk.Turtle.Write
  ( renderTurtle
  , structuralTriples
  , causalTriples
  , CausalNames(..)
  , causalNames
  ) where

import Data.List (intercalate, isPrefixOf, nub, sort, sortOn)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (fromMaybe, listToMaybe)
import qualified Data.Set as Set

import Math.TypedGraph
       ( EdgeId(..), FiberedTypedGraph, IsTypedGraph, NodeId(..)
       , qArrows, qObjects, tgBase, tgTypeGraph )
import Spyderisk.Likelihood.Input.Grounding (Grounding, populationOf)
import Spyderisk.Model.Domain
       (DomainModel(..), RuleRoles(..), Uniqueness(..), domainEdgeType, domainNodeType, ruleRoles, uniquenessOf)
import Spyderisk.Model.Sort (Eid(..), Nid(..))
import Spyderisk.Model.System (SystemModel, StructuralModel, systemEdgeType, systemNodeType)
import Spyderisk.Turtle.Causal (localName)
import Spyderisk.Turtle.Graph
import Spyderisk.Vocab.Cardinality (Cardinality(..))

score, rdfs, rdf :: String
score = "http://ontology.spyderisk.org/ns/core#"
rdfs = "http://www.w3.org/2000/01/rdf-schema#"
rdf = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

type Triple = (Term, String, Term)

-- | Triples as Turtle text, grouped by subject, with the given prefixes.
renderTurtle :: [(String, String)] -> [Triple] -> String
renderTurtle prefixes ts = unlines $
  [ "@prefix " ++ p ++ ": <" ++ ns ++ "> ." | (p, ns) <- prefixes ] ++ [""] ++
  concatMap subject (Map.toList bySubject)
  where
    bySubject = Map.fromListWith (flip (++)) [ (s, [(p, o)]) | (s, p, o) <- ts ]
    subject (s, pos) =
      let preds = Map.toList (Map.fromListWith (flip (++)) [ (p, [o]) | (p, o) <- pos ])
      in [ term s ] ++
         [ "    " ++ iri p ++ " " ++ intercalate ", " (map term (dedupe os)) ++ sep
         | (i, (p, os)) <- zip [1 :: Int ..] preds
         , let sep = if i == length preds then " ." else " ;" ] ++ [""]
    dedupe = Set.toList . Set.fromList
    -- a prefixed name where the local part is safe to write as one
    short i = case [ p ++ ":" ++ drop (length ns) i
                   | (p, ns) <- prefixes, not (null ns), ns `isPrefixOf` i
                   , let l = drop (length ns) i, not (null l), all safe l, last l /= '.' ] of
      (c : _) -> c
      []      -> "<" ++ i ++ ">"
    safe c = c `elem` (['a'..'z'] ++ ['A'..'Z'] ++ ['0'..'9'] ++ "_-.")
    iri p = short p
    term (Iri i)   = short i
    term (Blank b) = "_:" ++ filter (/= '_') b
    term (Lit l)   = "\"" ++ concatMap esc l ++ "\""
    esc '"'  = "\\\""
    esc '\\' = "\\\\"
    esc '\n' = "\\n"
    esc '\r' = "\\r"
    esc '\t' = "\\t"
    esc c    = [c]

-- | The triples a structural model adds to the tangible graph it was derived
-- from: for each class that graph does not have, its type, its cardinality
-- and what it links.
structuralTriples :: DomainModel -> Graph -> StructuralModel -> Grounding Cardinality -> [Triple]
structuralTriples _ g sm pops = concat
  [ [ (Iri (iriOf g n), rdfs ++ "subClassOf", Iri (expandCurie g ty))
    , (Iri (iriOf g n), score ++ "cardinality", Iri (score ++ cardinal (populationOf pops (Nid (NodeId n))))) ]
    ++ [ (Iri (iriOf g n), score ++ pr, Iri (iriOf g t))
       | (EdgeId e, (NodeId s, NodeId t)) <- Map.toList (qArrows (tgBase sm)), s == n
       , Just pr <- [linkOf e] ]
  | n <- sort (nodesOf sm), not (known n)
  , let Nid (NodeId ty) = systemNodeType sm (Nid (NodeId n)) ]
  where
    known n = any (== Iri (iriOf g n)) (map (\(s, _, _) -> s) (triplesOf g))
    -- which end of a relation an edge is, by the core kind of its arrow
    linkOf e =
      let arrow = systemEdgeType sm (Eid (EdgeId e))
          Eid (EdgeId k) = domainEdgeType (tgTypeGraph sm) arrow
      in case k of
           "AssetRelationSrcEdge" -> Just "links_from"
           "AssetRelationTrgEdge" -> Just "links_to"
           _                      -> Nothing

nodesOf :: IsTypedGraph t => FiberedTypedGraph t -> [String]
nodesOf m = [ n | NodeId n <- Set.toList (qObjects (tgBase m)) ]

cardinal :: Cardinality -> String
cardinal One  = "Singleton"
cardinal Many = "NonSingleton"

-- A model class's IRI: a prefixed name expands, anything else is generated.
iriOf :: Graph -> String -> String
iriOf g n = let e = expandCurie g n in
  if e /= n || "http://" `isPrefixOf` n || "urn:" `isPrefixOf` n then e else "urn:spyderisk:generated:" ++ n

-- | __What the file calls the classes and edges of a generated causal model.__
-- The IRI each property, strategy and threat class is written under, and each
-- model edge as the reader will see it: its prefix (@causedBy@, @causedByFailure@,
-- @triggeredBy@, @induces@, @hasControl@, @undermines@) and the IRIs of its two
-- ends. Used to carry something known about the model, such as a population or
-- an arity, to the file's own names.
--
-- Checked in "Test.Turtle.AnnotateSpec": every IRI named here is a subject of
-- 'causalTriples'.
data CausalNames = CausalNames
  { cnClasses :: Map String String
    -- ^ model node -> class IRI
  , cnEdges   :: [(String, String, String, String)]
    -- ^ (reader prefix, source class IRI, target class IRI, model edge)
  }

-- | The names of a generated model, from the same rules 'causalTriples' writes
-- them by. \(O(n \log n)\) in the size of the model.
causalNames :: DomainModel -> Graph -> SystemModel -> CausalNames
causalNames dm g m = CausalNames classes edgesOut
  where
    dg = tgTypeGraph m
    nodes = nodesOf m
    typeOf n = let Nid (NodeId t) = systemNodeType m (Nid (NodeId n)) in t
    kindOf n = let Nid (NodeId k) = domainNodeType dg (Nid (NodeId (typeOf n))) in k
    edges = [ (e, s, t, arrow, ek)
            | (EdgeId e, (NodeId s, NodeId t)) <- Map.toList (qArrows (tgBase m))
            , let Eid (EdgeId arrow) = systemEdgeType m (Eid (EdgeId e))
            , let Eid (EdgeId ek) = domainEdgeType dg (Eid (EdgeId arrow)) ]
    edgesOfKind k = [ (e, s, t, a) | (e, s, t, a, ek) <- edges, ek == k ]

    isProperty n = kindOf n `elem` ["AssetBehaviourNode", "AssetTWAttributeNode", "AssetControlNode"]
    isStrategy n = kindOf n == "ControlStrategyNode"
    isThreat n = kindOf n == "ThreatNode"

    owner :: Map String String
    owner = Map.fromList [ (p, a) | (_, a, p, _) <- edgesOfKind "HasPropertyEdge" ]
    ownerName p = fromMaybe p (Map.lookup p owner)

    propIri p = iriOf g (ownerName p) ++ "-" ++ localName (expandCurie g (typeOf p))
    strategyIri c = case [ k | (_, s, k, _) <- edgesOfKind "HasControlEdge", s == c ] of
      (k : _) -> iriOf g (ownerName k) ++ "-" ++ localName (expandCurie g (typeOf c)) ++ "Class"
      []      -> "urn:spyderisk:generated:" ++ c
    involved t = sortOn (\(e, _, _, _) -> e) [ x | x@(_, s, _, _) <- edgesOfKind "InvolvesEdge", s == t ]
    key t = intercalate "-" [ localName (iriOf g a) | (_, _, a, arrow) <- involved t, isUnique arrow ]
    isUnique arrow = uniquenessOf (roleAnnotation dm) (Eid (EdgeId arrow)) == UniqueRole
    threatIri t = "urn:threatclass:" ++ localName (expandCurie g (typeOf t)) ++ ":" ++ key t

    iri n | isProperty n = Just (propIri n)
          | isStrategy n = Just (strategyIri n)
          | isThreat n   = Just (threatIri n)
          | otherwise    = Nothing
    classes = Map.fromList [ (n, i) | n <- nodes, Just i <- [iri n] ]

    prefixOf t ek = case ek of
      "CausedByEdge"     -> Just (if isStrategy t then "causedByFailure" else "causedBy")
      "TriggeredByEdge"  -> Just "triggeredBy"
      "InducesEdge"      -> Just "induces"
      "HasControlEdge"   -> Just "hasControl"
      "UnderminesEdge"   -> Just "undermines"
      _                  -> Nothing
    edgesOut = [ (pre, si, ti, e)
               | (e, s, t, _, ek) <- edges
               , Just pre <- [prefixOf t ek]
               , Just si <- [Map.lookup s classes], Just ti <- [Map.lookup t classes] ]

-- | The causal graph of a generated model, in the SPARQL format.
causalTriples :: DomainModel -> Graph -> SystemModel -> Grounding Cardinality -> [Triple]
causalTriples dm g m pops = concat
  [ properties, strategies, threats ]
  where
    dg = tgTypeGraph m
    nodes = nodesOf m
    typeOf n = let Nid (NodeId t) = systemNodeType m (Nid (NodeId n)) in t
    kindOf n = let Nid (NodeId k) = domainNodeType dg (Nid (NodeId (typeOf n))) in k
    edges = [ (e, s, t, arrow, ek)
            | (EdgeId e, (NodeId s, NodeId t)) <- Map.toList (qArrows (tgBase m))
            , let Eid (EdgeId arrow) = systemEdgeType m (Eid (EdgeId e))
            , let Eid (EdgeId ek) = domainEdgeType dg (Eid (EdgeId arrow)) ]
    edgesOfKind k = [ (e, s, t, a) | (e, s, t, a, ek) <- edges, ek == k ]

    isProperty n = kindOf n `elem` ["AssetBehaviourNode", "AssetTWAttributeNode", "AssetControlNode"]
    isStrategy n = kindOf n == "ControlStrategyNode"
    isThreat n = kindOf n == "ThreatNode"

    owner :: Map String String
    owner = Map.fromList [ (p, a) | (_, a, p, _) <- edgesOfKind "HasPropertyEdge" ]

    ownerName p = fromMaybe p (Map.lookup p owner)

    propIri p = iriOf g (ownerName p) ++ "-" ++ localName (expandCurie g (typeOf p))
    strategyIri c = case [ k | (_, s, k, _) <- edgesOfKind "HasControlEdge", s == c ] of
      (k : _) -> iriOf g (ownerName k) ++ "-" ++ localName (expandCurie g (typeOf c)) ++ "Class"
      []      -> "urn:spyderisk:generated:" ++ c
    card n = score ++ cardinal (populationOf pops (Nid (NodeId n)))
    typeIri n = expandCurie g (typeOf n)

    properties =
      concat [ [ (Iri (propIri p), rdfs ++ "subClassOf", Iri (typeIri p))
               , (Iri (propIri p), rdf ++ "type", Iri (rdfs ++ "Class"))
               , (Iri (propIri p), score ++ "cardinality", Iri (card p))
               , (Iri (propIri p), score ++ "population_correlation", Iri (score ++ "Correlated"))
               , (Iri (iriOf g a), score ++ "has_asset_property", Iri (propIri p)) ]
             | p <- nodes, isProperty p, Just a <- [Map.lookup p owner] ]

    strategies =
      concat [ [ (Iri (strategyIri c), rdfs ++ "subClassOf", Iri (typeIri c)) ]
               ++ [ (Iri (strategyIri c), score ++ "has_control", Iri (propIri k))
                  | (_, s, k, _) <- edgesOfKind "HasControlEdge", s == c ]
             | c <- nodes, isStrategy c ]

    involved t = sortOn (\(e, _, _, _) -> e) [ x | x@(_, s, _, _) <- edgesOfKind "InvolvesEdge", s == t ]
    -- A threat is identified by its unique roles; a folded role adds to it.
    key t = intercalate "-" [ localName (iriOf g a) | (_, _, a, arrow) <- involved t, isUnique arrow ]
    isUnique arrow = uniquenessOf (roleAnnotation dm) (Eid (EdgeId arrow)) == UniqueRole
    threatIri t = "urn:threatclass:" ++ localName (expandCurie g (typeOf t)) ++ ":" ++ key t
    roleIri t arrow =
      "urn:role:" ++ localName (expandCurie g (typeOf t)) ++ ":" ++ key t ++ ":" ++ roleName arrow
    roleName arrow = reverse (takeWhile (/= '-') (reverse arrow))

    rr = ruleRoles dm

    -- The roles of a threat: those its rules declare, whether or not anything
    -- fills them, and any a hand-built model has.
    rolesOf t = sort (nub
      ( [ arrow | (_, _, _, arrow) <- involved t ]
        ++ [ a | Eid (EdgeId a) <- Map.findWithDefault [] (Nid (NodeId (typeOf t))) (threatRoles rr) ] ))

    -- The role a cause or effect edge belongs to: what the rule says of that
    -- edge type.  A model whose rules are not known falls back on the first
    -- role whose asset has the property.
    roleOfEdge t arrow x = case Map.lookup (Eid (EdgeId arrow)) (causeRole rr) of
      Just (Eid (EdgeId a)) | a `elem` rolesOf t -> Just a
      _ -> (\(_, _, _, a) -> a) <$> roleOf t x

    threats =
      concat
        [ [ (Iri (threatIri t), rdfs ++ "subClassOf", Iri (typeIri t))
          , (Iri (threatIri t), rdf ++ "type", Iri (rdfs ++ "Class"))
          , (Iri (threatIri t), score ++ "cardinality", Iri (card t))
          , (Iri (threatIri t), score ++ "population_correlation", Iri (score ++ "Independent")) ]
          ++ concat
            [ [ (Iri (threatIri t), score ++ "has_role", Iri (roleIri t arrow))
              , (Iri (roleIri t arrow), rdf ++ "type", Iri (score ++ "ThreatRole"))
              , (Iri (roleIri t arrow), score ++ "role_name", Lit (roleName arrow))
              , (Iri (roleIri t arrow), score ++ "role_uniqueness", Iri (score ++ uniqueness arrow)) ]
            | arrow <- rolesOf t ]
          ++ [ (Iri (roleIri t arrow), score ++ "role_fulfilled_by", Iri (iriOf g a))
             | (_, _, a, arrow) <- involved t ]
          ++ [ (Iri (threatIri t), score ++ "caused_by_failure", Iri (strategyIri x))
             | (_, s, x, _) <- edgesOfKind "CausedByEdge", s == t, isStrategy x ]
          ++ [ (Iri (threatIri t), score ++ "triggered_by", Iri (strategyIri x))
             | (_, s, x, _) <- edgesOfKind "TriggeredByEdge", s == t ]
          ++ [ (Iri (roleIri t r), score ++ "role_has_cause", Iri (causeIri x))
             | (_, s, x, arrow) <- edgesOfKind "CausedByEdge", s == t
             , Just r <- [roleOfEdge t arrow x] ]
          ++ [ (Iri (roleIri t r), score ++ "role_has_cause", Iri (strategyIri x))
             | (_, s, x, arrow) <- edgesOfKind "TriggeredByEdge", s == t
             , Just r <- [roleOfEdge t arrow x] ]
          ++ [ (Iri (roleIri t r), score ++ "role_has_effect", Iri (propIri x))
             | (_, s, x, arrow) <- edgesOfKind "InducesEdge", s == t
             , Just r <- [roleOfEdge t arrow x] ]
        | t <- nodes, isThreat t ]

    -- A cause is a property, or a control strategy, which has its own class.
    causeIri x = if isStrategy x then strategyIri x else propIri x

    -- the role of a threat whose asset owns the property, else its first role
    roleOf t x =
      let rs = involved t
          own = Map.lookup x owner
      in listToMaybe ([ r | r@(_, _, a, _) <- rs, Just a == own ] ++ take 1 rs)

    uniqueness arrow = case uniquenessOf (roleAnnotation dm) (Eid (EdgeId arrow)) of
      UniqueRole     -> "UniqueRole"
      NonUniqueRole  -> "NonUniqueRole"
      ProhibitedRole -> "ProhibitedRole"
