{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE DataKinds #-}

-- | __A model as the calculator takes it__: a domain graph and a causal model,
-- built from declarations.
--
-- 'Declarations' are the types and relations of a domain and the classes and
-- edges typed over them, as plain tables. Where they come from is not this
-- module's business: "Spyderisk.Turtle.Causal" reads them off a generated
-- causal model, and a test states them directly. 'buildExchange' makes the two
-- typed graphs from them and checks both, and 'declarationsOf' reads them back
-- off a model.
--
-- This is the half of an input that carries no likelihood and no population:
-- everything here is a statement /about the model/, at no scale.
-- "Spyderisk.Exchange.Values" is the other half.
--
-- == The domain half is there for typing, and once for more
--
-- The domain graph is there because the lift reads it __for typing__: which
-- core kind a class or edge ultimately has, which decides whether a gate is
-- conjunctive, whether an edge is negative, and which classes carry priors.
--
-- __The pairing behind an OR node is an edge, and is easy to leave out.__
-- @undermines@ says a behaviour erodes a trustworthiness attribute, and the
-- lift places a disjunction there: a threat caused by an attribute is really
-- caused by that attribute or one of its duals. It must be stated at __both__
-- levels, because the two say different things — the arrow is about types and
-- cannot identify instances (a model with twelve offices has twelve
-- @Accessible@ classes), and the edge says which pair with which:
--
-- @
--   arrow  undermines  Accessible  Inaccessible  UnderminesEdge
--   edge   e05  undermines  Office-World-Accessible  Office-World-Inaccessible
-- @
--
-- Omit the edge and the model builds, validates and solves with the
-- disjunction quietly missing
-- (@exchange\/X7-the-model-s-undermines-edges-place-the-disjunctions@). Omit
-- the arrow and the edge has nothing to be typed to, so the model is
-- __refused__ — the better of the two failures
-- (@exchange\/X7b-dropping-a-domain-undermines-arrow-is-refused@).
--
-- == The core vocabulary is not tabulated here
--
-- A core kind is the identifier of a node or edge of
-- 'Spyderisk.Model.Core.anchoredCore', spelled exactly as that module spells
-- it — @ThreatNode@, @CausedByEdge@, and so on.  'buildExchange' looks each one
-- up in the core graph rather than in a table of its own, so the accepted
-- vocabulary cannot drift from the schema and a tenth core kind is accepted
-- the day it is added.  Checked by @exchange\/X9-every-core-kind-is-namable@.
--
-- == Identifiers carry a great deal
--
-- 'Spyderisk.Infer.Solver.Translate.toNetwork' collects classes and edges in
-- __identifier order__, and an edge's /name/ fixes its position in its child's
-- gate, because a gate's 'Spyderisk.Likelihood.API.Gate.EdgeSpec' list is built
-- in the order the edges were inserted.  Every exact carrier is indifferent to
-- that order, and an approximate one need not be.  So this module preserves
-- every identifier verbatim and invents none.
--
-- == The structural layer is optional
--
-- A full causal model is the structural model plus the causal nodes, so asset
-- classes, asset relations and @hasProperty@ edges belong in one.  __The lift
-- reads none of them__, so declarations written for the calculator may leave
-- them out and carry the causal classes and causal edges alone.
--
-- One rule if they are included: a domain graph must close, and an
-- @InvolvesEdge@ or an asset-relation arrow names asset types, so those arrows
-- and the types they point at are declared together or not at all.
--
-- Checked by @exchange\/the-assets-are-optional@ in
-- "Test.Spyderisk.ExchangeSpec".
--
-- == What does not travel
--
-- A 'Spyderisk.Model.Domain.DomainModel' is a domain graph plus two
-- annotations and two lists of rewrite rules; only the __graph__ is declared.
-- The rules have already fired — a causal model is their output — and neither
-- annotation is read by the lift: the arities that survive generation are the
-- per-edge 'Spyderisk.Model.Arity.CausalArities', which travel on the edges.
--
-- So declarations are enough to __solve__ a model and not enough to
-- __generate__ one.
module Spyderisk.Exchange.Model
  ( -- * A model, as declared
    ExchangeModel(..)
  , causalModelOf
    -- * Declarations
  , Declarations(..)
  , buildExchange
  , declarationsOf
    -- * The vocabularies, derived from the core schema
  , coreNodeKinds
  , coreEdgeKinds
  ) where

import Data.Set (Set)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.List (sort)

import Math.PQuiver (isValidLaxHom, mkLaxQuiverHom)
import Math.Preorder
       (Preorder, toList, toPreorder, trivialPreorder, unsafeDAG)
import Math.TypedGraph
       ( EdgeId(..), LaxQuiverHom(..), NodeId(..), PQuiver(..)
       , QuiverHom(..), cartesianLift, fibMap, fromList
       , getSubgraph, mkFiberedTypedGraph, mkQuiver
       , mkSubgraphOf, mkTypedGraph, qArrows, qObjects, setSourceArrowPreorder
       , setSourcePreorder, tgArrPreorder, tgBase, tgPreorder, tgTypeGraph )
import Spyderisk.Model.Arity (CausalArities, causalArity)
import Spyderisk.Model.Core
       ( CoreModel, anchoredCore, causalCoreModel
       , underminesEdge, inducesEdge, triggeredByEdge, hasControlEdge, causedByEdge
       , isCausalNode )
import Spyderisk.Model.Domain (DomainGraph, domainEdgeType, domainNodeType)
import Spyderisk.Model.Sort (Eid(..), Nid(..))
import Spyderisk.Model.System (CausalModel, SystemModel, systemEdgeType, systemNodeType)
import Spyderisk.Exchange.Syntax (Defect(..))
import Spyderisk.Vocab.Cardinality (Arity)

-- ---------------------------------------------------------------------------
-- The model

-- | __What the model half of an input denotes.__
--
-- The domain graph is not a field: it is @'tgTypeGraph' . 'exCausal'@, and
-- holding it twice would let the two disagree.
--
-- __'exCausal' is the /whole/ model the file declared__ — 'SystemModel', not
-- 'CausalModel' — because a file may optionally state assets and
-- @hasProperty@ edges (@exchange\/the-assets-are-optional@), and 'CausalModel'
-- cannot hold one at all now that it is typed apart from 'SystemModel'.  The
-- name is kept for continuity with what it always meant: 'causalModelOf' is
-- where the narrowing a caller of "Spyderisk.Infer" actually needs happens.
data ExchangeModel = ExchangeModel
  { exAbout   :: Maybe String
    -- ^ The @about@ line, if the file had one.  Provenance; nothing reads it.
  , exCausal  :: SystemModel
  , exArities :: CausalArities
    -- ^ The arity each edge was written with.  An edge written without one is
    -- absent here, and the lift gives it the intrinsic default for its core
    -- kind.
  }

-- | __Narrow a file's model down to what the calculator reads.__  Every
-- causal-typed class and edge 'exCausal' declared, retyped over
-- 'Spyderisk.Model.Domain.CausalDomainGraph' — no asset, no structural
-- relation, exactly as 'Spyderisk.Infer' requires.
--
-- Built the same way 'Spyderisk.Model.Generate.narrowToCausal' narrows a
-- generated model: filter the file's own domain declarations down to the five
-- purely-causal core edge kinds and the causal core nodes, type a fresh
-- 'Spyderisk.Model.Domain.CausalDomainGraph' against them, and use it as the
-- 'Math.TypedGraph.SubgraphOf' target 'Math.TypedGraph.cartesianLift' needs.
-- Fails only if the file's own declarations are somehow inconsistent with
-- themselves, which 'buildExchange' has already ruled out by the time this is
-- called.
causalModelOf :: ExchangeModel -> Either [Defect] CausalModel
causalModelOf ex = case built of
    Just cm -> Right cm
    Nothing -> Left [ Defect 0 "" "the causal-only projection of this model \
                                  \failed to construct; the file's own \
                                  \declarations are inconsistent" ]
  where
    full = exCausal ex
    dg   = tgTypeGraph full

    causalNodes = Set.filter (isCausalNode . domainNodeType dg . Nid)
                    (qObjects (tgBase dg))
    causalEdges = Map.filterWithKey
                    (\e _ -> domainEdgeType dg (Eid e) `elem`
                               [underminesEdge, inducesEdge, triggeredByEdge
                               , hasControlEdge, causedByEdge])
                    (qArrows (tgBase dg))

    built = do
      q <- mkQuiver causalNodes causalEdges
      laxH <- mkLaxQuiverHom
                (PQuiver q trivialPreorder trivialPreorder)
                (PQuiver (tgBase causalCoreModel) (tgPreorder causalCoreModel) (tgArrPreorder causalCoreModel))
                (fromList [ (n, unNid (domainNodeType dg (Nid n))) | n <- Set.toList causalNodes ])
                (fromList [ (e, unEid (domainEdgeType dg (Eid e))) | e <- Map.keys causalEdges ])
      causalDg <- mkTypedGraph laxH causalCoreModel
      tok      <- mkSubgraphOf full causalDg
      Just (getSubgraph (cartesianLift tok full))

-- ---------------------------------------------------------------------------
-- The vocabularies

-- | __Every core node kind a @type@ line may name__, which is every node of
-- 'Spyderisk.Model.Core.anchoredCore'.  Derived, so it cannot fall behind the
-- schema.
coreNodeKinds :: Set NodeId
coreNodeKinds = qObjects (tgBase (anchoredCore :: CoreModel))

-- | __Every core edge kind an @arrow@ line may name.__  As 'coreNodeKinds'.
coreEdgeKinds :: Set EdgeId
coreEdgeKinds = Map.keysSet (qArrows (tgBase (anchoredCore :: CoreModel)))

-- ---------------------------------------------------------------------------
-- Declarations

-- | __The declarations of a model__, after field checking and before any graph
-- is built: the domain's types and relations, and the classes and edges typed
-- over them.  A file's lines are these, one for one.
data Declarations = Declarations
  { declTypes    :: [(String, String)]                 -- name, core kind
  , declArrows   :: [(String, String, String, String)] -- name, src, tgt, core kind
  , declIsa      :: [(String, String)]
  , declArrowIsa :: [(String, String)]
  , declClasses  :: [(String, String)]                 -- name, domain type
  , declEdges    :: [(String, String, String, String, Maybe Arity)]
  } deriving (Eq, Show)

-- | __A model's declarations, read back off it.__ The inverse of
-- 'buildExchange' up to the order of the lists: building from the result gives
-- a model with the same types, relations, classes, edges and arities.
--
-- Takes the /whole/ declared model ('SystemModel'), not the narrow
-- 'CausalModel' — see the header of 'ExchangeModel' for why.  Everything is in
-- identifier order, which is also the order the lift reads it in.
--
-- \(O(n \log n)\) for \(n\) elements across the two graphs: one traversal
-- each, with a typing lookup per element.
declarationsOf :: SystemModel -> CausalArities -> Declarations
declarationsOf cm arities = Declarations
  { declTypes    = [ (n, coreNodeOf (NodeId n)) | NodeId n <- Set.toList (qObjects (tgBase dg)) ]
  , declArrows   = [ (e, s, t, coreEdgeOf (EdgeId e))
                   | (EdgeId e, (NodeId s, NodeId t)) <- Map.toList (qArrows (tgBase dg)) ]
  , declIsa      = sort [ (c, p) | (NodeId c, NodeId p) <- toList (tgPreorder dg) ]
  , declArrowIsa = sort [ (c, p) | (EdgeId c, EdgeId p) <- toList (tgArrPreorder dg) ]
  , declClasses  = [ (n, domainNodeOf (NodeId n)) | NodeId n <- Set.toList (qObjects (tgBase cm)) ]
  , declEdges    = [ (e, domainEdgeOf (EdgeId e), s, t, causalArity arities (Eid (EdgeId e)))
                   | (EdgeId e, (NodeId s, NodeId t)) <- Map.toList (qArrows (tgBase cm)) ]
  }
  where
    dg = tgTypeGraph cm
    coreNodeOf   n = let NodeId k = unNid (domainNodeType dg (Nid n)) in k
    coreEdgeOf   e = let EdgeId k = unEid (domainEdgeType dg (Eid e)) in k
    domainNodeOf n = let NodeId k = unNid (systemNodeType cm (Nid n)) in k
    domainEdgeOf e = let EdgeId k = unEid (systemEdgeType cm (Eid e)) in k

-- | __Stages 3 and 4__: the two graphs built from declarations, and checked.
-- Every defect it can find, located, rather than the first.
--
-- \(O(n \log n)\) for \(n\) declarations.
buildExchange :: Maybe String -> Declarations -> Either [Defect] ExchangeModel
buildExchange about decls = do
  (dg, cm) <- buildGraphs decls
  () <- checkValidity dg cm
  pure ExchangeModel
    { exAbout   = about
    , exCausal  = cm
    , exArities = Map.fromList
        [ (Eid (EdgeId e), a) | (e, _, _, _, Just a) <- declEdges decls ]
    }

-- Stage 3 ------------------------------------------------------------------

buildGraphs :: Declarations -> Either [Defect] (DomainGraph, SystemModel)
buildGraphs ds = do
  dg <- buildDomain ds
  cm <- buildCausal ds dg
  pure (dg, cm)

buildDomain :: Declarations -> Either [Defect] DomainGraph
buildDomain ds
  | not (null bad) = Left bad
  | otherwise =
      case mkQuiver (Set.fromList nodeIds) (Map.fromList arrowEnds) of
        Nothing -> Left [ Defect 0 "" "the domain relations do not close over the domain types" ]
        Just q  ->
          let lax = LaxQuiverHom
                      { lhSrc    = PQuiver q trivialPreorder trivialPreorder
                      , lhTrg    = PQuiver (tgBase (anchoredCore :: CoreModel))
                                           (tgPreorder anchoredCore)
                                           (tgArrPreorder anchoredCore)
                      , lhObjMap = fromList [ (NodeId n, NodeId k) | (n, k) <- declTypes ds ]
                      , lhArrMap = fromList [ (EdgeId e, EdgeId k) | (e, _, _, k) <- declArrows ds ]
                      }
          in case mkTypedGraph lax anchoredCore of
               Nothing -> Left [ Defect 0 "" "the domain graph is not typed over the core schema" ]
               Just dg -> Right
                 ( setSourceArrowPreorder (preorderOf (declArrowIsa ds) EdgeId)
                 . setSourcePreorder      (preorderOf (declIsa ds)      NodeId)
                 $ dg )
  where
    nodeIds   = [ NodeId n | (n, _) <- declTypes ds ]
    arrowEnds = [ (EdgeId e, (NodeId s, NodeId t)) | (e, s, t, _) <- declArrows ds ]

    declared = Set.fromList [ n | (n, _) <- declTypes ds ]

    bad = concat
      [ dupes "type"  [ n | (n, _) <- declTypes ds ]
      , dupes "arrow" [ e | (e, _, _, _) <- declArrows ds ]
      , [ Defect 0 "" ("the type " ++ n ++ " has unknown core kind " ++ k)
        | (n, k) <- declTypes ds, not (Set.member (NodeId k) coreNodeKinds) ]
      , [ Defect 0 "" ("the relation " ++ e ++ " has unknown core kind " ++ k)
        | (e, _, _, k) <- declArrows ds, not (Set.member (EdgeId k) coreEdgeKinds) ]
      , [ Defect 0 "" ("the relation " ++ e ++ " names undeclared type " ++ x)
        | (e, s, t, _) <- declArrows ds, x <- [s, t], not (Set.member x declared) ]
      , [ Defect 0 "" ("isa names undeclared type " ++ x)
        | (a, b) <- declIsa ds, x <- [a, b], not (Set.member x declared) ]
      ]

buildCausal :: Declarations -> DomainGraph -> Either [Defect] SystemModel
buildCausal ds dg
  | not (null bad) = Left bad
  | otherwise =
      case mkQuiver (Set.fromList nodeIds) (Map.fromList edgeEnds) of
        Nothing -> Left [ Defect 0 "" "the causal edges do not close over the classes" ]
        Just q  ->
          let h = QuiverHom q (tgBase dg)
                    (fromList [ (NodeId n, NodeId t) | (n, t) <- declClasses ds ])
                    (fromList [ (EdgeId e, EdgeId a) | (e, a, _, _, _) <- declEdges ds ])
          in case mkFiberedTypedGraph h dg of
               Nothing -> Left [ Defect 0 "" "the causal model is not typed over the domain graph" ]
               Just cm -> Right cm
  where
    nodeIds  = [ NodeId n | (n, _) <- declClasses ds ]
    edgeEnds = [ (EdgeId e, (NodeId s, NodeId t)) | (e, _, s, t, _) <- declEdges ds ]

    classes = Set.fromList [ n | (n, _) <- declClasses ds ]
    types   = Set.fromList [ n | (n, _) <- declTypes ds ]
    arrows  = Set.fromList [ e | (e, _, _, _) <- declArrows ds ]

    bad = concat
      [ dupes "class" [ n | (n, _) <- declClasses ds ]
      , dupes "edge"  [ e | (e, _, _, _, _) <- declEdges ds ]
      , [ Defect 0 "" ("the class " ++ n ++ " has undeclared type " ++ t)
        | (n, t) <- declClasses ds, not (Set.member t types) ]
      , [ Defect 0 "" ("the edge " ++ e ++ " names undeclared relation " ++ a)
        | (e, a, _, _, _) <- declEdges ds, not (Set.member a arrows) ]
      , [ Defect 0 "" ("the edge " ++ e ++ " names undeclared class " ++ x)
        | (e, _, s, t, _) <- declEdges ds, x <- [s, t], not (Set.member x classes) ]
      ]

-- Stage 4 ------------------------------------------------------------------

-- | __Both typing morphisms, checked laxly.__
--
-- Laxly, and not strictly, because both of them are: a domain relation typed
-- to @causedBy@ may have a target typed to @AssetBehaviourNode@, which is
-- /below/ @causedBy@'s declared target @ThreatCauseNode@ in the core's ISA
-- preorder; and a class's @hasProperty@ edge is typed to a domain relation
-- whose source is a supertype of the class's own.  Strict endpoint
-- preservation would reject both, and both are what the schema is for.
checkValidity :: DomainGraph -> SystemModel -> Either [Defect] ()
checkValidity dg cm = case failures of
  [] -> Right ()
  fs -> Left fs
  where
    failures = concat
      [ [ Defect 0 "" "a domain relation's endpoints contradict the core schema \
                      \(its source or target does not type to a subtype of the \
                      \core edge's own)"
        | not (isValidLaxHom (fibMap dg)) ]
      , [ Defect 0 "" "a causal edge's endpoints contradict the domain graph \
                      \(its source or target does not type to a subtype of the \
                      \domain relation's own)"
        | not (isValidLaxHom (fibMap cm)) ]
      ]

-- ---------------------------------------------------------------------------
-- Helpers

dupes :: String -> [String] -> [Defect]
dupes what xs =
  [ Defect 0 "" ("two " ++ what ++ " declarations name " ++ x)
  | (x, n) <- Map.toList (Map.fromListWith (+) [ (x, 1 :: Int) | x <- xs ])
  , n > (1 :: Int) ]

preorderOf :: Ord a => [(String, String)] -> (String -> a) -> Preorder a
preorderOf [] _   = trivialPreorder
preorderOf ps mk  = toPreorder (unsafeDAG [ (mk c, mk p) | (c, p) <- ps ])
