{-# LANGUAGE DataKinds #-}

-- | __The three model levels a user's system passes through__, and the rule
-- applications that move it from one to the next.
--
-- @
--   TangibleModel     what the user asserts: asset instances and relations
--     StructuralDomainGraph-typed
--        |  applyStructuralRules   the domain's structural rules, to fixpoint
--   StructuralModel   plus the assets and relations those imply
--     the same type as TangibleModel
--        |  applyCausalRules       the domain's causal rules, to their closure
--   CausalModel       threats, behaviours, controls and the edges between
--     CausalDomainGraph-typed — __no structural node reaches it__
-- @
--
-- __The three are genuinely different Haskell types, not one shared alias.__
-- 'TangibleModel'\/'StructuralModel' are typed over
-- 'Spyderisk.Model.Domain.StructuralDomainGraph', so neither can hold a
-- threat or a behaviour; 'CausalModel' is typed over
-- 'Spyderisk.Model.Domain.CausalDomainGraph', so it cannot hold an asset —
-- 'Spyderisk.Infer.Solver.Translate.toNetwork' receives one and, by
-- construction, has nothing structural to read even by mistake. 'SystemModel'
-- — the union of the two — is what generation runs at internally, because a
-- causal rule's left-hand side may read a structural node
-- ("Spyderisk.Model.Domain"): 'applyCausalRules' widens onto it, runs the
-- rules, and narrows back down.
--
-- Both steps fire every rule at every match it has.  The structural step
-- repeats to a fixpoint, so its result is the least model closed under those
-- rules; the causal step does not, and 'applyCausalRules' says why.  Both
-- error out rather than return on an internal invariant violation, which
-- cannot arise from well-formed rules and a valid input model.
module Spyderisk.Model.System
  ( SystemModel
  , TangibleModel
  , StructuralModel
  , CausalModel
  , mkTangibleModel
  , applyStructuralRules
  , applyCausalRules
    -- * The typing morphism, in sorted identifiers
  , systemNodeType
  , systemEdgeType
    -- * Which classes the calculator computes
  , derivedClasses
  ) where

import Data.Maybe (fromJust)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Set (Set)

import Math.TypedGraph
import Math.TypedGraph.Rewrite (closure, closureRules)
import Math.TypedGraph.Union (widen)
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Spyderisk.Model.Core
  ( hasControlEdge, threatNode, assetBehaviourNode, controlStrategyNode )
import Spyderisk.Model.Domain

-- | A system model: instance nodes and edges typed over the /full/ domain
-- graph — the union of a domain's structural and causal halves. What
-- generation runs at internally; not what a caller of the modelling layer's
-- entry points receives.
type SystemModel    = FiberedTypedGraph DomainGraph

-- | A system model as the user asserts it, before any rule has fired — typed
-- over 'Spyderisk.Model.Domain.StructuralDomainGraph', so it can hold an asset
-- and its relations and nothing else.
type TangibleModel  = FiberedTypedGraph StructuralDomainGraph

-- | A tangible model closed under the domain's structural rules. The same
-- type as 'TangibleModel': nothing a structural rule can produce needs a
-- wider schema, and 'Spyderisk.Model.Generate.deriveUnderminesEdges' aside,
-- no domain in this codebase fires one at all.
type StructuralModel = TangibleModel

-- | The causal model: threats, behaviours, controls, trustworthiness
-- attributes and control strategies, and the causal edges between them —
-- typed over 'Spyderisk.Model.Domain.CausalDomainGraph', so no asset and no
-- structural relation reaches it. What 'Spyderisk.Infer' receives.
type CausalModel = FiberedTypedGraph CausalDomainGraph

-- | Build a tangible model from a typing morphism into the domain's
-- structural graph, validating that the morphism's target matches its base.
-- Returns Nothing if the target graph does not match.
mkTangibleModel :: DomainModel -> Hom -> Maybe TangibleModel
mkTangibleModel dm h = mkFiberedTypedGraph h (structuralGraph dm)

-- | Derive the structural model by exhaustively applying the domain model's
-- structural inference rules to the tangible model.
-- Crashes with an error on internal invariant violations (should not occur
-- with well-formed rules and a valid tangible model).
--
-- Produces the same model as
-- 'Spyderisk.Model.Generate.generateStructuralModel', which is this plus the
-- population every firing derives for the assets it creates.  Use that one
-- unless the grounding is genuinely not wanted.
applyStructuralRules :: DomainModel -> TangibleModel -> StructuralModel
applyStructuralRules dm tm =
  case closure (map getStructuralRule (structuralRules dm)) tm of
    Right result -> result
    Left  msg    -> error ("applyStructuralRules: " ++ msg)

-- | __Derive the causal model.__  Widens the structural model onto the full
-- domain schema — a causal rule's left-hand side may read a structural node,
-- so causal generation runs at the union
-- ("Spyderisk.Model.Domain") — applies the domain's causal inference rules
-- __to their closure__, and narrows the result back down to
-- 'CausalModel': every causal-typed node and edge the pass produced, and
-- nothing structural.
--
-- Each rule fires once at every match it has, and the passes repeat until
-- nothing new is added, so a rule that needs what another makes finds it
-- whatever order they are listed in ('Math.TypedGraph.Rewrite.closureRules').
--
-- Produces the same model as 'Spyderisk.Model.Generate.generateCausalModel',
-- which is this plus the populations and arities the firings determine, and
-- runs 'Spyderisk.Model.Generate.deriveUnderminesEdges' first.  Use that one
-- unless the grounding is genuinely not wanted.
applyCausalRules :: DomainModel -> StructuralModel -> CausalModel
applyCausalRules dm sm = fromJust $ do
  wide <- toFiberedTypedGraph <$> widen (domainEmbedStructural dm) (domainGraph dm) sm
  full <- case closure (closureRules (map getCausalRule (causalRules dm))) wide of
            Right result -> Just result
            Left  msg    -> error ("applyCausalRules: " ++ msg)
  tok  <- mkSubgraphOf full (causalGraph dm)
  Just (getSubgraph (cartesianLift tok full))

-- ---------------------------------------------------------------------------
-- The typing morphism, in sorted identifiers

-- | __The domain type of a model node.__  A system model is typed over the
-- domain graph, and this is that typing morphism read at 'Nid': one of the two
-- steps of the chain @System -> Domain -> Core@, the other being
-- 'Spyderisk.Model.Domain.domainNodeType'.
--
-- Together with the comatch accessors of "Spyderisk.Model.Generate" these are
-- the only sanctioned way to carry an identifier from one graph to another; see
-- "Spyderisk.Model.Sort".
--
-- \(O(\log n)\), one lookup in the typing morphism.
systemNodeType :: FiberedTypedGraph t -> Nid 'System -> Nid 'Domain
systemNodeType m = Nid . lhObj (fibMap m) . unNid

-- | __The domain type of a model edge.__  See 'systemNodeType'.
--
-- __Generalised beyond @'SystemModel'@__: the lookup reads only 'fibMap', which
-- needs nothing about @t@, so the same function reads a narrow
-- @'Spyderisk.Model.Domain.StructuralDomainGraph'@-typed model exactly as it
-- reads a full one. Every existing caller, which always passed a 'SystemModel',
-- is unaffected — @t@ is inferred as 'DomainGraph' there.
systemEdgeType :: FiberedTypedGraph t -> Eid 'System -> Eid 'Domain
systemEdgeType m = Eid . lhArr (fibMap m) . unEid

-- ---------------------------------------------------------------------------
-- Which classes the calculator computes

-- | __The classes whose likelihood is a function of other classes'.__  Every
-- other class of the model is an input and carries a prior.
--
-- Three kinds are derived:
--
--   * a __threat__ is caused by all its causes (a conjunction);
--   * an __asset behaviour__ is induced by any of its threats (a disjunction);
--   * a __control strategy that has controls__ fails if any of its controls
--     fails (a disjunction).  Both control strategies and controls are stated
--     as the likelihood that they /fail/, with the convention that a modal
--     state is true when a threat is not prevented, so "fails if any of its
--     controls fails" is the union of the controls' states.
--
-- A control strategy with no @hasControl@ edge has nothing to be derived from
-- and is an input, read from its prior.  Nothing in a generated model is
-- like that — a strategy is only generated beside the control it depends on —
-- but a hand-written model may state one, and a strategy with no controls
-- reading as a constant would be an invention.
--
-- This is the one place the decision is made.  'Spyderisk.Infer.Solver.Translate.toNetwork'
-- gives these classes gates, and 'Spyderisk.Exchange.Values.checkValues' reports
-- a prior stated for one as not read; both read it from here, so they cannot
-- disagree.  Checked by @translate\/a-control-strategy-is-the-union-of-its-controls@
-- in "Test.Infer.TranslateSpec".
--
-- \(O(n + e \log n)\): one pass over the nodes and one over the edges.
derivedClasses :: IsTypedGraph t
               => FiberedTypedGraph (TypedGraph PlainMap t) -> Set (Nid 'System)
derivedClasses cm = Set.fromList (filter derived nodes)
  where
    dg    = tgTypeGraph cm
    nodes = [ Nid (NodeId x) | NodeId x <- Set.toList (qObjects (tgBase cm)) ]
    coreOf n = domainNodeType dg (systemNodeType cm n)

    -- The sources of the model's hasControl edges: control strategies that
    -- have at least one control.
    withControls :: Set (Nid 'System)
    withControls = Set.fromList
      [ Nid s
      | (e, (s, _)) <- Map.toList (qArrows (tgBase cm))
      , domainEdgeType dg (systemEdgeType cm (Eid e)) == hasControlEdge ]

    derived n
      | ct == threatNode || ct == assetBehaviourNode = True
      | ct == controlStrategyNode                    = Set.member n withControls
      | otherwise                                    = False
      where ct = coreOf n
