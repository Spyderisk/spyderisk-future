{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE PatternSynonyms #-}

-- | __What a causal edge means__: the language in which a local problem is
-- handed to an implementation.
--
-- "Spyderisk.Infer.Solver.Translate" writes a 'Gate' out of a causal model;
-- an implementation reads it through
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.gateFactor'.
--
-- A 'Gate' is /data/, not a function.  It says how many edges arrive at a
-- node, what each one carries, and how the contributions combine — leaving an
-- implementation free to analyse it (take its moments, differentiate it)
-- rather than only evaluate it.  Every carrier reads the same gates.
--
-- @
--   Combinator   Disjunctive | Conjunctive   how the edges join
--   Quantifier   Existential | Universal     any parent instance, or all
--   Polarity     Positive | Negative         the parent active, or inactive
--   Arity                                    from "Spyderisk.Vocab.Cardinality"
-- @
--
-- Populations appear only as the @pop@ parameter — 'gateNodePop' and each
-- edge's 'esParentPop' — so one model can be run under two value types by
-- 'mapGatePop' alone, without rebuilding its graph.
--
-- __A gate's arity is its edge count, and nothing more.__ 'gateArity' is
-- @length . edgeSpecs@.  Whether that count agrees with the node's in-degree
-- in a 'Spyderisk.Infer.Solver.Network.Network' is checked once, when
-- 'Spyderisk.Infer.Solver.Network.mkNetwork' assembles the graph and the gates
-- into a network — not here, and not again at every use.
--
--
module Spyderisk.Likelihood.API.Gate
  ( -- * Indices
    ClassId
  , Index
    -- * Gate vocabulary
  , Combinator(..)
  , Quantifier(..)
  , Polarity(..)
  , Cardinality(..)
  , Arity(..)
  , pattern OneToOne, pattern OneToMany, pattern ManyToOne, pattern AnyAny
  , reverseArity
  , EdgeSpec(..)
  , GateBody(..)
  , Gate(..)
  , gateArity
  , mkGate
  , mapGatePop
  , gatePop
  , edgePops
  , edgeSpecs
  ) where

import Spyderisk.Vocab.Cardinality
import Math.Graph (NodeId)

-- ---------------------------------------------------------------------------
-- Indices

-- | A class identifier — reuses the graph 'NodeId'.
type ClassId = NodeId

-- | A list of classes in which __duplicates are meaningful__: a repeat is an
-- un-merged shared variable.  @[]@ is the empty index.
--
-- Contrast 'Math.ValuationAlgebra.Domain', the sorted
-- duplicate-free set a valuation carries.
type Index = [ClassId]

-- ---------------------------------------------------------------------------
-- Gate vocabulary
--
-- Unchanged in meaning from the obsolete layer.  A 'Gate' is a /description/
-- of the model's logic at one node, not a function: an implementation is free
-- to analyse it — differentiate it, take its moments — rather than merely
-- evaluate it.

-- | How the per-parent contributions are joined at a node.
data Combinator = Disjunctive | Conjunctive
  deriving (Eq, Ord, Show)

-- | Whether an edge's contribution needs any or all of the parent instances.
data Quantifier = Existential | Universal
  deriving (Eq, Ord, Show)

-- | Whether the parent being active or inactive is what matters.  Only
-- @triggeredBy@ produces 'Negative'; see 'Spyderisk.Model.Core.triggeredByEdge'.
data Polarity = Positive | Negative
  deriving (Eq, Ord, Show)

-- | The label on one incoming edge: its 'Arity', the parent's population, and
-- the quantifier \/ polarity of the contribution.
data EdgeSpec pop = EdgeSpec
  { esMultiplicity :: Arity
    -- ^ How many parent instances one child instance sees, and vice versa.
  , esParentPop    :: pop
    -- ^ The population of the class at the far end.
  , esQuantifier   :: Quantifier
    -- ^ Whether one active parent instance suffices, or all are needed.
  , esPolarity     :: Polarity
    -- ^ Whether the parent's activity or its inactivity contributes.
  } deriving (Eq, Show)

-- | The body of an endogenous node's gate: its combinator, and its edges in
-- order.
data GateBody pop = Combine Combinator [EdgeSpec pop]
  deriving (Eq, Show)

-- | A node's gate: its own population, and the combination of its edges.
data Gate pop = Gate
  { gateNodePop :: pop
    -- ^ The population of the class this gate sits on.
  , gateBody    :: GateBody pop
    -- ^ The combinator and the edge specifications.
  } deriving (Eq, Show)

-- | The population of the node the gate sits on.
gatePop :: Gate pop -> pop
gatePop = gateNodePop

-- | The gate's edges, in order.
edgeSpecs :: Gate pop -> [EdgeSpec pop]
edgeSpecs g = case gateBody g of Combine _ es -> es

-- | The population of each parent, in edge order.  This is where a count
-- frame's size comes from: a parent class of population @n@ holds a count in
-- @{0..n}@, so its frame has @n + 1@ states.
edgePops :: Gate pop -> [pop]
edgePops = map esParentPop . edgeSpecs

-- | Number of incoming edges the gate expects.
gateArity :: Gate pop -> Int
gateArity = length . edgeSpecs

-- | Re-scale a gate's populations.  The population scalars are the only
-- carrier-specific part of a gate, so this is what lets one model run under
-- two value types without rebuilding its graph.  Checked by
-- @solve\/semiring-independence-*@ in "Test.Infer.SolveSpec".
mapGatePop :: (p -> q) -> Gate p -> Gate q
mapGatePop f (Gate np (Combine comb es)) =
  Gate (f np) (Combine comb (map (mapEdgePop f) es))

mapEdgePop :: (p -> q) -> EdgeSpec p -> EdgeSpec q
mapEdgePop f e = e { esParentPop = f (esParentPop e) }

-- | Build a gate from a list of edge specs, at whatever arity it has.
mkGate :: pop -> Combinator -> [EdgeSpec pop] -> Gate pop
mkGate np comb es = Gate np (Combine comb es)

-- The algebra that interprets these gates is
-- "Math.ValuationAlgebra"; this module is the vocabulary alone.
