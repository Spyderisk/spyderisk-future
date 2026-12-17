-- | __How the work is divided.__
--
-- Condense the model into strongly connected components, topologically
-- ordered.  Every component is then either trivial — one node with no
-- self-loop, ready for the DAG solver — or a genuine cycle, which
-- "Spyderisk.Infer.Solver.Unroll" replaces with finitely many acyclic copies
-- before the DAG solver ever sees it.
--
-- __This needs no algebra at all.__  It is a graph operation.
--
-- Declining to condense — treating the whole model as one component and
-- iterating over everything — costs a factor of the model's depth: a chain of
-- @n@ acyclic nodes is resolved in one pass by condensation and in @n@ passes
-- by global iteration; see "Math.LocalComputation.Algorithm.Kleene".
--
-- For a component @C@, its /interface/ is the set of variables outside @C@
-- that its factors mention: everything the rest of the model has to tell it,
-- plus everything it has to tell the rest.  'interfaceOf' computes it.
module Math.LocalComputation.Algorithm.Condense
  ( Component(..)
  , condense
  , interfaceOf
  , isCyclic
  , membersOf
  , feedbackVertexSet
  ) where

import Data.List (maximumBy)
import Data.Ord (comparing)

import Data.Graph (SCC(..), stronglyConnComp)

import Math.ValuationAlgebra (VarId, Domain, domain, domElems, domMinus, domSingleton)

-- | One strongly connected component: its variables, and whether it is a cycle.
--
-- A single node with a self-loop is 'CyclicComp' even though it has one
-- member, which is the distinction 'Data.Graph.SCC' draws with
-- 'AcyclicSCC' \/ 'CyclicSCC' and the one that matters here.
data Component
  = AcyclicComp VarId   -- ^ one node, no self-loop
  | CyclicComp  Domain    -- ^ a cycle, or a single self-looping node
  deriving (Eq, Show)

-- | Does this component need a cycle solver?
isCyclic :: Component -> Bool
isCyclic AcyclicComp{} = False
isCyclic CyclicComp{}  = True

-- | The variables of a component.
membersOf :: Component -> Domain
membersOf (AcyclicComp a) = domSingleton a
membersOf (CyclicComp cs) = cs

-- | Condense a graph, given as each node's parents, into components in
-- __topological order__: every component appears after all components it
-- depends on.
--
-- 'stronglyConnComp' returns components in reverse topological order with
-- respect to the edge direction it is given.  We give it @node → its
-- parents@, so its output order is already parents-first, which is the order a
-- forward solver wants.
condense :: [VarId] -> (VarId -> [VarId]) -> [Component]
condense nodes parents = map toComp (stronglyConnComp graph)
  where
    graph = [ (n, n, parents n) | n <- nodes ]

    toComp (AcyclicSCC n)
      | n `elem` parents n = CyclicComp (domSingleton n)  -- a self-loop is a cycle
      | otherwise          = AcyclicComp n
    toComp (CyclicSCC ns)  = CyclicComp (domain ns)

-- | Everything outside a component that its members' families mention.
--
-- Both directions are included: a cycle solver that enumerates the interface
-- must fix the component's /inputs/ (parents from outside) and must report on
-- whatever the outside /reads/ from it.  The resulting factor is on
-- @interface ∪ members@.
interfaceOf :: (VarId -> [VarId]) -> Component -> Domain
interfaceOf parents c = domain (concatMap parents (domElems ms)) `domMinus` ms
  where ms = membersOf c

-- ---------------------------------------------------------------------------
-- Breaking the cycles

-- | A __feedback vertex set__ of the sub-digraph induced on @vs@: a set whose
-- removal leaves no cycle.
--
-- Greedy by degree, so not minimum --- finding the minimum is NP-hard and the
-- difference does not matter at these sizes.  On the reference model the
-- greedy feedback sets are a small handful per cyclic component, against
-- interfaces an order of magnitude larger.  That gap is the whole argument for
-- unrolling: the cost of resolving a cycle should scale
-- with how tangled it is, not with how much of the model it touches.
--
-- Also needed for the /depth/ of an unrolling.  With the feedback set clamped,
-- the rest of the component is acyclic and settles in one sweep, so a monotone
-- system reaches its least fixpoint in at most @|fvs| + 1@ sweeps: each sweep
-- either turns on one more feedback node or has converged.
feedbackVertexSet :: Domain -> (VarId -> [VarId]) -> Domain
feedbackVertexSet vs0 parents = domain (go (domElems vs0) [])
  where
    go vs acc
      | not (hasCycle vs) = acc
      | otherwise =
          let v = maximumBy (comparing (degree vs)) vs
          in  go (filter (/= v) vs) (v : acc)

    inside vs v = filter (`elem` vs) (parents v)
    degree vs v = length (inside vs v)
                + length [ () | u <- vs, v `elem` inside vs u ]

    hasCycle vs = any (\v -> reaches vs v v) vs
    reaches vs s t = walk (inside vs s) []
      where
        walk []       _    = False
        walk (x : xs) seen
          | x == t        = True
          | x `elem` seen = walk xs seen
          | otherwise     = walk (inside vs x ++ xs) (x : seen)
