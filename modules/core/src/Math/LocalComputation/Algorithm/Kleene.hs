{-# LANGUAGE ConstraintKinds #-}

-- | __The iterative cycle solver, and the wholly separate architecture built
-- on it.__
--
-- A cycle has no elimination order, so a solver has to do something other than
-- eliminate.  The classical answer is a least fixpoint on a complete lattice
-- (Kleene), and this module is that, written against
-- "Math.Lattice" and nothing else.
--
-- @
--   b⁰(a)     =  ⊥
--   bⁿ⁺¹(a)   =  bⁿ(a) ⊔ ( φ_a ⊗ ⨂_{p ∈ pa(a)} bⁿ(p) )↓{a}
-- @
--
-- iterated to stability.  Each variable holds one valuation on its own
-- singleton domain — a /belief/ — and the step recomputes it from its parents'
-- beliefs through that node's own factor.
--
-- __What makes this legitimate, and what makes it wrong.__  The step feeds a
-- variable's belief back into itself around the cycle, and a carrier that
-- holds one summary per variable cannot record that the two occurrences are
-- the same variable.  Under a non-idempotent @<.>@ that is loopy belief
-- propagation, and it double-counts.  Under an idempotent one — which is what
-- "Math.Lattice" is available for — combining a value with itself is
-- a no-op, so the double-counting is not merely small but /absent/.  So an
-- idempotent algebra may iterate a cyclic model and get a defensible answer,
-- and a probabilistic one must instead go through
-- "Spyderisk.Infer.Solver.Unroll".
--
-- __A whole-model solver, not a component solver.__  Kleene works on
-- /beliefs/ --- one valuation per variable, on that variable's own domain ---
-- and so cannot return a joint factor over a component for a junction tree to
-- propagate.  It is a top-level architecture of its own, with condensation
-- restored if the caller supplies the variables component by component.  It
-- computes the same __least fixpoint__ as
-- "Spyderisk.Infer.Solver.Unroll", by iteration rather than by finitely many
-- layered copies.
--
-- __Termination.__  On a finite lattice — a bounded chain of levels, say — the
-- ascending chain condition gives convergence outright.  The budget in
-- 'kleene' therefore fires only on a non-monotone step function, and is
-- reported as a failure.
module Math.LocalComputation.Algorithm.Kleene
  ( Beliefs
  , kleene
  , kleeneStep
  , kleeneByComponent
  , kleeneValues
  , sweepCount
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.ValuationAlgebra

-- | One valuation per class, each on that class's singleton domain.
type Beliefs v = Map VarId v

-- | One sweep: recompute every class from its own factors and its parents'
-- current beliefs.
--
-- @factorsOf a@ gives the factors whose \"child\" is @a@ — in practice the one
-- gate factor, or the one prior.  A class with no factors keeps its belief,
-- which is how a component's /interface/ variables are held fixed: pass them in
-- as the initial beliefs and give them no factors.
kleeneStep :: OrderedValuationAlgebra v
           => [VarId]             -- ^ the variables to recompute
           -> (VarId -> [v])      -- ^ the factors defining each class
           -> Beliefs v -> Beliefs v
kleeneStep active factorsOf bs =
  Map.union (Map.fromList [ (a, recompute a (bs Map.! a)) | a <- active ]) bs
  where
    recompute a b = case factorsOf a of
      []  -> b
      fs  -> let phi   = combineAll fs
                 need  = vDomain phi `domMinus` domSingleton a
                 known = [ v | p <- domElems need, Just v <- [Map.lookup p bs] ]
             in  marginalise (domSingleton a) (combineAll (phi : known))

-- | Iterate 'kleeneStep' to the least fixpoint.
--
-- Returns @Left@ with the last iterate if the budget runs out, so a truncated
-- run cannot be mistaken for a converged one.  The variables in @fixed@ keep
-- their supplied beliefs throughout, which is what lets the rest of the model
-- enter as fixed beliefs on a component's interface.
--
-- __The start is a parameter, and it is not the lattice's floor.__  This is the
-- subtlety worth stating, and it is why "Math.Lattice" carries no least element
-- at all.  The /lattice/ least valuation is the
-- all-'Math.Semiring.zero' one ('Math.LocalComputation.Carrier.Table.tabBottom'
-- builds it) --- and zero
-- annihilates under @<.>@, so combining a parent at @⊥@ with anything gives
-- @⊥@ and the iteration never leaves the floor.  The right starting point is
-- the /model's/ least element: \"this class is known not to fire\", which is
-- a one-variable factor with weight on the \"does not fire\" state and none
-- elsewhere.  The caller constructs it; 'Spyderisk.Infer.Solver.Solve.kleeneAll' is
-- where this project does.
--
-- The two are different because the lattice order on unnormalised valuations
-- and the modelling order on likelihoods are different orders.  The ascent is
-- still monotone in the lattice order, so convergence is unaffected; only the
-- floor moves.
kleene :: OrderedValuationAlgebra v
       => Int                    -- ^ iteration budget
       -> (VarId -> [v])       -- ^ the factors defining each class
       -> Beliefs v              -- ^ fixed beliefs, e.g. a component's interface
       -> Beliefs v              -- ^ initial beliefs of the variables to solve
       -> Either (Beliefs v) (Beliefs v)
kleene budget factorsOf fixed start0 = go budget (Map.union fixed start0)
  where
    active = Map.keys start0

    go 0 bs = Left bs
    go n bs
      | stable    = Right bs
      | otherwise = go (n - 1) bs'
      where
        stepped = kleeneStep active factorsOf bs
        bs'     = Map.union fixed (Map.unionWith vJoin bs stepped)
        stable  = and [ vLte v (bs' Map.! a) && vLte (bs' Map.! a) v
                      | a <- active, let v = bs Map.! a ]

-- ---------------------------------------------------------------------------
-- Condensation, restored

-- | The same least fixpoint, solved __one component at a time__ in
-- topological order instead of by iterating the whole model.
--
-- __It is the same answer.__  The belief system's least fixpoint decomposes
-- along the condensation: a component depends only on components before it, so
-- freezing those and iterating this one to stability reaches exactly the values
-- the global iteration would have reached — a chaotic iteration converges to
-- the same fixpoint whatever the schedule, and a topological schedule is the
-- one that revisits least.  A test asserts that 'kleeneByComponent' and
-- 'kleene' agree.
--
-- __It is cheaper, and by how much.__  Global iteration pays the model's
-- /depth/: a value at the top of an acyclic chain of @n@ variables needs @n@
-- sweeps over /every/ class to reach the bottom.  Per component, an acyclic
-- singleton is one update and a cyclic component iterates only over its own
-- members.  That depth factor is exactly what a solver gives up by not
-- condensing, and it is the whole content of "Math.LocalComputation.Algorithm.Condense"
-- being a separate part.
--
-- __This cannot be used as a per-component cycle solver.__  Such a solver
-- hands the junction tree a factor on
-- @interface ∪ members@, and the junction tree is undirected: it has no
-- notion of \"the interface has already been computed\", so it could not
-- supply the beliefs this needs.  Sweeping components in topological order is
-- a different architecture, not a component of the factor one — which is why
-- it lives here beside 'kleene' rather than in @Solve@'s parameter list.
kleeneByComponent :: OrderedValuationAlgebra v
                  => Int                  -- ^ iteration budget per component
                  -> (VarId -> [v])     -- ^ the factors defining each class
                  -> [Domain]           -- ^ components, parents first
                  -> Beliefs v            -- ^ initial belief of every class
                  -> Either (Beliefs v) (Beliefs v)
kleeneByComponent budget factorsOf comps start = go comps start
  where
    go []         bs = Right bs
    go (ms : rest) bs =
      case kleene budget factorsOf (Map.withoutKeys bs keys)
                  (Map.restrictKeys bs keys) of
        Left  bad -> Left bad
        Right bs' -> go rest (Map.union bs' bs)
      where keys = domKeySet ms

-- ---------------------------------------------------------------------------
-- The same fixpoint, on values

-- | __Kleene over plain values__: no domains, no factors, no marginalisation.
--
-- @
--   x⁰(a)    =  the caller's floor
--   xⁿ⁺¹(a)  =  xⁿ(a)  ⊔  step a [ xⁿ(p) | p <- parents a ]
-- @
--
-- The step is a __gate evaluator__ — the parents' values in, the child's value
-- out — and not a factor, so this needs 'Lattice' and nothing else.  That is
-- the difference from 'kleene' above.  It is the shape of the Java Spyderisk's
-- algorithm, which carries one value per class and never forms a factor.
--
-- __What it gives up.__  A value per class is a width-1 representation, so
-- nothing here can track a joint: two classes driven by a common cause are
-- combined as though unrelated.  Over a /totally ordered idempotent/ semiring
-- with a __monotone__ model that costs nothing (the threshold decomposition —
-- see "Test.Infer.ArchitectureSpec"); otherwise it is the width-1 error.
--
-- __Termination.__  As 'kleene': on a finite lattice the ascending chain
-- condition gives convergence, so the budget fires only on a non-monotone
-- step.
--
-- \(O(D \cdot E)\) for a model of depth \(D\) and \(E\) edges: one sweep
-- moves information one hop.
kleeneValues :: (Lattice l, Eq l)
             => Int                        -- ^ iteration budget
             -> (VarId -> [VarId])         -- ^ the parents of a class
             -> (VarId -> [l] -> l)        -- ^ the gate at a class
             -> Map VarId l                -- ^ the floor, one value per class
             -> Either (Map VarId l) (Map VarId l)
kleeneValues budget parentsOf step = go budget
  where
    go 0 xs = Left xs
    go n xs
      | xs' == xs = Right xs
      | otherwise = go (n - 1) xs'
      where
        xs' = Map.mapWithKey bump xs
        bump a x = vJoin x (step a [ Map.findWithDefault x p xs | p <- parentsOf a ])

-- | How many class updates a schedule performs, as a cost proxy.
--
-- Counts one per class per sweep, so a global iteration over @n@ variables for
-- @k@ rounds is @n * k@ and a topological pass over singletons is @n@.  Used
-- by @architecture\/condensation-earns-its-keep@ to measure the depth factor.
sweepCount :: Int -> [Domain] -> Int
sweepCount rounds = sum . map (\ms -> rounds * length ms)
