{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilies #-}

-- | __The value architecture: a gate as an evaluator rather than a factor.__
--
-- The second of the two ways an implementation may present itself.
-- "Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics" asks for the
-- model as /factors/, which a local-computation algorithm combines and
-- marginalises.  This asks for it as an /evaluator/: the parents' values in,
-- the child's value out, one value per class and no joint anywhere.
--
-- @
--   'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.gateFactor'   a factor on parents ∪ {child}
--   'evGate'                                                                    parents' values -> child's value
-- @
--
-- An evaluator is strictly less than a factor — it fixes the direction of the
-- arrow, so no elimination order may reorder it — and correspondingly cheaper:
-- a width-1 representation with no frame to enumerate.  What it buys is that
-- 'Math.Lattice.Lattice' alone is enough to drive it, so
-- 'Math.LocalComputation.Algorithm.Kleene.kleeneValues' ascends to a least
-- fixpoint with no order, no treewidth and no combination.
--
-- == The two consumers
--
-- 'Spyderisk.Infer.Solver.Solve.tripleAll' runs the ascent directly, one value
-- per class, and is the cheapest solver in this library.
-- 'Spyderisk.Likelihood.Impl.Carrier.PerClass' wraps the same class into a
-- carrier, so that an evaluator can also be reached through the factor
-- interface and compared against it.
--
-- == The population is the implementation's own
--
-- 'EvPop' is an associated type rather than a fixed one: an evaluator over an
-- ordinal scale reads an ordinal population, one over counts reads counts, and
-- no algorithm written against this class names either.
module Spyderisk.Likelihood.API.GateEval
  ( GateEval(..)
  ) where

import Math.Lattice (Lattice)
import Spyderisk.Likelihood.API.Gate (Gate)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics (Approximation)

-- | __The gate evaluator, and the value it evaluates over.__
--
-- 'evGate' is the whole of an implementation's modelling content: two
-- implementations over the same @w@-shaped value that read a parent
-- differently differ in this method and in nothing else.
--
-- [E1 the floor is below every prior]
--     @'evFloor' ⊑ 'evPrior' k v@ for every population @k@ and value @v@,
--     which is what lets
--     'Math.LocalComputation.Algorithm.Kleene.kleeneValues' start its ascent
--     there.  Checked over both shipped evaluators by
--     @gateeval\/E1-THE-FLOOR-IS-THE-LEAST-VALUE-EVERY-PRIOR-REACHES@ in
--     "Test.Infer.PerClassSpec".
--
-- [E2 the gate is monotone in its parents]
--     @ws ⊑ ws' ⟹ 'evGate' g ws ⊑ 'evGate' g ws'@ pointwise.  The scale is
--     finite, so monotonicity is what makes the ascent terminate at a least
--     fixpoint rather than merely stop.  Checked over every edge shape by
--     @gateeval\/E2-THE-GATE-IS-MONOTONE-IN-ITS-PARENTS@ in
--     "Test.Infer.PerClassSpec".
class (Lattice w, Eq w) => GateEval w where
  -- | What one class's answer reduces to.
  type EvVal w

  -- | The population type this evaluator reads a gate at.
  type EvPop w

  -- | __\"Not known to fire\"__: the value a gate reads for a parent it does
  -- not have, and the value 'Math.ValuationAlgebra.marginalise' fills an
  -- unknown class with.
  evFloor :: w

  -- | __The gate, on values.__  The parents' values in edge order, the
  -- child's value out.
  evGate :: Gate (EvPop w) -> [w] -> w

  -- | An exogenous class's prior, at its population.
  evPrior :: EvPop w -> EvVal w -> w

  -- | One class's answer, read out.
  evRead :: w -> EvVal w

  -- | The value meaning \"does not fire\", in @'EvVal' w@.  Ambiguous in @w@,
  -- so call it by type application: @evNoFire \@w@.
  evNoFire :: EvVal w

  -- | This implementation's own claim about how it approximates.  Ambiguous in
  -- @w@, so call it by type application: @evApproximates \@w@.
  evApproximates :: Approximation
