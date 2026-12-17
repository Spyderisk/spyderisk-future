{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | The Boolean semiring @({0,1}, ∨, ∧)@ over the same positional table
-- carrier --- which turns the junction tree into a __constraint solver__.
--
-- Nothing in "Math.ValuationAlgebra" or "Math.LocalComputation.Algorithm.JunctionTree"
-- mentions beliefs, probability, or uncertainty of any kind.  They are stated
-- over combination and marginalisation, and those are the operations of a
-- /valuation algebra/, of which probability is one instance among many.  This
-- module is the demonstration: change the semiring and the identical algorithm
-- solves a different problem.
--
-- @
--   semiring                    combine   marginalise   the problem
--   (ℝ≥0, +, ×)                 product   sum           marginal probability
--   ({0,1}, ∨, ∧)               and       exists        constraint satisfaction
--   (ℕ∪{∞}, min, +)             add       minimum       ranking \/ least cost
--   ([0,1], max, ×)             product   maximum       most probable explanation
-- @
--
-- Under the Boolean reading a factor is a __constraint__: the set of
-- assignments it permits.  'Math.ValuationAlgebra.combine' is
-- conjunction of constraints, 'Math.ValuationAlgebra.marginalise' is
-- existential quantification, and the junction tree is
-- (non-serial) dynamic programming over a tree decomposition --- which is the
-- standard way to solve a constraint network in time exponential in treewidth
-- rather than in the number of variables.
--
-- So beliefs are not special.  What the algorithm needs is a commutative
-- semiring and a lattice of domains; what /we/ additionally need is the
-- guarantee that the answers mean likelihoods, and that now lives in the
-- carriers' laws rather than in a Markov layer.
--
-- __The 'Spyderisk.Likelihood.API.Tabular.TabularModel' instance is an
-- orphan.__  The semiring is general mathematics and the class is the
-- Spyderisk model boundary, so the instance has no home in either module.
-- Harmless here: the library is closed and always ships it, so no second,
-- conflicting instance can exist.
module Spyderisk.Likelihood.Impl.Value.SemiBool
  ( module Math.Semiring.Bool
  , constraint
  ) where

import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Math.Semiring.Bool
import Spyderisk.Likelihood.Impl.Value.SemiProb (gateOut)
import Math.Metric

-- | Reachability has no population content: "can this fire at all" is the same
-- question for one instance and for a thousand.  So this carrier keeps Boolean
-- frames and never spreads a count.
--
-- An error rather than a plausible indicator, for the reason given in
-- "Spyderisk.Likelihood.Impl.Value.SemiOrdinal": dead and wrong is worse than absent.
-- | Boolean frames, so no count is ever spread.
drivenB :: a
drivenB = error
    "Spyderisk.Likelihood.Impl.Value.SemiBool: driven is unreachable. Reachability has \
    \no population content, so this carrier keeps Boolean frames."

instance TabularModel B where
  type MVal B = Bool
  type MPop B = Double

  -- A bit: reachability has no population content, so a class is reachable or
  -- it is not.
  type MState B = Bool

  -- Boolean frames: a class is reachable or not, whatever its population.
  frameSize _ = 2

  -- Reachability has no population content, so every population is answered
  -- as though it were 1.
  frameApproximates = PopulationBlind

  stateAt _ i = i /= 0
  driven _ _ _ _ _ _ = drivenB

  noFire = False

  -- Identical to the probability instance at population 1: a gate permits
  -- exactly the rows its logic allows.  Only the semiring differs.
  gateRow g ks child
    | gateOut g ks == child = B True
    | otherwise             = B False

  priorRow _ allowed k = B (allowed == k)

  -- "Is @True@ still reachable?"  Contrast the probability instance, which
  -- renormalises here; a Boolean semiring has nothing to renormalise.
  readFrame ws = case [ v | (True, B v) <- ws ] of
    (v : _) -> v
    []      -> False

-- | A constraint given as the predicate it permits, over a set of classes.
-- The predicate reads the assignment by class, so it does not depend on the
-- domain's internal order.
constraint :: [ClassId] -> ((ClassId -> Bool) -> Bool) -> Tab B
constraint dom p = mkTab [ (c, 2) | c <- dom ] (\at -> B (p (\c -> at c /= 0)))

-- | The __discrete metric__: the semiring is Boolean, so two values are equal or they are not and
-- there is nothing between them.  M1--M3 hold trivially, and a carrier over
-- this semiring is exact at @vEps = 0@.
instance MetricSpace B where
  dist a b = if a == b then 0 else 1
