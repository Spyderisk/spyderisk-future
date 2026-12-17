{-# LANGUAGE ConstraintKinds #-}

-- | __The likelihood API: everything a user supplies, in one place.__
--
-- The likelihood model is the __parameter__ of the inference layer, not a part
-- of it, and it is three modules of its own.  This is the first:
--
-- @
--   Spyderisk.Likelihood.API    THE INTERFACE.  What a user implements, and
--                               all that a solver sees of it.
--   Spyderisk.Likelihood.Impl   the implementations shipped with the library
--   Spyderisk.Infer.Solver      the algorithms, over this interface and a
--                               lifted causal network
-- @
--
-- The direction is one-way and checked: @Spyderisk.Infer.*@ reads this module
-- and never @Spyderisk.Likelihood.Impl.*@, so an algorithm cannot know which
-- implementation it is running, and nothing under @Spyderisk.Likelihood.*@
-- reads @Spyderisk.Infer.*@ or @Spyderisk.Model.*@, because a parameter does
-- not depend on what it parameterises.  @doc-src\/check-layers.sh@ is the
-- check, and @make test@ runs it.
--
-- Nothing in @Solver@ mentions a semiring, a state or a probability.  A
-- representation that implements this module is a carrier, and every solver
-- runs over it.
--
-- == The classes
--
-- @
--   'ValuationAlgebra'                        ⊗, ↓                   "Math.ValuationAlgebra"
--   'Lattice'                                 + ⊔, ⊑                 the induced order
--   'SemiringValuationAlgebra'                + ⊕, z_d, e_d          the full algebra
--   'MetricSpace'                             d          INDEPENDENT "Math.Metric"
--   'LaxValuationAlgebra'                     + vEps     INDEPENDENT V1--V5 up to a tolerance
--   'LikelihoodCalculationModelAlgebra'       the algebra and its claimed error, conjoined
--   'LikelihoodCalculationModelSemantics'     the model boundary     "Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics"
--   ---------------------------------------------------------------------------
--   'LikelihoodCalculationModel'              the two above, conjoined — what a caller asks for
--   'IdempotentValuation'                     a marker           OPTIONAL, unlocks Kleene
--   'DivisibleValuation'                      ⊘                  OPTIONAL, unlocks HUGIN
-- @
--
-- The first three lines are a chain: @⊔@ /is/ @⊕@ (law C5), so a carrier that
-- can add can order, and 'Lattice' is a superclass rather than an opt-in.  The
-- metric is genuinely independent.
--
-- __What each class is.__
--
--   * 'ValuationAlgebra' is what every solver reads: a belief over a set of
--     classes, combined and marginalised.
--   * 'Lattice' is @⊔@ and @⊑@, the fibrewise sum and its induced relation.
--     Every carrier here has it.
--   * 'MetricSpace' is the distance an approximate carrier states its error
--     in.  'Exact' is the wrapper placing exactness at @'vEps' = 0@ under the
--     discrete metric.
--   * 'SemiringValuationAlgebra' supplies the two operations 'ValuationAlgebra'
--     withholds: the fibrewise sum @⊕@ and the domain-indexed constants.  With
--     them the algebra is a /semiring induced valuation algebra/; see
--     "Math.ValuationAlgebra".
--   * 'LikelihoodCalculationModelSemantics' is where a Spyderisk causal model becomes factors and an
--     answer comes back out.
--
-- == The three optional extras
--
-- @
--   'IdempotentValuation' v                      unlocks the fixpoint family (Kleene)
--   'DivisibleValuation' v                       unlocks HUGIN
--   'Spyderisk.Likelihood.API.Tabular.TabularModel' s  unlocks "Spyderisk.Infer.Solver.Enumerate",
--                                                 and supplies a 'LikelihoodCalculationModelSemantics'
--                                                 for the table-shaped carriers
-- @
--
-- 'IdempotentValuation' is a marker with no operations and one law, @f ⊕ f =
-- f@.  It is what a fixpoint solver asks for, and what @Tab P@ does not
-- supply: @(ℝ≥0, +, ×)@ is not idempotent, so that carrier's @⊔@ computes but
-- does not order.  Note that the /operations/ are present there regardless —
-- the refusal is of the law, at the marker, and not of an instance.
--
-- 'DivisibleValuation' is @⊘@, and it is the __opposite__ demand on the same
-- neighbourhood: 'Spyderisk.Infer.hugin' divides a separator back out of a
-- clique, which requires that @⊗@ kept enough to divide.  __No carrier here
-- has both__, and that is structural rather than incidental — an idempotent
-- scale has @a ⊗ a = a@, so a repeated factor leaves no trace to remove, while
-- a scale that accumulates has a trace to remove and no fixpoint to ascend to.
-- @Tab P@ is the one divisible carrier; the ordinal ones are the idempotent
-- ones.  Each unlocks exactly the architecture the other cannot run.
--
-- 'Spyderisk.Likelihood.API.Tabular.TabularModel' is a construction path, not an
-- obligation: give the model one cell at a time over a finite state space and
-- "Spyderisk.Likelihood.Impl.Carrier.Table" and
-- "Spyderisk.Likelihood.Impl.Carrier.Factored" are filled in, which is what every
-- specification in "Spyderisk.Likelihood.Impl" does.  A representation whose
-- content is a joint rather than a grid — correlated marginals, a copula, a
-- moment summary — implements 'LikelihoodCalculationModelSemantics' directly.
--
-- == The three obligations, as two named halves and their conjunction
--
-- 'LikelihoodCalculationModel' is the conjunction: the algebra, the error the
-- carrier claims, and the model boundary.  It is what a /caller/ of the
-- calculator asks for, split into 'LikelihoodCalculationModelAlgebra' (the
-- algebra and its claimed error) and 'LikelihoodCalculationModelSemantics'
-- (the model boundary), named separately because each is independently
-- useful to state.
--
-- __The solvers do not use it.__  Each asks for the least it needs —
-- @'Math.LocalComputation.Algorithm.Ctx' a v@ is 'ValuationAlgebra' for most
-- algorithms and 'Math.Lattice.OrderedValuationAlgebra' for Kleene, and only
-- "Spyderisk.Infer.Solver.Solve" mentions 'LikelihoodCalculationModelSemantics'.
module Spyderisk.Likelihood.API
  ( -- * What a carrier must supply, in one constraint
    LikelihoodCalculationModel
    -- * The two halves of that constraint
  , LikelihoodCalculationModelAlgebra
    -- * The algebra
  , module Math.ValuationAlgebra
    -- * The metric an approximate carrier states its error in
  , module Math.Metric
    -- * The fixpoint ascent, and the marker that licenses it
  , module Math.Lattice
    -- * Division, and the architecture it licenses
  , module Math.LocalComputation.Divisible
    -- * The model boundary, and the pointwise construction path
  , module Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
  ) where

import Math.Lattice
import Math.LocalComputation.Divisible
import Math.Metric
import Math.ValuationAlgebra
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics

-- | __The algebra half: combination, marginalisation, and the error a
-- carrier claims for them.__
--
-- @
--   'SemiringValuationAlgebra' v   ⊗, ↓, ⊕, z_d, e_d   the algebra
--   'LaxValuationAlgebra' v        vEps                 the error it claims
-- @
--
-- A constraint synonym, introducing no operations.
--
-- 'LaxValuationAlgebra' is required here and not by
-- 'SemiringValuationAlgebra': the algebra is defined without a metric, and it
-- is this calculator that requires every carrier to state an error.  An exact
-- carrier discharges it by wrapping in 'Exact', which sets @'vEps' = 0@.
--
-- __'Lattice' comes with the first conjunct__, being its superclass, so every
-- carrier satisfying this has @⊔@ and @⊑@.  What no carrier gets for free is
-- 'IdempotentValuation', which is why that one is named at the solvers that
-- need it instead of here.
type LikelihoodCalculationModelAlgebra v =
  (SemiringValuationAlgebra v, LaxValuationAlgebra v)

-- | __Everything the calculator asks of a carrier.__
--
-- @
--   'LikelihoodCalculationModelAlgebra' v      ⊗, ↓, ⊕, z_d, e_d, vEps   the algebra and its claimed error
--   'LikelihoodCalculationModelSemantics' v    factors and readout       the model boundary
-- @
--
-- A constraint synonym, introducing no operations: there is no instance to
-- declare, a carrier satisfies it exactly when it has both halves, and a
-- carrier missing one gets an error naming /that/ class.
type LikelihoodCalculationModel v =
  (LikelihoodCalculationModelAlgebra v, LikelihoodCalculationModelSemantics v)
