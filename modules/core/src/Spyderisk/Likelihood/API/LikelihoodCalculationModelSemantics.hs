{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilies #-}

-- | __The model boundary.__  Where a Spyderisk causal model becomes factors,
-- and where an answer comes back out.
--
-- "Math.ValuationAlgebra" and "Math.Semiring" are stated without a single
-- Spyderisk word: a valuation algebra combines and marginalises, a semiring
-- adds and multiplies, and neither knows what a gate is.  This module is where
-- the two vocabularies meet.
--
-- Every entry point of "Spyderisk.Infer.Solver.Solve" is written against
-- 'LikelihoodCalculationModelSemantics', and against nothing more specific.
-- 'Spyderisk.Likelihood.API.Tabular.TabularModel' is one construction path to an
-- instance — the model given one cell at a time over a finite state space —
-- and every carrier shipped with this library is built that way; a
-- representation with its own joint structure — correlated marginals, a
-- copula, a moment summary — implements this class directly instead.
module Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
  ( -- * A class identifier
    --
    -- | Re-exported from "Spyderisk.Likelihood.API.Gate".  A /class/ is a population of
    -- exchangeable instances; it is a variable of the valuation algebra, and
    -- 'Math.ValuationAlgebra.VarId' is the same type under its mathematical name.
    ClassId
    -- * The boundary
  , LikelihoodCalculationModelSemantics(..)
    -- * A carrier's self-report of how it approximates
  , Approximation(..)
  , SummaryApprox(..)
  ) where

import Math.ValuationAlgebra (ValuationAlgebra)
import Math.LocalComputation.Approx (Summary)

import Spyderisk.Likelihood.API.Gate (ClassId, Gate)

-- | __How a carrier answers for a population, self-reported and trusted.__
--
-- A 'LikelihoodCalculationModelSemantics' instance states this about itself; nothing here recomputes it
-- from a frame size or any other probe, and nothing outside a carrier's own
-- tests checks that the claim is true — see
-- "Spyderisk.Likelihood.Impl.Value.SemiBool" and its neighbours for the claims
-- 'PopulationBlind' carriers make, and
-- 'Spyderisk.Likelihood.Impl.Carrier.Beta.betaEps' for a carrier holding itself to
-- a measured tolerance.  A carrier is trusted the same way any module in this
-- suite is: by its own tests, not by a check some other module runs on it.
--
-- __Extend this, do not work around it.__  A carrier that approximates in a
-- way none of these three constructors describe adds a case here, not a
-- bespoke check elsewhere.  This is meant to grow into a richer type as more
-- approximation schemes arrive, and every reader of 'approximates' should be
-- written expecting a new constructor rather than a second, competing
-- mechanism beside this one.
data Approximation
  = FullFrame
    -- ^ The frame is the full frame the population determines: nothing about
    -- the population is discarded, and no operation retracts.  Not named
    -- 'Math.ValuationAlgebra.Exact' — that name is taken by the unrelated
    -- exact-carrier wrapper of the same module family, and both are
    -- re-exported wholesale from "Spyderisk.Likelihood.API".
  | FixedFrame
    -- ^ The population is read — it shifts or summarises the answer — but the
    -- frame does not grow with it.  Everything the population says beyond what
    -- that fixed frame can hold is lost, so this is an approximation of a
    -- count frame and not a refusal to look.
  | PopulationBlind
    -- ^ Every population is answered as though it were 1 — existence only, no
    -- spread.  __Stronger than 'FixedFrame'__, and the distinction is the one
    -- worth keeping: a fixed frame still answers two populations differently,
    -- and a blind carrier does not answer them differently at all.
  | Retracts (Maybe Double)
    -- ^ Keeps a summary and retracts after every operation.  @'Just' eps@ is
    -- a tolerance measured against the exact reference (see
    -- 'Math.ValuationAlgebra.LaxValuationAlgebra'); @'Nothing'@ is a family
    -- that retracts but has not had one measured.
  deriving (Eq, Show)

-- | __A summary family's own claim about how it approximates__, independent
-- of which target algebra it is run through
-- 'Math.LocalComputation.Approx.Via'.
--
-- 'Math.LocalComputation.Approx.Summary' fixes the exact semiring a family
-- summarises ('Math.LocalComputation.Approx.Sem'), but that semiring's own
-- 'Approximation' is not this family's — delegating to it is exactly the
-- mistake this class exists to avoid.  'Spyderisk.Likelihood.Impl.Carrier.Beta.Beta'
-- summarises @'Math.LocalComputation.Approx.Sem' = P@, which is 'FullFrame',
-- while 'Spyderisk.Likelihood.Impl.Carrier.Beta.Beta' itself is
-- @'Retracts' ('Just' 'Spyderisk.Likelihood.Impl.Carrier.Beta.betaEps')@.
class Summary r => SummaryApprox r where
  -- | Ambiguous in @r@, so it is called by type application:
  -- @summaryApproximates \@Beta@ for
  -- 'Spyderisk.Likelihood.Impl.Carrier.Beta.Beta'.
  summaryApproximates :: Approximation

-- | __The model boundary, and the interface the calculator is written
-- against.__  Where a causal model becomes factors, and where an answer comes
-- back out.
--
-- Every entry point of "Spyderisk.Infer.Solver.Solve" carries this constraint
-- and no other except 'Math.Lattice.Lattice', which the three @kleene@ routes
-- add.
--
-- == @v@ as an answer
--
-- Read @v@ as __the object that carries every answer to every query about the
-- variables in its domain__, its domain being a set of classes ('ClassId').
-- @'Val' v@ is the answer to every query about a /single/ variable — what @v@
-- reduces to once every other class has been asked about and set aside.
--
-- Under that reading, the three operations this class inherits from
-- 'ValuationAlgebra' are:
--
-- [vDomain]      Which classes @v@ currently holds answers for.
-- [combine]      Pool two answer-carrying objects into one that answers
--                everything either side could, over their combined domain —
--                combining evidence, not values.
-- [marginalise]  Narrow @v@ to a subset of classes: the answers it still
--                gives once every class outside that subset is set aside,
--                consistent with the wider @v@ it came from.
--
-- 'priorOf' and 'gateFactor' are the two ways to build a @v@ from the model;
-- 'readAt' is the one way to read a single class's answer back out of it.
--
-- Separate from 'ValuationAlgebra', which mentions no value type at all.  A
-- representation with its own joint structure — correlated marginals, a
-- copula, a moment summary — implements this class directly; see
-- 'Spyderisk.Likelihood.API.Tabular.TabularModel' for one way to construct an
-- instance instead.
--
-- __Laws.__
--
-- [gate domain]  @vDomain (gateFactor ps a g) = domain (ps ++ [a])@, whenever
--                @ps@ has the gate's own arity — see 'gateFactor'.
-- [prior domain] @vDomain (priorOf a v) = [a]@
-- [readout]      @readAt@ is defined for every class in the domain, and
--                @readAt (priorOf a p) a == p@ for every carrier that can
--                represent a prior exactly (all of them: a prior is a factor
--                on one class).
class ValuationAlgebra v => LikelihoodCalculationModelSemantics v where
  -- | The answer to every query about one variable.
  type Val v

  -- | The population a class carries.
  type Pop v

  -- | An exogenous class's prior, as a @v@ on @[a]@ that already holds that
  -- class's answer.  Takes the population because the prior over a count
  -- frame is a /binomial/, not two numbers.
  priorOf :: ClassId -> Pop v -> Val v -> v

  -- | The model's logic at one node, as a @v@ on @parents ∪ {child}@: what
  -- can be answered jointly about the parents and the child, constrained by
  -- the gate.
  --
  -- A gate is /data/ placed on a domain.  Nothing in the factor's domain says
  -- which of the classes is the child: the arrow survives in the factor's
  -- content alone, so an elimination order may ignore it.
  --
  -- __Populations are the whole content of a row.__  At population 1 a gate is
  -- an indicator, fixed by the combinator and the polarities.  Over counts,
  -- @ManyToOne@ becomes a distribution — \"3 of 5 parents hold; how many of the
  -- 4 children are driven?\" — the parents tiling the children, so which block
  -- each holder lands in matters.  The arity fixes that tiling, so the row is
  -- still exact.  See 'Spyderisk.Likelihood.Impl.Carrier.driven'.
  --
  -- __Requires @length ps == gateArity g@.__  A
  -- 'Spyderisk.Infer.Solver.Network.Network' guarantees this for every gate it
  -- holds — 'Spyderisk.Infer.Solver.Network.mkNetwork' checks every node's
  -- in-degree against its gate's arity once, when the network is built, so no
  -- caller past that point re-checks it.
  gateFactor :: [ClassId] -> ClassId -> Gate (Pop v) -> v

  -- | The answer to one class's query, read out of @v@.  Requires @a@ to be
  -- in the domain.  This is where an instance settles what "the answer for
  -- this class" /means/ when the class is a population — see the instances.
  --
  -- __Takes the population__: the answer it reads is a marginal, not a
  -- model, so recovering what it ranges over needs the population, which the
  -- caller — holding the network — supplies.
  readAt :: v -> ClassId -> Pop v -> Val v

  -- | The answer meaning "does not fire", from 'Math.Semiring.noFire'.
  vNoFire :: Val v

  -- | __How this carrier approximates.__  See 'Approximation'.
  approximates :: Approximation
