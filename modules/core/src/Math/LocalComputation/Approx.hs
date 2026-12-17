{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE DefaultSignatures #-}
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE UndecidableInstances #-}

-- | __Approximation by retraction__: the third source of a valuation algebra.
--
-- A semiring gives two canonically — the exact table and the width-bounded
-- product — and nothing in between.  Everything in between (pairwise
-- correlations, moment summaries, copulas, sampled populations) is a family of
-- valuations that is /not closed/ under the operations, and such a family
-- needs exactly one datum beyond the semiring: a map putting a result back
-- into the family after an operation has left it.
--
-- @
--   ι : r → e            the inclusion — what this summary means
--   ρ : e → r            the retraction — how to summarise again
--
--   combine f g   =  ρ (combine (ι f) (ι g))
--   marginalise x =  ρ . marginalise x . ι
-- @
--
-- __The target is a parameter, and so is the family's own dial.__  @e@ is any
-- valuation algebra, not necessarily a dense table.  'retractAt' takes the
-- family's 'Budget', so a family indexed by a runtime datum is an instance
-- like any other; 'Math.LocalComputation.Carrier.Factored.Fac' is one, with
-- its 'Math.LocalComputation.Policy.Width' as the budget.
--
-- An exponential specification says what a fast closed form /computes/, so
-- that the two can be compared on small models operation by operation, with
-- the error localised to the retraction.
--
-- __Use 'Via' one operation at a time.__  It re-includes after every step, and
-- a marginal of a product carries the other classes' totals, so the mass grows
-- multiplicatively across a propagation and will overflow.  'Via' is a
-- reference for /operations/, not a carrier for a whole run.
--
-- __Remark.__ 'Spyderisk.Likelihood.Impl.Carrier.Rates.Rates' is specified this
-- way, against both "Math.LocalComputation.Carrier.Table" — exponential, and
-- the reference — and "Math.LocalComputation.Carrier.Factored" — polynomial,
-- and required to give the same answers.
module Math.LocalComputation.Approx
  ( Summary(..)
  , Approximates(..)
  , retract
  , Via(..)
  ) where

import Math.LocalComputation.Carrier.Table
import Math.ValuationAlgebra
import Math.Semiring (Semiring)

-- | __What a summary family is, before anything it approximates.__  The
-- semiring it summarises, and the parameter it is indexed by.
--
-- Separate from 'Approximates': both are functions of @r@ alone, and one
-- family may be specified against several targets.
--
-- __Laws.__
--
-- [budget associativity] @'Budget' r@\'s '<>' is associative and commutative.
--     'Via' uses it to combine two operands' budgets, so V1 and V2 hold for
--     the derived algebra exactly when this does.  For a
--     'Math.LocalComputation.Policy.Width' it is @max@ — a width is an upper
--     bound that can only rise.
class (Semiring (Sem r), Semigroup (Budget r)) => Summary r where
  -- | The semiring the exact algebra is built over.
  type Sem r

  -- | __The family's own dial__, if it has one.  @()@ for a family with no
  -- parameter, which is the default and covers every summary here but the
  -- width-bounded ones.
  type Budget r
  type Budget r = ()

  -- | The budget this value was built at.
  budgetOf :: r -> Budget r
  default budgetOf :: (Budget r ~ ()) => r -> Budget r
  budgetOf _ = ()

-- | A representation @r@ that approximates the valuation algebra @e@.
--
-- __Laws.__
--
-- [retraction]
--     @'retractAt' b . 'include' = id@ on values already at budget @b@, /up to
--     a scalar the readout normalises away/.  Stated observationally because a
--     summary generally cannot preserve total mass: including a product of
--     marginals and marginalising back multiplies each by the others' totals.
--     What must survive is the answer, so the law is
--     that every one-variable marginal is unchanged:
--     @marginalise [a] (include (retract t)) == marginalise [a] t@ up to that
--     scalar, for every @a@ in the domain.
--
-- [domain]
--     @vDomain (include f) == vDomain f@, and
--     @vDomain (retractAt b t) == vDomain t@.
--
-- [target independence]
--     Two targets specify the /same/ algebra: @'Via'@ built over @e@ and over
--     @e'@ agree operation by operation.  Not a law the class can enforce and
--     the reason two targets are worth having —
--     @approx\/THE-TWO-TARGETS-SPECIFY-THE-SAME-ALGEBRA@ is the check.
--
-- The retraction law is what makes @r@ an approximation of @e@ rather than an
-- unrelated algebra: it says representable objects are fixed points, so error
-- enters only where an operation leaves the family.
class (Summary r, ValuationAlgebra e) => Approximates r e where
  -- | @ι@ — what this summary means, in the target algebra.
  include :: r -> e

  -- | @ρ@ — __the only extra datum an approximate representation needs__, at a
  -- given budget.
  retractAt :: Budget r -> e -> r

-- | @ρ@ for a family with no budget to supply — or whose budget has a default.
--
-- Every summary here but the width-bounded ones has @'Budget' r = ()@, so this
-- is the ordinary way to retract; 'retractAt' is for the families where the
-- answer depends on a dial and the caller must say which.  A family with no
-- 'Monoid' on its budget — 'Math.LocalComputation.Carrier.Factored.Fac', whose
-- width has no identity worth naming — simply has no @retract@, which is the
-- honest position: there is no default width.
retract :: (Approximates r e, Monoid (Budget r)) => e -> r
retract = retractAt mempty

-- | The algebra of @r@, derived through the exact one.  Every operation is
-- include, do it exactly, retract; so each carries at most one application of
-- 'retractAt' and that is the only place error enters.
--
-- The target is @'Tab' ('Sem' r)@ — the canonical one.  A different target is
-- used by comparing the two /per operation/ (that is what 'Approximates' is
-- for) rather than by re-parameterising this, because a summary run through
-- 'Via' is a reference and not a carrier: see the module header.
newtype Via r = Via { unVia :: r }

instance Show r => Show (Via r) where
  show (Via r) = "Via " ++ show r

instance forall r. Approximates r (Tab (Sem r)) => ValuationAlgebra (Via r) where
  vDomain (Via r)         = vDomain (include r :: Tab (Sem r))

  -- The two operands' budgets meet, exactly as they do in a carrier that
  -- carries its own width: `max` there, `<>` here, and the same statement.
  combine (Via a) (Via b) =
    Via (retractAt (budgetOf a <> budgetOf b)
                   (combine (include a) (include b :: Tab (Sem r))))

  marginalise x (Via r)   =
    Via (retractAt (budgetOf r) (marginalise x (include r :: Tab (Sem r))))
