{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE UndecidableInstances #-}

-- | __Exact while narrow, summarised above a width.__  The carrier that makes
-- a summary usable.
--
-- @
--   Φ_x  =  S^(Ω_x)                     while |x| ≤ w
--           ι(ρ(S^(Ω_x)))               above it
-- @
--
-- This exists because of a finding the tests forced twice, from two unrelated
-- directions:
--
-- > __the site of approximation must never be the gate factor.__
--
-- 'Math.LocalComputation.Approx.Via' retracts after /every/ operation, the
-- model-boundary factors included — so a summary carrier used through it never
-- sees a high-order factor at all.  A factor on @{B, C, D}@ is a third-order
-- interaction; a rank-one product ("Math.LocalComputation.Carrier.Factored" at width
-- 1) and a two-moment summary each destroy it.
--
-- This carrier __holds the input factors exactly and summarises only what
-- passes between them__: at @w@ at least the widest input factor every one
-- survives intact, and what gets summarised is the /message/.  Applying a gate
-- to its parents' marginals — what a hand-written propagator does — is this
-- carrier at @w = max in-degree + 1@, stated in the valuation language.
--
-- __The width is the only knob, it interpolates, and it is a field.__  At
-- @w = 1@ this is the summary applied everywhere, which is the degenerate case
-- above.  At @w@ beyond the treewidth nothing is ever retracted and the
-- carrier is exact.  In between, the error is confined to combinations wider
-- than @w@ and each one is a single application of @ρ@, localised to a site
-- you choose.  Every valuation carries its own threshold ('hybWidth', a
-- 'Math.LocalComputation.Policy.Width'), so the site can be chosen at runtime,
-- differ between two regions of one model, and be lowered afterwards
-- ('hybAt') — for the reasons "Math.LocalComputation.Carrier.Factored" gives
-- for the same decision.
--
-- Compare "Math.LocalComputation.Carrier.Factored", which bounds the width of its
-- /parts/ and so never materialises a wide table.  This one materialises and
-- then projects, so it is the slower and more obviously correct of the two:
-- a specification for @Fac@ as much as a carrier in its own right.
module Math.LocalComputation.Carrier.Hybrid
  ( Hyb(..)
  , Width(..)
  , hybAt
  , hybExact
  , trim
  ) where

import Math.LocalComputation.Carrier.Table
import Math.LocalComputation.Approx
import Math.LocalComputation.Policy (Width(..))
import Math.ValuationAlgebra

-- | A table, kept exact while its domain fits in 'hybWidth' and pushed through
-- the summary @r@ whenever it does not.
--
-- __Invariant.__  The table is either narrower than the width or the image of
-- a retraction, @ι(ρ(t))@.  Established by 'trim', which is the only way to
-- build one that can fire, and preserved by every operation.
data Hyb r = Hyb
  { hybWidth :: !Width
    -- ^ The domain size above which this valuation is summarised.  'combine'
    -- and 'marginalise' take no configuration, so the threshold has to travel
    -- with the value; this is where it travels.
  , hybTab   :: Tab (Sem r)
  }

instance Show (Tab (Sem r)) => Show (Hyb r) where
  show (Hyb w t) = "Hyb " ++ show (unWidth w) ++ " " ++ show t

-- | Retract if and only if the domain has outgrown the width.  __The only
-- lossy operation in this module__, and the only place @ρ@ is applied.
--
-- __The summary is retracted at its own default budget__, so the summary's
-- 'Math.LocalComputation.Approx.Budget' must be a 'Monoid' here where it is
-- only a 'Semigroup' in general: this carrier has a threshold of its own and
-- says nothing about a /second/ dial belonging to @r@.  Every summary in the
-- tree has @Budget r = ()@; a family with a real budget —
-- 'Math.LocalComputation.Carrier.Factored.Fac' — does not typecheck here.
trim :: forall r. (Approximates r (Tab (Sem r)), Monoid (Budget r))
     => Width -> Tab (Sem r) -> Hyb r
trim w t
  | length (tabDom t) <= unWidth w = Hyb w t
  | otherwise                      = Hyb w (include (retract t :: r))

-- | __The table itself, exactly__, at a width that cannot fire: its own domain
-- size.
--
-- This is how a model-boundary factor enters the carrier
-- ("Spyderisk.Likelihood.Impl.Carrier.Hybrid"), and it is the rule at the head of this
-- module made structural — a gate is never the site of the approximation,
-- whatever threshold the run is at.
hybExact :: (Approximates r (Tab (Sem r)), Monoid (Budget r))
         => Tab (Sem r) -> Hyb r
hybExact t = Hyb (Width (length (tabDom t))) t

-- | __Re-budget a valuation.__  Lowering the threshold retracts now if the
-- domain already exceeds it; raising it only changes what /later/ operations
-- will do.
--
-- Raising is not undoing: what a retraction has already discarded is gone, and
-- @hybAt@ cannot bring it back.  A width is a bound on future loss, never a
-- claim about the past — which is exactly why 'combine' may take the larger of
-- two widths without lying.  Pinned by
-- @approx\/THE-HYBRID-WIDTH-IS-A-RUNTIME-ARGUMENT@.
hybAt :: (Approximates r (Tab (Sem r)), Monoid (Budget r))
      => Width -> Hyb r -> Hyb r
hybAt w (Hyb _ t) = trim w t

instance (Approximates r (Tab (Sem r)), Monoid (Budget r))
    => ValuationAlgebra (Hyb r) where
  vDomain (Hyb _ t) = vDomain t

  -- The wider operand is already wider than the narrower budget, so the
  -- threshold can only rise; see 'Math.LocalComputation.Carrier.Factored',
  -- where the same argument is made at greater length.
  combine (Hyb wa a) (Hyb wb b) = trim (max wa wb) (combine a b)

  -- Marginalisation shrinks the domain, so it usually lands inside the width
  -- on its own; the trim is here for the case where it does not.
  marginalise x (Hyb w t) = trim w (marginalise x t)
