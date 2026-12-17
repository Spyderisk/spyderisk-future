{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | The ordinal scale __in the frame__, not in the weights.
--
-- == The move
--
-- "Spyderisk.Likelihood.Impl.Value.SemiOrdinal" reads a class as a Boolean event whose
-- /likelihood/ is a level, and puts the level in the semiring:
--
-- @
--   Ω_A = {False, True}          π_A = (invert p, p)      weights in Olik
-- @
--
-- This module reads a class's __state as its level__, and puts the scale in
-- the frame:
--
-- @
--   Ω_A = {LNegligible … LVeryHigh}      π_A = [a = p]     weights Boolean
-- @
--
-- The `max` and `min` move out of the semiring and into the /gates/, where
-- they were always meant to be, and the weights collapse to
-- \"this level is admissible\" — the Boolean semiring.  The ordinal Spyderisk
-- model is a __constraint network over five-valued variables__, not a
-- @(max, min)@-valued network over Boolean ones.
--
-- == What that fixes
--
-- [faithfulness]
--     Every factor is an indicator, so its mass is 'one' by construction and
--     the law in "Math.Semiring" holds automatically.
--     @SemiOrdinal@'s prior has mass @max(p, invert p)@, which is 'one' only at
--     the two ends of the scale, and in @(max, min)@ an unnormalised factor
--     __clamps__ the whole joint — two classes with no edge between them cap
--     each other.  Here that cannot happen.
--
-- [negation]
--     A negative-polarity edge is 'Spyderisk.Likelihood.Impl.Value.Ordinal.invert'
--     applied to a /level/.  Under a normalised possibility reading it would instead be
--     vacuous — @π(¬A) = 1@ whenever @π(A) < 1@ — which is correct possibility
--     theory and useless for a control that blocks a threat.
--
-- [populations]
--     'Spyderisk.Likelihood.Impl.Value.Ordinal.lN' and 'Spyderisk.Likelihood.Impl.Value.Ordinal.lS' are /shifts/
--     on the scale, and no factor over @(max, min)@ can shift (see
--     @SemiOrdinal@'s header for the proof).  As a function on the frame a
--     shift is ordinary: the gate's row is the indicator
--     @[child = gateGrade g parents]@, and 'gateGrade' carries @lN@, @lS@ and
--     @effectiveN@.  So the population semantics holds here with no ranking
--     semiring, the quantity being in the frame instead of the value.
--
-- == The cost, and the honest limit
--
-- Frames of five instead of two: a factor on @k@ classes is @5^k@ rather than
-- @2^k@.  That matters only for the /factor/ route, and the factor route is
-- close to pointless here — every factor is an indicator, so the model is
-- __deterministic__ given its exogenous levels, so there is no uncertainty for
-- a joint to be about — which is also why the threshold decomposition holds.
--
-- __The limit.__  A population enters as a shift on a level, so this carrier
-- can express /how much/ a population changes a likelihood but not /how many/
-- instances hold.  It therefore cannot see the @ManyToOne@ wiring question at
-- all, and 'Spyderisk.Likelihood.Impl.Carrier.driven' is unreachable.  Counts
-- are the exact route ("Spyderisk.Likelihood.Impl.Value.SemiProb" over count frames);
-- this is the ordinal approximation of them.
module Spyderisk.Likelihood.Impl.Value.LevelFrame
  ( Lvl(..)
  , levelOf
  ) where

import Math.Semiring
import Spyderisk.Likelihood.Impl.Value.Ordinal (Opop, Spread(..), Invertible)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (gateGrade)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Math.Metric

-- | Is this level admissible for this class?
--
-- The weight of a level-framed factor.  Note what it is /not/: it is not a
-- likelihood.  The likelihood is the frame index; this says whether the model
-- permits it.
--
-- __The type parameter IS the value type, and it names the population
-- semantics too__: 'Spyderisk.Likelihood.Impl.Value.Ordinal.DeMorganLik' and
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.JavaLik' wrap the same 'Spyderisk.Likelihood.Impl.Value.Ordinal.Olik'
-- and differ on exactly one of the two population functions
-- ('Spyderisk.Likelihood.Impl.Value.Ordinal.Spread'), so
--
-- @
--   Tab (Lvl DeMorganLik)     the scale's own arithmetic, both directions dual
--   Tab (Lvl JavaLik)         the deployed system's lookup tables
-- @
--
-- are the same code with one table swapped, and can be run against each other
-- on the same model.  That is what makes the divergence between them a
-- measurable quantity rather than an argument.
newtype Lvl v = Lvl { unLvl :: Bool }
  deriving (Eq, Show)

instance Semiring (Lvl v) where
  zero = Lvl False
  one  = Lvl True
  Lvl a <+> Lvl b = Lvl (a || b)   -- some assignment admits it
  Lvl a <.> Lvl b = Lvl (a && b)   -- both constraints admit it

instance Idempotent (Lvl v)

-- | And absorptive: @∧@ over @∨@ on the two-element lattice.
instance Absorptive (Lvl v)

-- | Unreachable: a population is a /shift on a level/ here, applied inside
-- 'gateGrade', never a count to be spread over child instances.  Seeing this
-- means the carrier has grown count frames and needs a real instance.
drivenLvl :: a
drivenLvl = error
  "Spyderisk.Likelihood.Impl.Value.LevelFrame: driven is unreachable. Populations \
  \enter as shifts on the scale (lN, lS), not as counts to spread."


-- | A frame index as a level, at whichever spread model @v@ is.
levelOf :: forall v. (Enum v, Bounded v) => Int -> v
levelOf k = toEnum (max 0 (min (fromEnum (maxBound :: v)) k))

instance (Spread v Opop, Invertible v, Ord v, Bounded v, Enum v)
      => TabularModel (Lvl v) where
  type MVal (Lvl v) = v
  type MPop (Lvl v) = Opop

  -- A LEVEL.  This is the carrier the state abstraction was built for: its
  -- frame is the scale, not a count, and saying so in the type is what stops
  -- a level and an index being confused.
  type MState (Lvl v) = v

  -- The frame is the scale, whatever the population: a population shifts a
  -- level, it does not widen the frame.
  frameSize _ = fromEnum (maxBound :: v) + 1

  -- A population shifts a level; it does not widen the frame, so every
  -- population beyond 1 is answered on the same fixed scale.  Not blind: the
  -- shift is 'Spyderisk.Vocab.Population.share' read through 'lN' and 'lS',
  -- so two populations do give two answers.
  frameApproximates = FixedFrame

  stateAt _ = levelOf
  driven _ _ _ _ _ _ = drivenLvl

  noFire = minBound

  -- An exogenous class is AT its prior level.  An indicator, so mass one.
  priorRow _ p k = Lvl (k == p)

  -- The gate, as a deterministic function on levels.  This is the old
  -- applyGate --- combinator, quantifier, polarity and effective-N, all of it
  -- --- promoted from an operation on beliefs to an operation on the frame.
  -- An indicator, so mass one for every parent assignment.
  gateRow g ks child = Lvl (child == gateGrade g ks)

  -- The highest admissible level.  For a determined class exactly one is
  -- admissible and this returns it; where a class is unconstrained every level
  -- is, and reporting the highest is the conservative reading for a risk tool.
  readFrame ws = case [ l | (l, Lvl True) <- ws ] of
    [] -> minBound
    ls -> maximum ls

-- | The __discrete metric__: the semiring is Boolean --- the level is the state, not the weight, so two values are equal or they are not and
-- there is nothing between them.  M1--M3 hold trivially, and a carrier over
-- this semiring is exact at @vEps = 0@.
instance MetricSpace (Lvl v) where
  dist a b = if a == b then 0 else 1
