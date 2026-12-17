{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}

-- | __The ordinal scale in the semiring__: a class is a Boolean event whose
-- /likelihood/ is a level.
--
-- Two consequences, both recorded as pinned defects:
--
--   * its prior @(invert p, p)@ has mass @max(p, invert p)@, which is 'one'
--     only at the two ends of the scale --- so it violates the faithfulness
--     law and an unrelated class __clamps__ the answer.  Two classes with no
--     edge between them at @LHigh@ and @LMedium@ both come back @LMedium@.
--     @faithful\/DEFECT-the-ordinal-prior-has-no-unit-mass@ and
--     @architecture\/DEFECT-the-ordinal-prior-contaminates-the-joint@.
--   * populations do nothing, because @lN@ and @lS@ are shifts and no factor
--     over @(max, min)@ can shift.  @ordinal\/the-solver-ignores-the-population@.
--
-- "Spyderisk.Likelihood.Impl.Value.LevelFrame" carries the scale in the __frame__
-- instead: every factor is an indicator, faithfulness holds by construction,
-- negation is @invert@ on a level, and the population shift is an ordinary
-- gate row.
--
-- This instance is sound in the /belief/ route
-- ('Spyderisk.Infer.Solver.Solve.kleeneCondensed'), which only ever combines a
-- class with its own parents and so never meets the clamp.  'gateGrade', which
-- LevelFrame's gate rows are built from, is defined here.
--
-- == The semiring @(Olik, max, min)@
--
-- @max@ and @min@ on a totally ordered set form a commutative semiring (a
-- distributive lattice): @min@ distributes over @max@, 'LNegligible' is
-- additively neutral and multiplicatively annihilating, 'LVeryHigh' is
-- multiplicatively neutral.  So V5 holds and every solver here is exact for
-- it, by the same theorem as for probability.
--
-- A valuation is then a __possibility distribution__, combination is the @min@
-- t-norm and marginalisation is @sup@: possibilistic network propagation
-- (Dubois \& Prade).  That is the ordinal instance's proper foundation, rather
-- than a discretised probability.
--
-- __Idempotence, and what it buys.__  @max@ and @min@ are both idempotent, so
-- @a '<+>' a = a@ /and/ @a '<.>' a = a@.  The first makes this an
-- 'Idempotent' semiring and so hands
-- "Math.Lattice" — hence cycles — over for free.  The second
-- is why an ordinal instance never over-counts a repeated cause, and equally
-- why it cannot express "twice as likely".
--
-- __Populations do nothing here.__  A class is one Boolean, and 'gateRow' is
-- the crisp indicator — the probability instance's, at a different semiring —
-- so two models differing only in their populations give the same answer.
-- @ordinal\/the-solver-ignores-the-population@ pins that.
--
-- The graded reading lives in 'gateGrade', which takes an edge carrying @k@
-- effective parent instances to @'lN'@ or @'lS'@ of the crisp input at @k@.
-- No solver calls it: it is a function of the parents' /beliefs/, and a
-- valuation algebra has no operation that applies one.  Carrying the
-- population in the __frame__ instead is
-- "Spyderisk.Likelihood.Impl.Value.LevelFrame", where 'gateGrade' becomes an
-- ordinary indicator row.
module Spyderisk.Likelihood.Impl.Value.SemiOrdinal
  ( Poss(..)
  , gateGrade
  , firesL
  ) where

import Spyderisk.Likelihood.API.Gate
import Spyderisk.Vocab.Population (share)
import Math.Semiring
import Spyderisk.Likelihood.Impl.Value.Ordinal
import Spyderisk.Likelihood.Impl.Value.SemiProb (gateOut)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Math.Metric

-- | An ordinal level, read as a degree of possibility.
newtype Poss = Poss { unPoss :: Olik }
  deriving (Eq, Ord, Show)

instance Semiring Poss where
  zero = Poss LNegligible
  one  = Poss LVeryHigh
  Poss a <+> Poss b = Poss (max a b)
  Poss a <.> Poss b = Poss (min a b)

-- | @max@ is idempotent.  This one line is what gives the ordinal instance
-- cycles, order-independence and the diamond; see
-- "Math.Lattice".
instance Idempotent Poss

-- | @min@ is idempotent and absorbs @max@, so @(Olik, max, min)@ is a
-- distributive lattice: the ordinal carrier gets the idempotent architecture
-- ("Math.LocalComputation.Algorithm.Idempotent") in place of the HUGIN one
-- @min@ has no inverse for.
instance Absorptive Poss

-- | Boolean frames, so the wiring never arises: 'gateRow' below reads
-- 'Spyderisk.Likelihood.Impl.Value.SemiProb.gateOut' directly and never calls 'driven'.
--
-- __An error rather than a plausible-looking indicator__, so that it fails
-- loudly if this carrier ever grows count frames.
drivenPoss :: a
drivenPoss = error
    "Spyderisk.Likelihood.Impl.Value.SemiOrdinal: driven is unreachable. This carrier \
    \keeps Boolean frames (frameSize = 2), so no count is ever spread. If you \
    \are seeing this, it has grown count frames and needs a real instance."

instance TabularModel Poss where
  type MVal Poss = Olik
  type MPop Poss = Opop

  -- A bit: this carrier keeps a Boolean summary of a population rather than
  -- its count, which is the approximation the header describes.
  type MState Poss = Bool

  stateAt _ i = i /= 0
  driven _ _ _ _ _ _ = drivenPoss

  noFire = LNegligible

  -- Boolean frames: this carrier keeps a bit per class where the probability
  -- instance keeps a count, and is the approximate route.  See
  -- "Spyderisk.Likelihood.Impl.Carrier.Rates" for what that approximation is worth.
  frameSize _ = 2

  -- Every population is answered as though it were 1: existence only.
  frameApproximates = PopulationBlind

  -- The crisp indicator: a gate permits exactly the rows its logic allows.
  -- Identical to the probability instance, the semiring being factored out;
  -- see the header for why the population is not folded in here.
  gateRow g ks child
    | gateOut g ks == child = one
    | otherwise             = zero

  -- The ordinal analogue of @(p, 1−p)@, via the scale's order-reversing
  -- involution.  Note this is not possibilistic normalisation, which would
  -- require @max(π(T), π(F)) = 1@; it is the convention used throughout
  -- "Spyderisk.Likelihood.Impl.Value.Ordinal", kept for consistency with the model
  -- inputs a Spyderisk user writes.
  priorRow _ p k = Poss (if k then p else invert p)

  readFrame ws = case [ v | (True, Poss v) <- ws ] of
    (v : _) -> v
    []      -> LNegligible

-- | To what degree does the gate say its child is active, given its parents'
-- /likelihoods/?
--
-- __Not used by 'gateRow'__: this is a function of the parents' beliefs, and a
-- valuation algebra has no operation that applies one.  It is the
-- specification a ranking-semiring carrier must reproduce, and at 'PSingleton'
-- with crisp inputs it agrees with
-- 'Spyderisk.Likelihood.Impl.Value.SemiProb.gateOut'.
gateGrade :: (Spread v Opop, Invertible v, Ord v, Bounded v)
          => Gate Opop -> [v] -> v
gateGrade g ps = case gateBody g of
  Combine comb specs ->
    aggregate comb [ contribution s v | (s, v) <- zip specs ps ]
  where
    contribution sp v =
      firesL (share (esMultiplicity sp) (esParentPop sp) (gateNodePop g))
             (esQuantifier sp) (esPolarity sp) v

    aggregate Disjunctive = foldr max minBound
    aggregate Conjunctive = foldr min maxBound

-- | One edge's contribution, at the edge's effective-N.  The only place the
-- population scale does any work.
firesL :: (Spread v Opop, Invertible v)
       => Opop -> Quantifier -> Polarity -> v -> v
firesL k Existential Positive p = anyOf p k
firesL k Existential Negative p = anyOf (invert p) k
firesL k Universal   Positive p = allOf p k
firesL k Universal   Negative p = allOf (invert p) k

-- | The __discrete metric__: the ordinal scale is discrete, so two values are equal or they are not and
-- there is nothing between them.  M1--M3 hold trivially, and a carrier over
-- this semiring is exact at @vEps = 0@.
instance MetricSpace Poss where
  dist a b = if a == b then 0 else 1
