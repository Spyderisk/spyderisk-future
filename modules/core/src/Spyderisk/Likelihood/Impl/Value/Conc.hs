{-# LANGUAGE TypeFamilies #-}

-- | __Mean and concentration, as a frame.__
--
-- @
--   Ω  =  Olik × Olik  =  (mean level, concentration)        25 states
-- @
--
-- A class's state is __how its population is distributed__, summarised by
-- where it sits and how tightly it clusters there.  Full concentration means
-- every member is at the mean; none means they span the scale.
--
-- == A frame, where a Beta is not
--
-- Both are two-parameter summaries of a population.  @(L̄, K)@ ranges over
-- 5 × 5 = 25 combinations, so it is a finite state space and an ordinary
-- 'Spyderisk.Likelihood.API.Tabular.TabularModel' instance.  A Beta's @(α, β)@ ranges
-- over the reals, has no @states@ to enumerate, and is a hand-written carrier
-- ("Spyderisk.Likelihood.Impl.Carrier.Beta").
--
-- == Where it sits between the other two ordinal carriers
--
-- @
--   Multiset        C(N+4,4) states   the whole multiset          EXACT
--   Conc (here)     25 states         mean and spread             coarser
--   LevelFrame      5 states          a level                     coarsest
-- @
--
-- It is a __coarsening of the multiset frame__: several multisets share a mean
-- and a concentration.  So it approximates, and does so __lawfully__: it is an
-- ordinary frame, so V1–V5 hold on the nose and combination stays associative.
-- A carrier that retracts inside 'Math.ValuationAlgebra.combine' loses V2
-- instead
-- (@valuation\/hybrid-stops-being-a-valuation-algebra-once-the-width-binds@).
--
-- @
--   Multiset             exact                satisfies V1–V5
--   Conc (here)          approximate          satisfies V1–V5
--   a retracting carrier approximate          does NOT
-- @
--
-- == What it gives up
--
-- Sufficiency.  A universal fold needs the population's /minimum/, and
-- @(mean, concentration)@ does not determine it — two populations with the
-- same mean and spread can have different weakest members.  So the fold below
-- reads the spread as an /interval/ around the mean — a modelling rule, not a
-- derivation — and 'Spyderisk.Likelihood.API.Tabular.TabularModel''s sufficiency
-- condition fails here.
--
-- == Reading part of a class
--
-- A gate need not read every instance of its parent: an edge's 'Arity' and
-- the two populations it joins say how many parent instances one child
-- instance sees ('Spyderisk.Vocab.Population.share').  Where that count @k@
-- is short of the parent's own population @n@, the interval above is an
-- overstatement — a subset need not reach the extremes the whole class does —
-- and 'subsetSpread' narrows it, treating the @n@ members as evenly spaced
-- across the observed band and @k@ of them as a uniformly random subset.  For
-- @n@ ranked positions that gives, by the discrete analogue of a uniform
-- order statistic, an expected range of \((k-1)(n+1) / ((k+1)(n-1))\) of the
-- full one — @k = n@ leaves it untouched, @k = 1@ collapses it to the mean.
-- __A second coarsening on top of the first, not a derivation__: nothing in
-- @(mean, concentration)@ records whether the population really is evenly
-- spread, which is the assumption doing the work, in the same spirit as
-- 'Spyderisk.Likelihood.Impl.Carrier.Beta''s beta-binomial choice on the
-- probability side.
module Spyderisk.Likelihood.Impl.Value.Conc
  ( Cn(..)
  , Spread'(..)
  , concState
  , concMean
  , concSpread
  , concAll
  , concAny
  , subsetSpread
  , subsetAll
  , subsetAny
  ) where

import Math.Semiring
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), invert)
import Spyderisk.Vocab.Population (share)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Math.Metric

-- ---------------------------------------------------------------------------
-- The state

-- | A population's mean level and how tightly it clusters there.
--
-- @'Spread'' maxBound@ is full concentration: every member at the mean.
-- @minBound@ is none: the members span the scale.
data Spread' = Spread'
  { sMean :: Olik   -- ^ where the population sits
  , sConc :: Olik   -- ^ how tightly, on the same five-point scale
  }
  deriving (Eq, Ord, Show)

-- | The state at an index, mean varying slowest.
concState :: Int -> Spread'
concState i = Spread' (toEnum (i `div` scale)) (toEnum (i `mod` scale))

concMean :: Spread' -> Olik
concMean = sMean

-- | How many levels either side of the mean the population reaches: none at
-- full concentration, the whole scale at none.
concSpread :: Spread' -> Int
concSpread s = (scale - 1) - fromEnum (sConc s)

-- | The weakest member — what a __universal__ edge reads.
concAll :: Spread' -> Olik
concAll s = clamp (fromEnum (sMean s) - concSpread s)

-- | The strongest member — what an __existential__ edge reads.
concAny :: Spread' -> Olik
concAny s = clamp (fromEnum (sMean s) + concSpread s)

-- | The spread a uniformly random size-@k@ subset of an @n@-member
-- population is expected to show, given the population's own.  See the
-- module header, \"Reading part of a class\".
--
-- @k >= n@ (the whole class, or more) leaves the spread as recorded; @n <= 1@
-- has nothing to narrow.  Otherwise it is 'concSpread' scaled by the expected
-- range of a random @k@-subset of @n@ ranked positions, as a fraction of the
-- full range.
subsetSpread :: Int -> Int -> Spread' -> Int
subsetSpread k n s
  | n <= 1 || k >= n = concSpread s
  | otherwise         = round (fromIntegral (concSpread s) * frac)
  where
    frac = fromIntegral ((k - 1) * (n + 1))
             / fromIntegral ((k + 1) * (n - 1)) :: Double

-- | The weakest member a random size-@k@ subset of an @n@-member population
-- is expected to contain — what a __universal__ edge reads when it sees only
-- part of its parent class.
subsetAll :: Int -> Int -> Spread' -> Olik
subsetAll k n s = clamp (fromEnum (sMean s) - subsetSpread k n s)

-- | The strongest member a random size-@k@ subset of an @n@-member population
-- is expected to contain — what an __existential__ edge reads when it sees
-- only part of its parent class.
subsetAny :: Int -> Int -> Spread' -> Olik
subsetAny k n s = clamp (fromEnum (sMean s) + subsetSpread k n s)

clamp :: Int -> Olik
clamp = toEnum . max 0 . min (scale - 1)

scale :: Int
scale = fromEnum (maxBound :: Olik) + 1

-- ---------------------------------------------------------------------------
-- The semiring

-- | Admissibility, as in "Spyderisk.Likelihood.Impl.Value.LevelFrame" and
-- "Spyderisk.Likelihood.Impl.Value.Multiset": a factor says which
-- mean-and-concentration pairs the model permits.
newtype Cn = Cn { unCn :: Bool }
  deriving (Eq, Show)

instance Semiring Cn where
  zero = Cn False
  one  = Cn True
  Cn a <+> Cn b = Cn (a || b)
  Cn a <.> Cn b = Cn (a && b)

instance Idempotent Cn

-- | And absorptive: @∧@ over @∨@ on the two-element lattice.
instance Absorptive Cn

-- ---------------------------------------------------------------------------
-- The model boundary

instance TabularModel Cn where
  type MVal   Cn = Olik
  type MPop   Cn = Int
  type MState Cn = Spread'

  -- 25 whatever the population: the frame summarises a population, it does not
  -- enumerate one.  That is the whole difference from
  -- "Spyderisk.Likelihood.Impl.Value.Multiset", whose frame is C(N+4,4).
  frameSize _ = scale * scale

  -- 25 whatever the population: the (mean, concentration) summary is fixed
  -- size, so every population beyond 1 is answered on the same frame.  Not
  -- blind: the summary is driven at the edge's effective-N, so two populations
  -- give two answers on that one frame.
  frameApproximates = FixedFrame

  stateAt _   = concState

  noFire = LNegligible

  -- A prior naming a level says every member is AT it: mean p, full
  -- concentration.  A population with genuine spread is expressible here and
  -- in no other ordinal carrier but the multiset frame --- state it by
  -- admitting a lower-concentration state instead.
  priorRow _ p s = Cn (s == Spread' p maxBound)

  -- Each edge reads its parent through the quantifier: universal takes the
  -- weakest member, existential the strongest, both from the interval
  -- 'subsetSpread' derives for however much of the parent class this edge
  -- actually sees ('Spyderisk.Vocab.Population.share').  The combinator folds
  -- across edges.
  --
  -- __The child comes out fully concentrated__, because every child instance
  -- sees the same thing.  So an endogenous class only ever occupies five of
  -- the twenty-five states, and the extra states earn their place on the input
  -- side --- which is exactly where a spread model would otherwise have to be
  -- assumed.
  gateRow g ss child = Cn (child == Spread' lvl maxBound)
    where
      specs = edgeSpecs g
      nC    = max 1 (gatePop g)
      comb  = case gateBody g of Combine c _ -> c

      lvl = case zipWith edgeLevel specs ss of
              [] -> LNegligible
              ls -> foldr1 (case comb of
                              Conjunctive -> min
                              Disjunctive -> max) ls

      edgeLevel sp st = polarise (esPolarity sp) $ case esQuantifier sp of
        Universal   -> subsetAll k n st
        Existential -> subsetAny k n st
        where
          n = esParentPop sp
          k = share (esMultiplicity sp) n nC

      polarise Positive = id
      polarise Negative = invert

  driven _ _ _ _ _ _ = error
    "Spyderisk.Likelihood.Impl.Value.Conc: driven is unreachable. This carrier's \
    \state is a population SUMMARY (mean, concentration), never an individual \
    \instance, so there is no per-instance combination for 'driven' to name; \
    \see \"Spyderisk.Likelihood.Impl.Value.Multiset\" for the carrier that needs it."

  -- The mean of the highest admissible state.
  readFrame ws = case [ s | (s, Cn True) <- ws ] of
    [] -> LNegligible
    ss -> maximum (map concMean ss)

-- | The __discrete metric__: the semiring is Boolean, so two values are equal or they are not and
-- there is nothing between them.  M1--M3 hold trivially, and a carrier over
-- this semiring is exact at @vEps = 0@.
instance MetricSpace Cn where
  dist a b = if a == b then 0 else 1
