{-# LANGUAGE TypeApplications #-}

-- | __S14: mean and concentration.__  The middle of the three ordinal
-- population carriers, and the one that shows where the design's line
-- actually falls.
--
-- @
--   Multiset        C(N+4,4) states   EXACT,       satisfies V1–V5
--   Conc            25 states         approximate, satisfies V1–V5
--   a retracting carrier              approximate, does NOT
-- @
--
-- The middle row is the interesting one: an approximation can be perfectly
-- lawful, provided it is a __coarser frame__ rather than a retraction applied
-- inside the operations.  That is the whole argument for moving approximation
-- out of the carrier, and this carrier is the worked example of the good case.
--
-- __And why a Beta cannot do the same.__  @(L̄, K)@ is finite — 25 states — so
-- it is an ordinary frame.  @(α, β)@ is not, so it has no states to enumerate.
-- Finiteness, not ordinal-versus-probabilistic, is the line.
module Test.Infer.ConcSpec (tests) where

import Spyderisk.Likelihood.API.Tabular (TabularModel(..), states)
import Spyderisk.Likelihood.Impl.Value.Conc
import Spyderisk.Likelihood.Impl.Value.Multiset (Ms, allAt, bagMin, bagMax, bagOf)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..))
import Test.Harness

allL :: [Olik]
allL = [minBound .. maxBound]

-- | The mean-and-concentration frame, between the exact frame and the level
-- frame.
--
-- Checks: the frame is 25 states whatever the population; indexing agrees;
-- full concentration is a point and no concentration spans the scale; that it
-- is a coarsening of the multiset frame; and that it is much smaller than the
-- exact frame at any interesting population.
tests :: [Test]
tests =
  [ ("conc/the-frame-is-twenty-five-whatever-the-population", do
      -- The frame SUMMARISES a population rather than enumerating one, so it
      -- does not grow, which is the difference from the multiset frame.
      sequence_
        [ assertEqual ("population " ++ show n) 25 (frameSize @Cn n)
        | n <- [1, 4, 16, 64] ])

  , ("conc/state-indexing-agrees", do
      sequence_
        [ assertEqual ("index " ++ show i) (concState i) (stateAt @Cn 4 i)
        | i <- [0 .. 24] ]
      assertEqual "and states enumerates them"
                  (map concState [0 .. 24]) (states @Cn 4))

  , ("conc/full-concentration-is-a-point", do
      -- Every member at the mean: the weakest and strongest coincide with it,
      -- so a fold in either direction returns the mean unchanged.
      sequence_
        [ do let s = Spread' m maxBound
             assertEqual (show m ++ " all") m (concAll s)
             assertEqual (show m ++ " any") m (concAny s)
        | m <- allL ])

  , ("conc/no-concentration-spans-the-scale", do
      -- The other extreme: the population reaches the ends of the scale
      -- whatever its mean, so "all of them" is impossible and "at least one"
      -- is certain.
      sequence_
        [ do let s = Spread' m minBound
             assertEqual (show m ++ " all") LNegligible (concAll s)
             assertEqual (show m ++ " any") LVeryHigh   (concAny s)
        | m <- allL ])

  , ("conc/IT-IS-A-COARSENING-OF-THE-EXACT-FRAME", do
      -- The relationship that makes it an approximation OF something rather
      -- than a separate guess.  A multiset has a weakest and a strongest
      -- member; a concentration state has an interval.  Where the multiset is
      -- uniform, the two agree exactly.
      sequence_
        [ do let bag = allAt 4 m
                 st  = Spread' m maxBound
             assertEqual (show m ++ ": weakest") (bagMin bag) (concAll st)
             assertEqual (show m ++ ": strongest") (bagMax bag) (concAny st)
        | m <- allL ]

      -- And where it is not uniform, several multisets share one state --
      -- which is exactly what "coarsening" means, and where the information
      -- goes.
      let spread = bagOf [LLow, LMedium, LMedium, LHigh]
          other  = bagOf [LLow, LLow, LHigh, LHigh]
      assertEqual "different multisets" False (spread == other)
      assertEqual "same weakest member" (bagMin spread) (bagMin other)
      assertEqual "same strongest"      (bagMax spread) (bagMax other))

  , ("conc/AND-IT-IS-AFFORDABLE-WHERE-THE-EXACT-FRAME-IS-NOT", do
      -- The trade, as numbers.  The multiset frame is exact and unaffordable;
      -- this one is a
      -- coarsening that does not grow.  Both are lawful frames -- the
      -- difference is only how much they keep.
      assertEqual "Conc at N=16"     25   (frameSize @Cn 16)
      assertEqual "Multiset at N=16" 4845 (frameSize @Ms 16)
      assertEqual "Conc at N=64"     25   (frameSize @Cn 64)
      assertBool  "Multiset at N=64 is six figures" (frameSize @Ms 64 > 100000))
  ]
