{-# LANGUAGE PatternSynonyms #-}

-- | __The population monoid.__
--
-- The claim under test is that the counting scale and the ordinal one are the
-- /same monoid/, the second being the logarithm of the first, and that 'share'
-- is one program over both where there were two copies of @effectiveN@ before.
--
-- The two reference implementations are transcribed here rather than imported,
-- so that a change to either the class or the transcription shows up as a
-- disagreement instead of quietly agreeing with itself.
module Test.Infer.PopClassSpec (tests) where

import Spyderisk.Likelihood.API.Gate
  ( Arity, pattern OneToOne, pattern OneToMany, pattern ManyToOne, pattern AnyAny )
import Spyderisk.Vocab.Population
import Spyderisk.Likelihood.Impl.Value.Ordinal (Opop(..), opopOf)

import Test.Harness

allPops :: [Opop]
allPops = [minBound .. maxBound]

allArities :: [Arity]
allArities = [OneToOne, OneToMany, ManyToOne, AnyAny]

-- | @Ordinal.effectiveN@ as it stood before the class existed.
ordinalEffectiveN :: Arity -> Opop -> Opop -> Opop
ordinalEffectiveN OneToOne  _  _  = PSingleton
ordinalEffectiveN OneToMany _  _  = PSingleton
ordinalEffectiveN AnyAny    np _  = np
ordinalEffectiveN ManyToOne np nc = toEnum (max 0 (fromEnum np - fromEnum nc))

-- | @Beta.effectiveN@ as it stood before the class existed.
realEffectiveN :: Arity -> Double -> Double -> Double
realEffectiveN OneToOne  _  _  = 1
realEffectiveN OneToMany _  _  = 1
realEffectiveN AnyAny    np _  = np
realEffectiveN ManyToOne np nc = np / nc

-- | The ordinal index, so the log-scale claim can be stated arithmetically.
idx :: Opop -> Int
idx = fromEnum

-- | The monoid laws of 'Spyderisk.Vocab.Population.Population', on both
-- the ordinal scale and counts.
--
-- Checks: a unit is a two-sided unit, and the operation is commutative
-- and associative; the ordinal scale is clamped index addition, and its
-- quotient is floored index subtraction inverting it below saturation; the
-- ordinal scale is the logarithm of the counting one, never under-stating and
-- over-stating by at most one level; where saturation makes it inexact; and
-- that 'Spyderisk.Vocab.Population.share' consults the scale only for
-- 'Spyderisk.Vocab.Cardinality.ManyToOne'.
tests :: [Test]
tests =
  [ ( "pop/MONOID-laws-on-the-ordinal-scale"
    , do
        assertBool "unit is a left unit"
          (and [ unit `times` a == a | a <- allPops ])
        assertBool "unit is a right unit"
          (and [ a `times` unit == a | a <- allPops ])
        assertBool "commutative"
          (and [ a `times` b == b `times` a | a <- allPops, b <- allPops ])
        assertBool "associative"
          (and [ (a `times` b) `times` c == a `times` (b `times` c)
               | a <- allPops, b <- allPops, c <- allPops ])
    )

  , ( "pop/MONOID-laws-on-counts"
    , do
        let ns = [1 .. 12] :: [Int]
        assertBool "unit is a unit"
          (and [ unit `times` a == a && a `times` unit == a | a <- ns ])
        assertBool "commutative"
          (and [ a `times` b == b `times` a | a <- ns, b <- ns ])
        assertBool "associative"
          (and [ (a `times` b) `times` c == a `times` (b `times` c)
               | a <- ns, b <- ns, c <- ns ])
    )

  , ( "pop/the-ordinal-scale-is-INDEX-ADDITION"
    , do
        -- Composing populations is adding indices, saturating at the top.
        assertBool "times is index addition, clamped"
          (and [ idx (a `times` b) == min (idx (maxBound :: Opop)) (idx a + idx b)
               | a <- allPops, b <- allPops ])
        assertBool "quotient is index subtraction, floored"
          (and [ idx (quotient a b) == max 0 (idx a - idx b)
               | a <- allPops, b <- allPops ])
    )

  , ( "pop/quotient-INVERTS-times-below-saturation"
    , do
        assertBool "ordinal"
          (and [ quotient (a `times` b) b == a
               | a <- allPops, b <- allPops, not (saturated (a `times` b)) ])
        assertBool "counts"
          (and [ quotient (a `times` b) b == a | a <- [1 .. 12 :: Int], b <- [1 .. 12] ])
    )

  , ( "pop/the-ORDINAL-SCALE-IS-THE-LOGARITHM-of-the-counting-one"
    , do
        -- The real content of the claim: bucketing counts onto the scale and
        -- then composing agrees with composing and then bucketing --- to
        -- within one level, and the ordinal answer is never the lower one.
        let pairs   = [ (m, n) | m <- [1 .. 64 :: Int], n <- [1 .. 64] ]
            ordinal (m, n) = idx (opopOf m `times` opopOf n)
            counted (m, n) = idx (opopOf (m * n))
        assertBool "the ordinal product never under-states"
          (all (\p -> counted p <= ordinal p) pairs)
        assertBool "and over-states by at most one level"
          (all (\p -> ordinal p - counted p <= 1) pairs)
        assertEqual "exact wherever one side is a unit"
          []
          [ (m, n) | (m, n) <- pairs, m == 1 || n == 1
                   , ordinal (m, n) /= counted (m, n) ]
    )

  , ( "pop/SATURATION-is-where-the-scale-stops-being-exact"
    , do
        assertBool "only the top of the ordinal scale is saturated"
          (and [ saturated a == (a == PVeryMany) | a <- allPops ])
        assertBool "counts never saturate"
          (not (any (saturated :: Int -> Bool) [1 .. 1000]))
        -- The consequence the derivation has to guard against: an equality
        -- between saturated quantities is not evidence.
        assertBool "distinct ordinal products collapse once saturated"
          (PMany `times` PMany == PMany `times` PVeryMany)
    )

  , ( "pop/share-REPRODUCES-both-old-effectiveN-implementations"
    , do
        assertEqual "ordinal, all 4 x 5 x 5 cases"
          [ ordinalEffectiveN ar np nc | ar <- allArities, np <- allPops, nc <- allPops ]
          [ share             ar np nc | ar <- allArities, np <- allPops, nc <- allPops ]
        let reals = [1, 2, 4, 8, 20] :: [Double]
        assertEqual "real-valued, all 4 x 5 x 5 cases"
          [ realEffectiveN ar np nc | ar <- allArities, np <- reals, nc <- reals ]
          [ share          ar np nc | ar <- allArities, np <- reals, nc <- reals ]
    )

  , ( "pop/share-consults-the-scale-ONLY-for-ManyToOne"
    , do
        -- Three of the four arities are fixed by the arity alone, which is
        -- what lets the case analysis live in the class.
        assertBool "OneToOne and OneToMany ignore both populations"
          (and [ share ar np nc == (unit :: Opop)
               | ar <- [OneToOne, OneToMany], np <- allPops, nc <- allPops ])
        assertBool "AnyAny ignores the child's"
          (and [ share AnyAny np nc == np | np <- allPops, nc <- allPops ])
        assertBool "ManyToOne does not"
          (share ManyToOne PMany PSingleton /= share ManyToOne PMany PSome)
    )

  , ( "pop/A-SINGLETON-IS-WHAT-THE-SCALE-MUST-DISTINGUISH-AND-ALL-IT-MUST"
    , do
        -- No population type offers a count.  The one question anything
        -- outside the arithmetic asks --- is this class a singleton? --- is
        -- answered by the monoid alone.
        assertEqual "a unit is a singleton on every scale"
          [True, True, True]
          [ (unit :: Int)    == unit
          , (unit :: Double) == unit
          , (unit :: Opop)   == unit ]
        assertBool "and every other level is not"
          (and [ p /= unit | p <- allPops, p /= PSingleton ])
        -- Why no count is offered: the scale saturates, so a level stands for
        -- an open-ended range and any number read off it would be a rank.
        assertEqual "PVeryMany covers 65 upward" PVeryMany (opopOf 1000)
        assertEqual "and does not distinguish that from 65" (opopOf 65) (opopOf 1000)
    )
  ]
