{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | __What a class can be__: 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.TabularModel' 's state
-- abstraction, against every instance.
--
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.MState' is the type a class's state has, and it
-- differs across instances — a count, a level, a bit.  The carrier indexes
-- states by @Int@ because a table must, and
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.stateAt' is the one place the two meet.  These tests
-- check that seam.
--
-- __Why it matters.__  Everything the model boundary computes with —
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.gateRow', 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.priorRow',
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.driven', 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.readFrame' — speaks
-- states.  If indexing and the state space disagree, every one of them reads
-- the wrong row and nothing else in the suite would say so directly.
module Test.Infer.TabularModelSpec (tests) where

import Control.Exception (SomeException, evaluate, try)

import Math.Graph (NodeId(..))

import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..), states)
import Spyderisk.Likelihood.Impl.Value.Conc (Cn)
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl)
import Spyderisk.Likelihood.Impl.Value.Multiset (Ms)
import Spyderisk.Likelihood.Impl.Value.SemiBool (B)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..), DeMorganLik(..))
import Test.Harness

-- | The law, for one instance at one population: the derived enumeration is
-- exactly the indexed one, and it has the length the frame claims.
indexingAgrees :: forall s. (TabularModel s, Eq (MState s), Show (MState s))
               => String -> MPop s -> IO ()
indexingAgrees lbl p = do
  assertEqual (lbl ++ ": states has frameSize many")
              (frameSize @s p) (length (states @s p))
  assertEqual (lbl ++ ": states is stateAt, indexed")
              [ stateAt @s p i | i <- [0 .. frameSize @s p - 1] ]
              (states @s p)

-- | \(\binom{n + a - 1}{a - 1}\): the multisets of size @n@ over an alphabet
-- of @a@ letters --- what the M3 sufficiency test below needs beside
-- 'frameSize'.  Computed over 'Integer' and then narrowed, because the
-- binomial overflows an 'Int' long before the frame it describes could ever
-- be built.
multisets :: Int -> Int -> Int
multisets a n
  | a <= 1 || n <= 0 = 1
  | otherwise        = fromInteger (go 1 1)
  where
    k = toInteger a - 1
    m = toInteger n + k
    -- C(m, k), multiplicatively, exact at every step
    go i acc | i > k     = acc
             | otherwise = go (i + 1) (acc * (m - k + i) `div` i)

-- | The state seam, per instance.
--
-- Checks: that 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.states' agrees with
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.stateAt' and 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.frameSize' for
-- every instance; that the count frame really is the counts, and grows with
-- the population; and that the level frame really is the levels, and does not.
-- | The ordinal population's rank, one-based --- __not__ a count.  The scale
-- says \"many\", not \"twenty\", so nothing outside this module's frame-size
-- arithmetic may use it: a solver computing with it would give an ordinal
-- model count semantics.  Local to this test for that reason.
lrank :: Opop -> Int
lrank = (+ 1) . fromEnum

tests :: [Test]
tests =
  [ ("model/state-indexing-agrees", do
      -- Every instance, at several populations.  P is the interesting one:
      -- its frame grows, so an off-by-one in stateAt would show here first.
      mapM_ (indexingAgrees @P "P") [1, 2, 5, 12]
      mapM_ (indexingAgrees @Poss "Poss") [PSingleton, PMany]
      mapM_ (indexingAgrees @(Lvl DeMorganLik) "Lvl") [PSingleton, PMany]
      mapM_ (indexingAgrees @B "B") [1, 4])

  , ("model/the-count-frame-is-the-counts", do
      -- P's state is how many instances fire, so a class of population N has
      -- N+1 states and they are 0..N.  This is the sufficient statistic that
      -- makes populations exact for probability.
      sequence_
        [ assertEqual ("population " ++ show n) [0 .. n] (states @P n)
        | n <- [1, 2, 5] ])

  , ("model/the-level-frame-is-the-levels-and-does-not-grow", do
      -- Lvl's state is a LEVEL, not a count -- which is why this carrier
      -- cannot represent a population and the multiset frame is still owed.
      let allL = [minBound .. maxBound] :: [Olik]
      sequence_
        [ assertEqual ("population " ++ show p) allL
                      (map unDeMorganLik (states @(Lvl DeMorganLik) p))
        | p <- [PSingleton, PFew, PVeryMany] ])

  , ("model/a-boolean-summary-stays-two-states", do
      -- Poss keeps a bit whatever the model declared, which is the
      -- approximation it reports as 'PopulationBlind'.
      sequence_
        [ assertEqual ("population " ++ show p) [False, True] (states @Poss p)
        | p <- [PSingleton, PMany, PVeryMany] ])

  , ("model/frame-sufficiency", do
      -- M3 (§3.2 of the design record): is a carrier's frame large enough to
      -- be a sufficient statistic for the population it stands for?  N
      -- exchangeable instances over an a-letter alphabet have C(N+a-1, a-1)
      -- configurations up to permutation --- the multisets --- and a frame
      -- smaller than that cannot distinguish two of them.  The alphabet is
      -- the carrier's own frame at a singleton population.
      --
      -- This is a fact about 'frameSize' alone, true or false for every
      -- population a carrier will ever be asked about, independent of any
      -- particular model or network --- which is why it lives here rather
      -- than as a check run against one.  'frameApproximates' answers a
      -- different question about the same carrier, and is what a run reports;
      -- this is about 'frameSize'.
      --
      -- SUFFICIENT at population 3: the count frame, and the multiset frame.
      assertBool "counts" (frameSize @P 3 >= multisets (frameSize @P 1) 3)
      assertBool "multisets" (frameSize @Ms 3 >= multisets (frameSize @Ms 1) 3)
      -- NOT: every carrier that keeps a fixed-size summary of a population
      assertBool "a bit"
        (frameSize @Poss PMany
           < multisets (frameSize @Poss PSingleton) (lrank PMany))
      assertBool "a level"
        (frameSize @(Lvl DeMorganLik) PMany
           < multisets (frameSize @(Lvl DeMorganLik) PSingleton)
                       (lrank PMany))
      assertBool "a (mean, concentration) pair"
        (frameSize @Cn 3 < multisets (frameSize @Cn 1) 3)
      assertBool "reachability"
        (frameSize @B 3 < multisets (frameSize @B 1) 3)
      -- and at population 1 every one of them is sufficient, which is what
      -- makes the column a statement about POPULATIONS and not about carriers
      assertBool "counts at population 1"
        (frameSize @P 1 >= multisets (frameSize @P 1) 1)
      assertBool "multisets at population 1"
        (frameSize @Ms 1 >= multisets (frameSize @Ms 1) 1)
      assertBool "a bit at population 1"
        (frameSize @Poss PSingleton
           >= multisets (frameSize @Poss PSingleton) (lrank PSingleton))
      assertBool "a level at population 1"
        (frameSize @(Lvl DeMorganLik) PSingleton
           >= multisets (frameSize @(Lvl DeMorganLik) PSingleton)
                        (lrank PSingleton))
      assertBool "a pair at population 1"
        (frameSize @Cn 1 >= multisets (frameSize @Cn 1) 1)
      assertBool "reachability at population 1"
        (frameSize @B 1 >= multisets (frameSize @B 1) 1))

  , ("model/reading-at-the-wrong-population-is-refused", do
      -- The guard that taking a population rather than a frame size buys.
      -- A factor carries a frame; the caller carries the model; if the two
      -- disagree the answer would be read off the wrong state space, and
      -- silently -- the list would simply be the wrong length.
      --
      -- Reading at the right population works; at a different one it fails,
      -- rather than reporting a number for a class it has misunderstood.
      let n = 3 :: Int
          f = priorOf c n 0.5 :: Tab P
      assertApproxWith 1e-9 "right population" 0.5 (readAt f c n)
      bad <- try (evaluate (readAt f c (n + 1)))
      case bad :: Either SomeException Double of
        Left  _ -> pure ()
        Right v -> assertBool ("wrong population accepted, gave " ++ show v) False)
  ]

c :: ClassId
c = NodeId 1
