{-# LANGUAGE DataKinds #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | V1--V5, once, against every carrier.
--
-- The laws are written as a single function over an abstract
-- 'ValuationAlgebra' and then applied to each carrier in turn, so a new
-- carrier costs one line here and cannot quietly skip a law.
--
-- __V5 is the one that matters.__  It is the licence to marginalise before
-- combining, and therefore the licence for local computation.  Without it the
-- junction tree's messages are not marginals of the global combination and its
-- correctness theorem says nothing.  So it is checked on domains that actually
-- overlap --- checking it on disjoint domains is vacuous, and that is the
-- mistake worth guarding against.
module Test.Infer.ValuationSpec (tests) where

import Control.Exception (SomeException, evaluate, try)
import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..))

import Spyderisk.Likelihood.Impl.Carrier.Factored (Fac, Width(..), facRetract, facExpand)
import Spyderisk.Likelihood.Impl.Carrier.Hybrid (Hyb, hybTab, trim)
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates)
import Spyderisk.Likelihood.Impl.Carrier.Pairwise (Pair, pairOf)
import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.Impl.Carrier.Approx (Via(..))
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.SemiBool (B(..))
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss(..))
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Test.Harness

x, y, z :: ClassId
[x, y, z] = map NodeId [1, 2, 3]

-- | The laws, as an observational check: two valuations are compared through
-- 'readAt' at every class of their common domain, because a summary carrier
-- need not preserve mass and mass is not part of the answer.
--
-- Takes three sample valuations with deliberately overlapping domains.
valuationLaws :: forall v. (LikelihoodCalculationModelSemantics v, Show (Val v))
              => String -> Pop v -> (Val v -> Val v -> Bool)
              -> v -> v -> v -> IO ()
valuationLaws lbl pop eq f g h = do
  -- V1: labelling
  assertEqual (lbl ++ "/V1") (vDomain f `domUnion` vDomain g)
              (vDomain (combine f g))

  -- V2: commutative semigroup
  same "V2-comm"  (combine f g) (combine g f)
  same "V2-assoc" (combine (combine f g) h) (combine f (combine g h))

  -- V3: projection labelling
  assertEqual (lbl ++ "/V3") (domSingleton x) (vDomain (marginalise (domSingleton x) f))

  -- V4: transitivity of projection.  z subset y subset dom
  let fgh = combine (combine f g) h
      d   = vDomain fgh
  assertBool (lbl ++ "/V4 precondition") (domain [x, y] `domSubset` d)
  same "V4" (marginalise (domSingleton x) (marginalise (domain [x, y]) fgh)) (marginalise (domSingleton x) fgh)

  -- V5: combination--marginalisation, on OVERLAPPING domains
  let dx = vDomain f
      dy = vDomain g
  assertBool (lbl ++ "/V5 precondition: domains overlap")
             (not (null (dx `domMeet` dy)))
  same "V5" (marginalise dx (combine f g))
            (combine f (marginalise (dx `domMeet` dy) g))
  where
    same m a b =
      sequence_ [ assertBool (lbl ++ "/" ++ m ++ " at " ++ show c ++ ": "
                              ++ show (readAt a c pop) ++ " vs "
                              ++ show (readAt b c pop))
                             (eq (readAt a c pop) (readAt b c pop))
                | c <- domElems (vDomain a `domMeet` vDomain b) ]

-- ---------------------------------------------------------------------------
-- Sample valuations, per carrier

tabP1, tabP2, tabP3 :: Tab P
tabP1 = boolTab [x, y] $ \at -> P (if at x == at y then 0.7 else 0.3)
tabP2 = boolTab [y, z] $ \at -> P (if at y && at z then 0.9 else 0.2)
tabP3 = boolTab [x]    $ \at -> P (if at x then 0.4 else 0.6)

tabQ1, tabQ2, tabQ3 :: Tab Poss
tabQ1 = boolTab [x, y] $ \at -> Poss (if at x == at y then LHigh else LLow)
tabQ2 = boolTab [y, z] $ \at -> Poss (if at y && at z then LVeryHigh else LMedium)
tabQ3 = boolTab [x]    $ \at -> Poss (if at x then LMedium else LHigh)

tabB1, tabB2, tabB3 :: Tab B
tabB1 = boolTab [x, y] $ \at -> B (at x == at y)
tabB2 = boolTab [y, z] $ \at -> B (at y || at z)
tabB3 = boolTab [x]    $ \_  -> B True

-- The fixtures span three classes, so a width of 3 is never exceeded and the
-- carrier's operations are exact.  For what happens when it is exceeded, see
-- @approx\/width-1-destroys-a-correlation@ in "Test.Infer.ApproxSpec".
facA, facB, facC :: Fac P
facA = facRetract (Width 3) tabP1
facB = facRetract (Width 3) tabP2
facC = facRetract (Width 3) tabP3

-- The hybrid carrier at a width the fixtures never exceed, so nothing is ever
-- retracted and V1-V5 must hold on the nose.  Below that width V2 is the first
-- to go --- where the retraction lands depends on the bracketing, so
-- combination stops being associative --- and
-- @valuation\/hybrid-stops-being-a-valuation-algebra-once-the-width-binds@
-- says so.
hybA, hybB, hybC :: Hyb Rates
hybA = trim (Width 3) (facExpand facA)
hybB = trim (Width 3) (facExpand facB)
hybC = trim (Width 3) (facExpand facC)

viaA, viaB, viaC :: Via Pair
viaA = Via (pairOf 1 [(x, 0.4), (y, 0.5)] [((x, y), 0.3)])
viaB = Via (pairOf 1 [(y, 0.5), (z, 0.6)] [((y, z), 0.2)])
viaC = Via (pairOf 1 [(x, 0.4)] [])

nearD :: Double -> Double -> Bool
nearD a b = abs (a - b) <= 1e-9

-- | V1--V5 of 'Math.ValuationAlgebra.ValuationAlgebra', once,
-- against every carrier.
--
-- The laws are one function over an abstract algebra, applied to @Tab P@,
-- @Tab Poss@, @Tab B@, @Fac P@ and @Hyb Rates@ at width 3, and @Via Pair@ in turn, so a
-- new carrier costs one line and cannot quietly skip a law.  Also checks that
-- a domain is a set, that 'Math.ValuationAlgebra.marginalise'
-- rejects a non-sub-domain, and what the hybrid carrier loses.
tests :: [Test]
tests =
  [ ("valuation/table-prob-V1-V5",   valuationLaws "Tab P"    1 nearD tabP1 tabP2 tabP3)
  , ("valuation/table-poss-V1-V5",   valuationLaws "Tab Poss" PSingleton (==)  tabQ1 tabQ2 tabQ3)
  , ("valuation/table-bool-V1-V5",   valuationLaws "Tab B"    1 (==)  tabB1 tabB2 tabB3)
  , ("valuation/factored-V1-V5",     valuationLaws "Fac w=3 P" 1 nearD facA  facB  facC)
  , ("valuation/via-pairwise-V1-V5", valuationLaws "Via Pair" 1 nearD viaA  viaB  viaC)
  , ("valuation/hybrid-rates-V1-V5", valuationLaws "Hyb w=3 Rates" 1 nearD hybA hybB hybC)

  , ("valuation/hybrid-stops-being-a-valuation-algebra-once-the-width-binds", do
      -- The precise cost of a width-bounded carrier, and it is sharper than
      -- "the answers are a bit off".
      --
      -- At width 3 nothing is retracted and V1-V5 hold exactly (above).  At
      -- width 2 the three-class combination outgrows the width, and where the
      -- retraction LANDS depends on how the combination is bracketed -- so
      -- ASSOCIATIVITY fails.  V2, the least glamorous axiom, is the first to
      -- go.
      --
      -- That matters more than the size of the discrepancy: V2 is what makes
      -- "combine these factors" a well-defined operation independent of
      -- order, and without it a junction tree's answer depends on the tree it
      -- happened to build.  This is exactly the order-dependence the whole
      -- architecture exists to remove, reappearing the moment the width binds.
      -- Set w to at least the largest bag, or accept that the answer is a
      -- property of the schedule.
      let a  = trim (Width 2) (facExpand facA) :: Hyb Rates
          b  = trim (Width 2) (facExpand facB) :: Hyb Rates
          c  = trim (Width 2) (facExpand facC) :: Hyb Rates
          l  = combine (combine a b) c
          r  = combine a (combine b c)
      assertBool "associativity fails"
                 (or [ not (nearD (readAt l k 1) (readAt r k 1)) | k <- domElems (vDomain l) ])
      -- and by roughly this much, recorded so a change fails rather than passes
      assertApproxWith 1e-6 "left bracketing"  0.7333333333 (readAt l y 1)
      assertApproxWith 1e-6 "right bracketing" 0.7008310249 (readAt r y 1))

  , ("valuation/what-the-hybrid-actually-loses-is-the-joint", do
      -- And what the retraction does when it fires: x and y are correlated in
      -- facA; at width 2 the pair survives, at width 1 it is replaced by the
      -- product.  Checked on the joint, because the marginals survive either
      -- way -- Rates' retraction IS readAt, so no readAt-based assertion can
      -- see this.
      let norm :: Hyb Rates -> Double
          norm h = let t = hybTab h
                   in  unP (tabAt t (\k -> if k == x || k == y then 1 else 0))
                         / sum [ unP v | v <- Map.elems (tabVal t) ]
      assertApproxWith 1e-9 "width 2 keeps the pair"
                       0.35 (norm (trim (Width 2) (facExpand facA) :: Hyb Rates))
      assertBool "width 1 replaces it with the product"
                 (abs (norm (trim (Width 1) (facExpand facA) :: Hyb Rates) - 0.35) > 1e-3))

  , ("valuation/domain-is-a-set", do
      -- The single largest simplification of the rewrite: no duplicates, so
      -- no merge, so no specialness law to fail.
      assertEqual "combine dedups" (domain [x, y, z]) (vDomain (combine tabP1 tabP2))
      assertEqual "self-combine"   (domain [x, y])    (vDomain (combine tabP1 tabP1)))

  , ("valuation/marginalise-rejects-a-non-sub-domain", do
      r <- tryEval (vDomain (marginalise (domSingleton z) tabP1))
      assertBool "should have errored" (either (const True) (const False) r))
  ]

-- | Force a value and report whether it threw.  Used for the two places the
-- interface has a precondition the types cannot carry.
tryEval :: Show a => a -> IO (Either SomeException a)
tryEval a = try (evaluate (length (show a)) >> pure a)

-- | A Boolean-frame table: every class at size 2, and the assignment handed
-- to the caller as a 'Bool'.  Populations live in the frame now
-- ("Spyderisk.Likelihood.Impl.Carrier.Table"), so a fixture that means bits has to say
-- so.
boolTab :: [ClassId] -> ((ClassId -> Bool) -> s) -> Tab s
boolTab cs f = mkTab [ (c, 2) | c <- cs ] (\at -> f ((/= 0) . at))
