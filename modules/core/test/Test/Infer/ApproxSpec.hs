{-# LANGUAGE DataKinds #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE TypeFamilies #-}

-- | Where the approximation is, measured per carrier and per site.
--
-- Three things:
--
--   1. the __retraction law__ — @retract . include = id@ observationally, so
--      representable values really are fixed points and error can only enter
--      where an operation leaves the family;
--   2. the __site__ of each carrier's loss, checked one operation at a time
--      rather than assumed from the header comment;
--   3. the __closed form against its specification__ — @Fac@'s hand-written
--      'combine' and 'marginalise' against include-do-it-exactly-retract,
--      which is the whole point of a retraction existing.
--
-- and two things about the class itself:
--
--   4. the __retraction takes a parameter__, so @Fac@ — whose @ρ@ needs a
--      width — is an instance, and
--      'Spyderisk.Likelihood.Impl.Carrier.Factored.facCombineSpec' /
--      'Spyderisk.Likelihood.Impl.Carrier.Factored.facMarginaliseSpec' /are/
--      'Math.LocalComputation.Approx.Via' rather than a copy of it;
--   5. the __target is a parameter__, and two targets specify one algebra:
--      'Spyderisk.Likelihood.Impl.Carrier.Rates.Rates' against the dense table and
--      against the width-1 factored carrier agree operation by operation, and
--      cost \(\prod_c\) against \(\sum_c\).
module Test.Infer.ApproxSpec (tests) where

import Math.Graph (NodeId(..))

import Spyderisk.Likelihood.Impl.Carrier.Factored
import Spyderisk.Likelihood.Impl.Carrier.Hybrid
import Spyderisk.Likelihood.Impl.Carrier.Pairwise
import Spyderisk.Likelihood.Impl.Carrier.Rates
import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.Impl.Carrier.Approx
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Test.Harness

x, y, z :: ClassId
[x, y, z] = map NodeId [1, 2, 3]

-- | A joint on @{x, y}@ with correlation 0.5 between them.
correlated :: Tab P
correlated = boolTab [x, y] $ \at -> P $ case (at x, at y) of
  (True,  True)  -> 0.4
  (False, False) -> 0.4
  _              -> 0.1

-- | A rank-one joint: no correlation at all, so every carrier holds it exactly.
independent :: Tab P
independent = boolTab [x, y] $ \at ->
  P ((if at x then 0.3 else 0.7) * (if at y then 0.6 else 0.4))

third :: Tab P
third = boolTab [y, z] $ \at -> P (if at y == at z then 0.8 else 0.2)

readsOf :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int) => v -> [Double]
readsOf v = [ readAt v c 1 | c <- domElems (vDomain v) ]

near :: [Double] -> [Double] -> Bool
near as bs = length as == length bs && and (zipWith (\a b -> abs (a-b) < 1e-9) as bs)

-- | The retraction law for every approximating carrier, and a measurement of
-- where each one loses information.
--
-- Checks: the retraction law
-- (@'Math.LocalComputation.Approx.retract' . 'Math.LocalComputation.Approx.include' = id@,
-- and @'facRetract' w . 'facExpand'@ for the one family whose retraction takes
-- a width)
-- for 'Spyderisk.Likelihood.Impl.Carrier.Factored.Fac',
-- 'Spyderisk.Likelihood.Impl.Carrier.Pairwise.Pair' and
-- 'Spyderisk.Likelihood.Impl.Carrier.Rates.Rates'; that the lossy site is
-- 'Math.ValuationAlgebra.marginalise' and not
-- 'Math.ValuationAlgebra.combine'; that
-- 'Spyderisk.Likelihood.Impl.Carrier.Hybrid.Hyb' retracts only above its width; and
-- that width orders the carriers by fidelity.
tests :: [Test]
tests =
  [ ("approx/factored-retraction-law", do
      -- facRetract w . facExpand = id on values already at width w.
      let f = facRetract (Width 1) independent
      assertBool "width-1 fixed point"
                 (near (readsOf f) (readsOf (facRetract (Width 1) (facExpand f))))
      let g = facRetract (Width 2) correlated
      assertBool "width-2 holds the pair exactly"
                 (near (readsOf g) (readsOf (facRetract (Width 2) (facExpand g)))))

  , ("approx/two-widths-meet-at-the-wider-one", do
      -- The width is a field, so two regions of one model may be held at
      -- different widths.  Combination cannot narrow -- the wider operand's
      -- parts are already wider than the narrower budget -- so the result
      -- carries the larger, and the coupling the wide side holds survives.
      let narrow = facRetract (Width 1) correlated
          wide   = facRetract (Width 2) correlated
      assertEqual "the wider width wins" (Width 2)
                  (facWidth (combine narrow wide))
      assertEqual "and either way round" (Width 2)
                  (facWidth (combine wide narrow))
      -- refined afterwards, which the type-level width could not express
      assertEqual "and can be narrowed again" (Width 1)
                  (facWidth (facAt (Width 1) (combine narrow wide)))
      assertApproxWith 1e-9 "narrowing to 1 destroys the pair"
                       0.25 (cellAt (facExpand (facAt (Width 1) wide))
                                    [(x, True), (y, True)]))

  , ("approx/pairwise-retraction-law", do
      -- A two-moment summary of a two-variable joint is lossless, so this is
      -- an exact round trip and not merely an observational one.
      let p = retract correlated :: Pair
      assertBool "moments survive"
                 (near (readsOf (Via p))
                       (readsOf (Via (retract (include p :: Tab P) :: Pair)))))

  , ("approx/pairwise-recovers-an-exact-two-variable-joint", do
      -- The Bahadur expansion is exact at second order for two variables, so
      -- the round trip through Pair reproduces the table cell for cell.
      let p = retract correlated :: Pair
          t = include p
      sequence_ [ assertApproxWith 1e-9 ("cell " ++ show i) a b
                | (i, a, b) <- zip3 [0 :: Int ..] (cells correlated) (cells t) ])

  , ("approx/width-1-destroys-a-correlation", do
      -- The site: a rank-one family cannot hold a coupling, so the round trip
      -- loses it.  Measured, not asserted in a comment.
      let f = facRetract (Width 1) correlated
          t = facExpand f
      assertApproxWith 1e-9 "P(x)" 0.5 (readAt t x 1)
      assertApproxWith 1e-9 "P(y)" 0.5 (readAt t y 1)
      -- the joint cell is now the product, 0.25, where the truth was 0.4
      assertApproxWith 1e-9 "joint(T,T) is now the product"
                       0.25 (cellAt t [(x, True), (y, True)]))

  , ("approx/width-2-does-not", do
      let f = facRetract (Width 2) correlated
      assertApproxWith 1e-9 "joint(T,T) survives"
                       0.4 (cellAt (facExpand f) [(x, True), (y, True)]))

  , ("approx/marginalise-is-the-lossy-site-not-combine", do
      -- Combination concatenates parts and so is exact in every width;
      -- marginalisation is where a bucket may exceed the width and be split.
      let a = facRetract (Width 1) independent
          b = facRetract (Width 1) third
          spec   = facCombineSpec a b
          direct = combine a b
      assertBool "combine agrees with its specification"
                 (near (readsOf direct) (readsOf spec)))

  , ("approx/factored-agrees-with-its-specification", do
      -- The closed forms against Via, one operation at a time.  This is what
      -- Approximates exists to make expressible.
      let a = facRetract (Width 2) correlated
          b = facRetract (Width 2) third
          directM = marginalise (domSingleton y) (combine a b)
          specM   = facMarginaliseSpec (domSingleton y) (facCombineSpec a b)
      assertBool "marginalise agrees"
                 (near (readsOf directM) (readsOf specM)))

  , ("approx/rates-retraction-law", do
      -- The third carrier, and the one whose retraction is almost
      -- definitional: retract IS readAt, so the summary keeps exactly what the
      -- model boundary reports and a representable value is a fixed point.
      let r  = retract independent :: Rates
          r' = retract (include r :: Tab P) :: Rates
      sequence_ [ assertApproxWith 1e-9 ("rate at " ++ show c)
                                   (rateAt r c) (rateAt r' c)
                | c <- [x, y] ])

  , ("approx/rates-is-exactly-the-independence-assumption", do
      -- What the carrier means, checked rather than asserted: one rate per
      -- class IS the product of per-class distributions, so a rank-one input
      -- survives the round trip cell for cell and a correlated one does not.
      let keep = include (retract independent :: Rates)
          lose = include (retract correlated  :: Rates)
      sequence_ [ assertApproxWith 1e-9 ("independent cell " ++ show i) a b
                | (i, a, b) <- zip3 [0 :: Int ..] (cells independent) (cells keep) ]
      assertBool "the correlated one does not survive"
                 (or [ abs (a - b) > 1e-6
                     | (a, b) <- zip (cells correlated) (cells lose) ]))

  , ("approx/hybrid-retracts-only-above-its-width", do
      -- The property Hybrid exists for.  A gate-sized factor is untouched at a
      -- width that covers it, so the gate reaches the solver intact; the same
      -- factor at a narrower width is pushed through the summary.
      let wide   = trim (Width 2) correlated :: Hyb Rates
          narrow = trim (Width 1) correlated :: Hyb Rates
          at h   = cellAt (hybTab h) [(x, True), (y, True)]
      assertApproxWith 1e-9 "w = 2 keeps the coupling" 0.4 (at wide)
      assertApproxWith 1e-9 "w = 1 replaces it with the product" 0.25 (at narrow))

  , ("approx/THE-HYBRID-WIDTH-IS-A-RUNTIME-ARGUMENT", do
      -- The same three claims as @approx/two-widths-meet-at-the-wider-one@
      -- makes for the factored carrier, and the third is the one with content
      -- here.  A threshold is a bound on FUTURE loss: raising it cannot bring
      -- back what a retraction has already discarded, and that is precisely
      -- what licenses 'combine' to take the larger of two.
      let t      = trim (Width 2) correlated :: Hyb Rates
          at h   = cellAt (hybTab h) [(x, True), (y, True)]
      assertEqual "the wider width wins" (Width 2)
                  (hybWidth (combine (trim (Width 1) correlated :: Hyb Rates) t))
      assertApproxWith 1e-9 "lowering it retracts now"
                       0.25 (at (hybAt (Width 1) t))
      assertApproxWith 1e-9 "and raising it back does not undo that"
                       0.25 (at (hybAt (Width 2) (hybAt (Width 1) t)))
      assertApproxWith 1e-9 "where the untouched value still has the coupling"
                       0.4 (at t))

  , ("approx/THE-RETRACTION-TAKES-A-PARAMETER", do
      -- 'retractAt' is handed the family's Budget, so a family indexed
      -- by a runtime datum is an instance like any other -- and Fac, which was
      -- struck out as an instance when retract was nullary, is one again.
      --
      -- Two consequences, and they are what the class buys.  The budget's
      -- Semigroup is max, so the derived algebra's rule for two operands IS
      -- the carrier's own rule; and facCombineSpec is now literally Via
      -- applied to this family, so the specification cannot drift from the
      -- thing it specifies.
      let f = retractAt (Width 1) correlated :: Fac P
          g = retractAt (Width 2) correlated :: Fac P
      assertEqual "the budget is the width" (Width 1) (budgetOf f)
      assertEqual "two budgets meet at the larger"
                  (Width 2) (budgetOf f <> budgetOf g)
      assertEqual "which is what combine does" (Width 2) (facWidth (combine f g))
      assertBool "and the closed form agrees with the derived algebra"
                 (near (readsOf (facCombineSpec f g))
                       (readsOf (unVia (combine (Via f) (Via g))))))

  , ("approx/THE-TWO-TARGETS-SPECIFY-THE-SAME-ALGEBRA", do
      -- The other half: the target is a parameter, and Rates is
      -- specified against two of them.  Everything a summary is defined by --
      -- what it means, what it retracts to, and hence every derived operation
      -- -- must be the same whichever target it is read through, or the target
      -- would be part of the definition rather than a way of stating it.
      let r  = ratesOf 1 [(x, 3, 0.3), (y, 3, 0.5), (z, 3, 0.2)]
          tI = include r :: Tab P
          fI = include r :: Fac P
      -- iota agrees: the factored inclusion expands to the dense one
      sequence_ [ assertApproxWith 1e-12 ("cell " ++ show i) a b
                | (i, a, b) <- zip3 [0 :: Int ..] (cells tI) (cells (facExpand fI)) ]
      -- rho agrees, on a table that is NOT in the family
      let viaTab = retractAt () (facExpand (facExact correlated)) :: Rates
          viaFac = retractAt () (facExact correlated)             :: Rates
      sequence_ [ assertApproxWith 1e-12 ("rate at " ++ show c)
                                   (rateAt viaTab c) (rateAt viaFac c)
                | c <- [x, y] ]
      -- and so does every derived operation, which is the statement that
      -- matters: two targets, one algebra
      let combineBy :: ValuationAlgebra v
                    => (Rates -> v) -> (v -> Rates) -> Rates -> Rates -> Rates
          combineBy inc ret a b = ret (combine (inc a) (inc b))
          margBy :: ValuationAlgebra v
                 => (Rates -> v) -> (v -> Rates) -> Domain -> Rates -> Rates
          margBy inc ret d a = ret (marginalise d (inc a))
          byTab = (include :: Rates -> Tab P, retractAt () :: Tab P -> Rates)
          byFac = (include :: Rates -> Fac P, retractAt () :: Fac P -> Rates)
          s = ratesOf 1 [(y, 3, 0.4), (z, 3, 0.6)]
      sequence_
        [ assertApproxWith 1e-12 (what ++ " at " ++ show c) (rateAt a c) (rateAt b c)
        | (what, a, b) <-
            [ ("combine", uncurry combineBy byTab r s, uncurry combineBy byFac r s)
            , ("marginalise", uncurry margBy byTab (domain [x, y]) r
                            , uncurry margBy byFac (domain [x, y]) r) ]
        , c <- [x, y, z] ]
      -- and they cost differently, which is the reason to have the second one:
      -- three classes of population 3 are 4^3 cells dense and 3 x 4 factored
      assertEqual "the dense target is a product" 64 (length (cells tI))
      assertEqual "the factored one is a sum" 12
                  (sum [ length (cells p) | p <- facParts fI ]))

  , ("approx/width-orders-the-carriers", do
      -- Fac 1 <= Fac 2 <= Tab, as families.  Checked on a JOINT cell, not a
      -- marginal: every width reproduces the marginals of the factors it was
      -- built from, so a marginal comparison passes vacuously and would have
      -- said nothing.  What the width buys is the coupling.
      let want = combine correlated third
          w1   = facExpand (facRetract (Width 1) correlated) `combine` third
          w3   = facExpand (facRetract (Width 3) correlated) `combine` third
          at t = cellAt t [(x, True), (y, True), (z, True)]
      assertApproxWith 1e-9 "width 3 is exact" (at want) (at w3)
      assertBool "width 1 is not" (abs (at want - at w1) > 1e-9))
  ]

-- | The table's cells in domain order, for cell-by-cell comparison.
cells :: Tab P -> [Double]
cells t = [ unP (tabAt t (\v -> maybe 0 (c !!) (lookup v ix)))
          | c <- assignments (tabDom t) ]
  where ix = zip (map fst (tabDom t)) [0 :: Int ..]

cellAt :: Tab P -> [(ClassId, Bool)] -> Double
cellAt t bs = unP (tabAt t (\v -> if maybe False id (lookup v bs) then 1 else 0))

-- | A Boolean-frame table: every class at size 2, and the assignment handed
-- to the caller as a 'Bool'.  Populations live in the frame now
-- ("Spyderisk.Likelihood.Impl.Carrier.Table"), so a fixture that means bits has to say
-- so.
boolTab :: [ClassId] -> ((ClassId -> Bool) -> s) -> Tab s
boolTab cs f = mkTab [ (c, 2) | c <- cs ] (\at -> f ((/= 0) . at))
