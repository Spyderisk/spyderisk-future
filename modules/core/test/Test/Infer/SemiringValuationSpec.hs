{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | __The metric and the full algebra__: M1--M4 and C1--C6, against every
-- carrier that supplies them.
--
-- 'Math.ValuationAlgebra.SemiringValuationAlgebra' is
-- 'Math.ValuationAlgebra.ValuationAlgebra'
-- with the two operations it withholds — the fibrewise sum and the two
-- domain-indexed constants.  These tests are what say the four fit together:
-- that @vOne@ really is 'Math.ValuationAlgebra.combine' 's identity, that
-- @vPlus@ really is what 'Math.ValuationAlgebra.marginalise' folds, and that
-- annihilation lands on the /union/ of the domains rather than staying put —
-- which is the concrete fact that a valuation algebra is a diagram of
-- semirings and not one semiring.
--
-- __C1--C6 are stated as equations__ on the class and checked here up to
-- @'Math.ValuationAlgebra.vEps'@, so the same assertions serve an exact
-- carrier and an approximate one; at @vEps = 0@ under a discrete metric they
-- are equality.  The tolerance is the carrier's, not the algebra's — this
-- module asks for 'Math.ValuationAlgebra.LaxValuationAlgebra' alongside
-- 'Math.ValuationAlgebra.SemiringValuationAlgebra' (see @near@ below, which
-- reads @vEps \@(Tab P)@) precisely because the class does not.
module Test.Infer.SemiringValuationSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..))
import Math.LocalComputation.Carrier.Table
import Math.LocalComputation.Frame (Frame)
import Math.Metric
import Math.Semiring
import Math.ValuationAlgebra
import Spyderisk.Likelihood.API (LikelihoodCalculationModel)
-- The @LikelihoodCalculationModelSemantics (Tab s)@ instance, for 'completeCarrier' below.  Instances
-- only, hence the empty list.
import Spyderisk.Likelihood.Impl.Carrier.Table ()
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Test.Harness

-- | Accepts anything that implements the whole calculator interface, and does
-- nothing with it.  The point is the constraint.
needsTheWholeAPI :: LikelihoodCalculationModel v => v -> ()
needsTheWholeAPI _ = ()

-- | __The reference carrier satisfies the whole interface.__  Discharged by
-- the compiler, not at run time: applying 'needsTheWholeAPI' to a @Tab P@
-- forces GHC to solve all three constraints, so if @Tab P@ ever lost one this
-- module would fail to build.
--
-- It is also the check that the synonym is inhabited at all.  A constraint
-- synonym has no instances to inspect — the only way to know it is satisfiable
-- is to satisfy it.
completeCarrier :: ()
completeCarrier = needsTheWholeAPI (tX 0.5 0.5)

x, y :: VarId
[x, y] = map NodeId [1, 2]

frX, frXY :: Frame
frX  = [(x, 2)]
frXY = [(x, 2), (y, 2)]

-- | The ambient setup: every variable is Boolean.  ONE of these serves every
-- domain, which is the difference between an 'Env' and a per-fibre shape.
env :: VarId -> Int
env _ = 2

dX, dXY :: Domain
dX  = domain [x]
dXY = domain [x, y]

-- | A table over @frX@ with the two given cell values.
tX :: Double -> Double -> Tab P
tX a b = mkTab frX (\at -> P (if at x == 0 then a else b))

-- | A table over @frXY@, cells in @(x,y)@ order.
tXY :: Double -> Double -> Double -> Double -> Tab P
tXY a b c d = mkTab frXY
  (\at -> P (case (at x, at y) of
               (0,0) -> a; (0,1) -> b; (1,0) -> c; _ -> d))

near :: String -> Tab P -> Tab P -> IO ()
near lbl a b = assertBool
  (lbl ++ ": " ++ show a ++ " vs " ++ show b)
  (withinEps (vEps @(Tab P) + 1e-9) a b)

tests :: [Test]
tests =
  [ ---------------------------------------------------------------- the metric
    ("metric/M1-identity-of-indiscernibles", do
      assertEqual "equal tables are at distance 0" 0 (dist (tX 0.3 0.7) (tX 0.3 0.7))
      assertBool  "different tables are not" (dist (tX 0.3 0.7) (tX 0.4 0.6) > 0))

  , ("metric/M2-symmetry", do
      let a = tX 0.3 0.7; b = tX 0.4 0.6
      assertEqual "d a b == d b a" (dist a b) (dist b a))

  , ("metric/M3-triangle", do
      let a = tX 0.1 0.9; b = tX 0.4 0.6; c = tX 0.8 0.2
      assertBool "d a c <= d a b + d b c"
                 (dist a c <= dist a b + dist b c + 1e-12))

  , ("metric/M4-infinity-across-fibres", 
      assertBool "different frames are infinitely far apart"
                 (isInfinite (dist (tX 0.3 0.7) (tXY 1 0 0 0))))

  , ("metric/THE-DISCRETE-METRIC-MAKES-EXACTNESS-A-SPECIAL-CASE", do
      -- Exact wraps any valuation algebra and claims vEps = 0, so
      -- "within eps" is equality and every lax law reads as its strict form.
      let a = Exact (tX 0.3 0.7); b = Exact (tX 0.4 0.6)
      assertEqual "eps is zero"       0 (vEps @(Exact (Tab P)))
      assertEqual "equal -> 0"        0 (dist a a)
      assertEqual "unequal -> 1"      1 (dist a b)
      assertBool  "withinEps 0 is =="   (withinEps (vEps @(Exact (Tab P))) a a)
      assertBool  "and separates"  (not (withinEps (vEps @(Exact (Tab P))) a b)))

  ------------------------------------------------------------------ the algebra
  , ("likelihood/C1-combine-distributes-over-vPlus", do
      let f = tX 0.5 0.5; g = tX 0.2 0.8; h = tX 0.3 0.7
      near "f (g+h) = fg + fh"
           (combine f (vPlus g h))
           (vPlus (combine f g) (combine f h)))

  , ("likelihood/C2-marginalise-is-the-vPlus-fold", do
      -- Summing y out of a 2x2 table is vPlus of its two y-slices.
      let t     = tXY 0.1 0.2 0.3 0.4
          slice k = mkTab frX (\at -> tabAt t (\v -> if v == y then k else at v))
      near "down-x is the fold over y's states"
           (marginalise (domSingleton x) t)
           (vPlus (slice 0) (slice 1)))

  , ("likelihood/C3-vOne-is-the-identity-of-combine", do
      let f = tX 0.3 0.7
      near "f (x) e = f" (combine f (vOne env dX)) f)

  , ("likelihood/C3-vZero-is-the-identity-of-vPlus", do
      let f = tX 0.3 0.7
      near "f + z = f" (vPlus f (vZero env dX)) f)

  , ("likelihood/C3-ANNIHILATION-MOVES-THE-DOMAIN", do
      -- z (x) f is zero ON THE UNION, not on z's own fibre.  This is the fact
      -- that makes `Semiring v` false for the whole space: the annihilator is
      -- per-fibre, so there is no single `zero`.
      let z = vZero env dX :: Tab P
          f = tXY 0.1 0.2 0.3 0.4
      assertEqual "the domain grew" (vDomain (combine z f)) (vDomain f)
      near "and the value is the union's zero" (combine z f) (vZero env dXY))

  , ("likelihood/C6-the-index-is-the-domain", do
      -- The constants land on the domain they were asked for.  That is what
      -- says Domain is the index of the fibration and Env is ambient: ONE env
      -- serves both fibres below.
      assertEqual "vZero lands on d"  dX  (vDomain (vZero env dX  :: Tab P))
      assertEqual "vOne lands on d"   dXY (vDomain (vOne  env dXY :: Tab P))
      assertEqual "zero and one agree"
                  (vDomain (vZero env dX :: Tab P)) (vDomain (vOne env dX :: Tab P)))

  , ("likelihood/vExtend-is-a-semiring-homomorphism", do
      -- The claim that makes the family a FUNCTOR into commutative semirings.
      let f = tX 0.3 0.7; g = tX 0.5 0.5
      near "up (f + g) = up f + up g"
           (vExtend env dXY (vPlus f g))
           (vPlus (vExtend env dXY f) (vExtend env dXY g))
      near "up (f . g) = up f . up g"
           (vExtend env dXY (combine f g))
           (combine (vExtend env dXY f) (vExtend env dXY g))
      near "up preserves e" (vExtend env dXY (vOne env dX)) (vOne env dXY))

  , ("likelihood/V5-IS-FROBENIUS-RECIPROCITY", do
      -- down (f (x) up g) = down f (x) g -- the projection formula, which is
      -- V5 written with vacuous extension made explicit.
      let f = tXY 0.1 0.2 0.3 0.4
          g = tX  0.6 0.4
      near "the projection formula"
           (marginalise (domSingleton x) (combine f (vExtend env dXY g)))
           (combine (marginalise (domSingleton x) f) g))

  , ("likelihood/C5-vJoin-IS-vPlus-EXACTLY-WHEN-IDEMPOTENT", do
      -- P is not idempotent: vPlus is (+), which is not a join.  The predicate
      -- that decides whether a fixpoint solver means anything.
      let f = tX 0.3 0.7
      assertBool "P: a + a /= a, so vPlus is no join"
                 (not (withinEps 1e-9 (vPlus f f) f)))

  , ("likelihood/the-reference-carrier-satisfies-LikelihoodCalculationModel", do
      -- Checked by the compiler; see 'completeCarrier'.  This case exists so
      -- the binding is demanded and the suite names the obligation.
      assertEqual "Tab P implements all three parts" () completeCarrier)
  ]
