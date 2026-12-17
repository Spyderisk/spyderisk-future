-- | The completion, on its own — before any summary uses it.
--
-- "Math.LocalComputation.Copula" is the __inter-class site__ of
-- 'Spyderisk.Likelihood.Impl.Carrier.Beta.Beta', factored out so that it can be
-- stated and checked without mentioning beta-binomials, rates, or Spyderisk.
-- These tests are what makes that factoring a real one: everything below is
-- about margins and
-- correlations in the abstract, and none of it would change if the margins
-- came from somewhere else.
--
-- == What a completion has to be
--
-- @
--   margins preserved     it may add information, never contradict it
--   R = I is the product  the uncorrelated subfamily is the independent one
--   R = 1 is the copy     a deterministic coupling comes out deterministic
--   monotone in r         so a correlation can be CHOSEN by inverting
-- @
--
-- The last is what makes the retraction possible at all: a copula cannot be
-- /recovered/ from discrete margins, but 'Math.LocalComputation.Copula.copulaMoment'
-- is monotone in \(r\), so the \(r\) that reproduces an observed
-- \(E[XY]\) is well defined and 'Math.LocalComputation.Copula.copulaCorrFor'
-- finds it. See the module header for why identifiability is not the objection
-- it looks like.
module Test.Infer.CopulaSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..))
import Math.LocalComputation.Copula
import Math.LocalComputation.Carrier.Table
import Math.LocalComputation.Frame
import Math.Semiring.Prob (P(..))
import Math.ValuationAlgebra
import Test.Harness

x, y :: VarId
x = NodeId 0
y = NodeId 1

-- | The joint's marginal on one class, as a list over that class's frame.
marginOf :: Tab P -> VarId -> [Double]
marginOf t v = [ unP (Map.findWithDefault (P 0) [k] m) | k <- [0 .. n - 1] ]
  where
    m = tabVal (marginalise (domSingleton v) t)
    n = frameSizeOf (tabFrame t) v

-- | Every cell, in frame order.
cellsOf :: Tab P -> [Double]
cellsOf t = [ unP v | v <- Map.elems (tabVal t) ]

-- | "Math.LocalComputation.Copula".
--
-- Checks: that the completion returns the margins it was given; that an
-- identity correlation matrix gives exactly the product and a unit one gives
-- exactly the comonotone coupling; that the pairwise moment is monotone in
-- \(r\) and that 'Math.LocalComputation.Copula.copulaCorrFor' inverts it; and
-- that a target outside the Fréchet bounds is answered with the bound rather
-- than refused.
tests :: [Test]
tests =
  [ ("copula/MARGINS-ARE-PRESERVED", do
      -- The one property that makes a completion a completion.  Checked on
      -- count frames of different sizes and with a correlation in play, since
      -- the rectangles have to tile the line in each coordinate separately.
      let px = [0.2, 0.5, 0.3]
          py = [0.6, 0.4]
          t  = copulaJoint [(x, px), (y, py)] (\_ _ -> 0.6)
      sequence_
        [ assertApproxWith 1e-6 ("margin of x at " ++ show k) a b
        | (k, a, b) <- zip3 [0 :: Int ..] px (marginOf t x) ]
      sequence_
        [ assertApproxWith 1e-6 ("margin of y at " ++ show k) a b
        | (k, a, b) <- zip3 [0 :: Int ..] py (marginOf t y) ]
      assertApproxWith 1e-6 "and the joint is a probability" 1 (sum (cellsOf t)))

  , ("copula/R-IS-THE-IDENTITY-GIVES-THE-PRODUCT", do
      -- Exactly, not nearly: at R = I the Genz integrand is constant, so no
      -- quadrature error can enter.  This is what lets a rate carrier sit
      -- inside a copula carrier as the uncorrelated subfamily rather than
      -- approximately inside it.
      let px = [0.3, 0.7]
          py = [0.6, 0.1, 0.3]
          t  = copulaJoint [(x, px), (y, py)] (\_ _ -> 0)
      sequence_
        [ assertApproxWith 1e-15 ("cell " ++ show (i, j)) (px !! i * py !! j) c
        | ((i, j), c) <- zip [ (i, j) | i <- [0 .. length px - 1]
                                      , j <- [0 .. length py - 1] ]
                             (cellsOf t) ])

  , ("copula/R-IS-ONE-GIVES-THE-COPY", do
      -- The other exact case, and the one a Spyderisk model produces every
      -- time it has a copy in it: at r = 1 the second pivot is zero, the
      -- construction becomes deterministic, and there is no quadrature at all.
      --
      -- Two identical Bernoulli margins at rate p, comonotone: the joint is
      -- (1-p, 0, 0, p).
      let p = 0.3
          t = copulaJoint [(x, [1 - p, p]), (y, [1 - p, p])] (\_ _ -> 1)
      sequence_
        [ assertApproxWith 1e-15 ("cell " ++ show i) a b
        | (i, a, b) <- zip3 [0 :: Int ..] [1 - p, 0, 0, p] (cellsOf t) ])

  , ("copula/THE-MOMENT-IS-MONOTONE-IN-R", do
      -- The precondition of the bisection in 'copulaCorrFor', and a fact
      -- rather than a hope: the Gaussian copula is increasing in concordance
      -- order in r and xy is supermodular (Joe 1997 §5.1).
      let px = [0.2, 0.5, 0.3]
          py = [0.6, 0.4]
          ms = [ copulaMoment px py r | r <- [-1, -0.8 .. 1] ]
      assertBool ("non-decreasing: " ++ show ms)
                 (and (zipWith (\a b -> b >= a - 1e-9) ms (drop 1 ms)))
      -- and at r = 0 it is the product of the means, exactly
      let mx = sum [ fromIntegral k * w | (k, w) <- zip [0 :: Int ..] px ]
          my = sum [ fromIntegral k * w | (k, w) <- zip [0 :: Int ..] py ]
      assertApproxWith 1e-14 "independent moment" (mx * my)
                       (copulaMoment px py 0))

  , ("copula/COPULA-CORR-FOR-INVERTS-THE-MOMENT", do
      -- The forward direction used backwards, which is the whole of the
      -- inter-class retraction.  A copula is not recovered here; a specific
      -- one is chosen, and this says the choice is the one asked for.
      let px = [0.2, 0.5, 0.3]
          py = [0.6, 0.4]
      sequence_
        [ assertApproxWith 1e-5 ("r = " ++ show r) r
                           (copulaCorrFor px py (copulaMoment px py r))
        | r <- [-0.6, -0.2, 0, 0.3, 0.7] ])

  , ("copula/the-frechet-bounds-are-answered-not-refused", do
      -- Discrete margins cannot reach every correlation, so a target outside
      -- the attainable range is an ordinary occurrence rather than a bug --- a
      -- table's empirical moment can land there once the margins have been
      -- fitted.  The bound is returned.
      let px = [0.9, 0.1]
          py = [0.1, 0.9]
      assertEqual "above the upper bound"   1  (copulaCorrFor px py 1)
      assertEqual "below the lower bound" (-1) (copulaCorrFor px py (-1))
      -- and the upper bound really is below 1: P(X=1, Y=1) can be at most 0.1
      assertBool "the comonotone moment is short of one"
                 (copulaMoment px py 1 < 0.11))
  ]
