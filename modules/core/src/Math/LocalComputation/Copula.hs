{-# LANGUAGE ScopedTypeVariables #-}

-- | __The Gaussian copula completion__: the second of the two sites at which a
-- population summary approximates.
--
-- A summary that keeps one marginal distribution per class, and a correlation
-- between each pair, does not determine a joint. Something has to choose one,
-- and that choice is the __completion__. This module is one completion, stated
-- once and used by any summary that wants it:
--
-- @
--   copulaJoint : (a marginal pmf per class, a correlation per pair)  ↦  Tab P
-- @
--
-- __It knows nothing about what the margins mean.__  They are pmfs over
-- frames, so the same map completes Bernoulli bits, binomial counts, and
-- beta-binomial counts alike, without the margin's source and the completion
-- knowing about each other: /frame compression/ and /completion/ are
-- unrelated decisions.
--
-- == The construction
--
-- The __multivariate-probit__, or latent-threshold, construction. Let
-- \(F_c\) be class \(c\)'s marginal CDF over its frame and let
-- \(Z \sim N(0, R)\). Put
--
-- \[ k_c \;=\; F_c^{-1}(\Phi(Z_c)), \]
--
-- so that \(k_c = j\) exactly when \(Z_c\) lands in
-- \(\big(\Phi^{-1}(F_c(j-1)),\, \Phi^{-1}(F_c(j))\big]\). The joint pmf is
-- then one normal __rectangle probability__ per cell, computed by
-- 'Math.Gaussian.mvnRect'.
--
-- Two properties make it the right default, and both are checked in
-- "Test.Infer.CopulaSpec":
--
-- [margins are preserved exactly] summing the joint over every other class
--     returns \(F_c\), because the rectangles in coordinate \(c\) tile the
--     line. So the completion adds information and never contradicts what it
--     was given.
--
-- [\(R = I\) is the independent product] the rectangle probability factorises,
--     so a summary with no correlations completes to exactly the product of
--     its margins. This is what lets
--     'Spyderisk.Likelihood.Impl.Carrier.Rates.Rates' sit inside a copula carrier as
--     the uncorrelated subfamily.
--
-- == Identifiability
--
-- Sklar's theorem gives a /unique/ copula only for continuous margins, so a
-- copula cannot be __recovered__ from discrete ones, and nothing here recovers
-- one.  Only the forward direction is used: the construction __chooses__ a
-- specific joint, and 'copulaCorrFor' picks which one by inverting a scalar
-- monotone map.
--
-- == Cost
--
-- \(\prod_c |\Omega_c|\) cells, each a rectangle probability at
-- \(O(q^{m-1})\) — exponential in the number of classes twice over. That is
-- expected and is what 'Math.LocalComputation.Approx.Via' is for: this is a
-- __specification__, checked against, not run.
--
-- __Remark.__ 'Spyderisk.Likelihood.Impl.Carrier.Beta' supplies beta-binomial
-- margins and gets its inter-class site from here, without the two knowing
-- about each other — the separation this module's margin-agnostic
-- construction makes possible.
module Math.LocalComputation.Copula
  ( -- * The completion
    copulaJoint
  , copulaBivariate
  , copulaThresholds
    -- * Choosing a correlation
  , copulaMoment
  , copulaCorrFor
  ) where

import Math.Gaussian
import Math.LocalComputation.Carrier.Table
import Math.LocalComputation.Frame
import Math.Semiring.Prob (P(..))
import Math.ValuationAlgebra (VarId)

-- | __The latent thresholds of one margin__: \(\Phi^{-1}(F(j))\) for each
-- state \(j\), where \(F\) is the running sum of the pmf.
--
-- The last entry is \(+\infty\) whenever the pmf sums to one, and an entry is
-- \(-\infty\) wherever the CDF is still zero. Those infinities are the point:
-- a state of probability zero gets an empty interval and a degenerate margin
-- gets one interval covering the line, both without a special case.
--
-- __The running sum is clamped to \([0,1]\)__, because it need not land there:
-- a pmf assembled by summing a table's cells and dividing by their total
-- overshoots one by an ulp or two, and an unclamped 'Math.Gaussian.normQuantile'
-- answers @NaN@ — which then propagates through every cell of the joint.
-- Clamping is exact on any input that was already a pmf.
--
-- \(O(n)\).
copulaThresholds :: [Double] -> [Double]
copulaThresholds = map (normQuantile . min 1 . max 0) . drop 1 . scanl (+) 0

-- | __The completion.__  Margins, one per class over its frame, and a
-- symmetric correlation function; the Gaussian-copula joint over the product
-- frame.
--
-- The correlation function is asked only for pairs @(i, j)@ with @i < j@ in
-- 'Math.ValuationAlgebra.domain' order; @1@ is used on the diagonal and the
-- matrix is symmetrised from what it returns, so a caller cannot produce an
-- asymmetric \(R\) by accident. An \(R\) that is not positive semidefinite is
-- repaired by 'Math.Gaussian.cholesky' rather than rejected — see there.
--
-- Each margin must be a pmf: non-negative, summing to one. Mass belongs to the
-- carrier, not to the completion.
copulaJoint :: [(VarId, [Double])] -> (VarId -> VarId -> Double) -> Tab P
copulaJoint margins corr = mkTab fr cell
  where
    dom = frameVars fr
    fr  = normFrame [ (v, length ps) | (v, ps) <- margins ]

    -- thresholds per class, in frame order
    zs  = [ (v, copulaThresholds ps) | v <- dom, (v', ps) <- margins, v == v' ]

    l   = cholesky [ [ if i == j then 1 else corr i j | j <- dom ] | i <- dom ]

    cell at = P (mvnRect [ lo t (at v) | (v, t) <- zs ]
                         [ hi t (at v) | (v, t) <- zs ]
                         l)
      where
        lo t k = if k == 0 then -1 / 0 else t !! (k - 1)
        hi t k = t !! k

-- | __The completion on exactly two classes__, as a nested list indexed by the
-- two states: @'copulaBivariate' px py r !! i !! j@ is \(P(X = i,\, Y = j)\).
--
-- 'copulaJoint' restricted to a pair, and it is that restriction rather than a
-- second construction: a marginal of a Gaussian copula is the Gaussian copula
-- of the submatrix, so completing two margins under the scalar \(r\) gives the
-- same numbers as completing the whole model and summing away the rest.
--
-- __Why a pair is worth its own entry point.__  A summary that keeps one
-- margin per class and one correlation per pair is determined by the joint's
-- one- and two-class marginals and by nothing else, so a caller re-fitting
-- such a summary never needs the full completion.  This is what lets
-- 'Spyderisk.Likelihood.Impl.Carrier.Beta.betaCombine' cost \(O(m^2 N^2 q)\) where
-- the completion it approximates costs \(\prod_c (N_c + 1)\).
--
-- The list is returned rather than a 'Tab' because the caller multiplies two
-- of them pointwise and then takes moments, and a frame would only have to be
-- taken apart again.
--
-- \(O(N_X N_Y \cdot q)\), one rectangle probability per cell at \(m = 2\).
copulaBivariate :: [Double] -> [Double] -> Double -> [[Double]]
copulaBivariate px py r =
  [ [ mvnRect [lo zx i, lo zy j] [zx !! i, zy !! j] l
    | j <- [0 .. length py - 1] ]
  | i <- [0 .. length px - 1] ]
  where
    zx = copulaThresholds px
    zy = copulaThresholds py
    l  = cholesky [[1, r], [r, 1]]
    lo z k = if k == 0 then -1 / 0 else z !! (k - 1)

-- | \(E[X Y]\) under the bivariate Gaussian copula with the two given margins
-- and correlation @r@.
--
-- Computed from the __survival identity__ for non-negative integer variables,
--
-- \[ E[XY] \;=\; \sum_{a \geq 1} \sum_{b \geq 1} P(X \geq a,\; Y \geq b), \]
--
-- so it needs \(N_X N_Y\) upper-orthant probabilities and never builds the
-- joint table. Each orthant is one 'Math.Gaussian.mvnRect' at \(m = 2\), which
-- is a single dimension of quadrature.
--
-- __Monotone in @r@__, which is what makes 'copulaCorrFor' well posed: the
-- Gaussian copula is increasing in the concordance order in \(r\) (H. Joe,
-- /Multivariate Models and Multivariate Dependence Concepts/, Chapman & Hall
-- 1997, §5.1,
-- <https://www.routledge.com/Multivariate-Models-and-Multivariate-Dependence-Concepts/Joe/p/book/9780412073311>),
-- and \(xy\) is supermodular, so the expectation is non-decreasing. Checked by
-- @copula\/THE-MOMENT-IS-MONOTONE-IN-R@.
--
-- \(O(N_X N_Y \cdot q)\).
copulaMoment :: [Double] -> [Double] -> Double -> Double
copulaMoment px py r = sum
  [ mvnRect [zx !! (a - 1), zy !! (b - 1)] [1 / 0, 1 / 0] l
  | a <- [1 .. length px - 1], b <- [1 .. length py - 1] ]
  where
    zx = copulaThresholds px
    zy = copulaThresholds py
    l  = cholesky [[1, r], [r, 1]]

-- | __The inverse of 'copulaMoment' in @r@__: the correlation whose copula
-- reproduces a target \(E[XY]\).
--
-- Bisection on \([-1, 1]\), which converges because 'copulaMoment' is
-- non-decreasing. A target outside the range attainable at \(r = \pm 1\) — the
-- Fréchet--Hoeffding bounds for these two margins — is not an error and is
-- answered with the endpoint: discrete margins genuinely cannot reach every
-- correlation, and refusing would turn a representable joint into a crash.
--
-- 60 bisection steps, so the answer is exact in @Double@ up to the accuracy of
-- 'copulaMoment' itself; \(O(60 \cdot N_X N_Y \cdot q)\).
copulaCorrFor :: [Double] -> [Double] -> Double -> Double
copulaCorrFor px py target
  | target <= at lo = lo
  | target >= at hi = hi
  | otherwise       = go lo hi (60 :: Int)
  where
    lo = -1
    hi =  1
    at = copulaMoment px py
    go a b 0 = (a + b) / 2
    go a b n
      | at mid < target = go mid b (n - 1)
      | otherwise       = go a mid (n - 1)
      where mid = (a + b) / 2
