-- | The normal-distribution numerics, against closed forms.
--
-- "Math.Gaussian" is written rather than depended on, so every routine in it
-- needs an independent statement of what it should return. Each check below
-- uses one that does not go through the code being checked: published values
-- for \(\Phi\), the inverse relation for the quantile, the defining product
-- for the Cholesky factor, exact polynomial integrals for the quadrature, and
-- __Sheppard's and Plackett's closed forms__ for the two- and three-dimensional
-- orthant probabilities.
--
-- == The one measurement here
--
-- @'Math.Gaussian.mvnRect'@ is the only routine whose accuracy is a choice
-- rather than a property, and @gaussian\/THE-RECTANGLE-IS-QUADRATURE-LIMITED@
-- is where the choice is recorded:
--
-- @
--   m = 2, 64 nodes     ~1e-6    worst near r = 0
--   m = 3, 32 nodes     ~1e-5
--   r = ±1 exactly      exact    the pivot is zero and no quadrature runs
--   R = I               exact    the integrand is constant
-- @
--
-- Both exact rows matter more than the inexact ones: they are the two
-- configurations a Spyderisk model actually produces — a deterministic copy
-- and an independent product — and in both the completion costs nothing.
module Test.Infer.GaussianSpec (tests) where

import Math.Gaussian
import Test.Harness

-- | \(P(Z_1 > 0, Z_2 > 0)\) for the equicorrelated bivariate normal.
-- __Sheppard's formula__, 1898: \(\tfrac14 + \tfrac{1}{2\pi}\arcsin r\).
sheppard :: Double -> Double
sheppard r = 0.25 + asin r / (2 * pi)

-- | \(P(Z > 0)\) for the equicorrelated trivariate normal.  __Plackett's
-- formula__: \(\tfrac18 + \tfrac{3}{4\pi}\arcsin r\), the three-variable case
-- of the orthant expansion.
plackett :: Double -> Double
plackett r = 0.125 + 3 * asin r / (4 * pi)

-- | Equicorrelated \(R\) at dimension @m@.
equi :: Int -> Double -> [[Double]]
equi m r = [ [ if i == j then 1 else r | j <- [1 .. m] ] | i <- [1 .. m] ]

-- | The upper orthant, as a rectangle.
orthant :: Int -> Double -> Double
orthant m r = mvnRect (replicate m 0) (replicate m (1 / 0)) (cholesky (equi m r))

-- | "Math.Gaussian", against closed forms throughout.
--
-- Checks: the CDF at published values and at the infinities; that the CDF and
-- the quantile are mutually inverse to machine precision; that the Cholesky
-- factor reproduces its matrix and that a singular one is repaired rather than
-- refused; that the quadrature is exact on polynomials of degree \(2n-1\);
-- that the rectangle probability matches the classical trivariate and
-- reduction formulas (W. F. Sheppard, /On the application of the theory of
-- error to cases of normal distribution and normal correlation/,
-- Philosophical Transactions of the Royal Society A 192, 1899, 101--167,
-- <https://archive.org/details/philtrans00496258>; R. L. Plackett, /A
-- reduction formula for normal multivariate integrals/, Biometrika 41(3-4),
-- 1954, 351--360, <https://doi.org/10.1093/biomet/41.3-4.351>); and that the
-- two degenerate configurations are computed exactly.
tests :: [Test]
tests =
  [ ("gaussian/the-cdf-matches-published-values", do
      -- M. Abramowitz and I. A. Stegun (eds.), /Handbook of Mathematical
      -- Functions/, NBS Applied Mathematics Series 55, 1964, table 26.1, to
      -- the digits it prints
      -- (<https://www.nist.gov/mathematics-statistics/handbook-mathematical-functions-abramowitz-and-stegun>).
      sequence_
        [ assertApproxWith 1e-14 ("Phi " ++ show x) w (normCdf x)
        | (x, w) <- [ (0,    0.5)
                    , (1,    0.8413447460685429)
                    , (-1,   0.15865525393145707)
                    , (1.96, 0.9750021048517795)
                    , (2.5,  0.9937903346742238)
                    , (-6,   9.865876450376946e-10) ] ]
      -- and it is total at the ends, which the copula relies on for a
      -- degenerate margin
      assertEqual "Phi(-inf)" 0 (normCdf (-1 / 0))
      assertEqual "Phi(+inf)" 1 (normCdf (1 / 0)))

  , ("gaussian/THE-TWO-ARE-INVERSE", do
      -- The quantile is a rational approximation good to 1e-9 followed by one
      -- Halley step against the CDF, so this is the check that the refinement
      -- is doing its job: without it the round trip would sit at 1e-9.
      --
      -- The round trip through the CDF is ILL-CONDITIONED in the upper tail
      -- and cannot be exact there: Phi(5) is 1 - 2.9e-7, so the information
      -- distinguishing 5 from 5 + d has been compressed into the last few bits
      -- of a number near one, and no inverse recovers it.  1e-10 is what
      -- survives at |x| = 5; the other direction, below, is exact because p is
      -- the well-conditioned coordinate.
      sequence_
        [ assertApproxWith 1e-10 ("quantile . cdf at " ++ show x) x
                           (normQuantile (normCdf x))
        | x <- [-5, -3, -1, -0.5, 0, 0.5, 1, 3, 5] ]
      sequence_
        [ assertApproxWith 1e-15 ("cdf . quantile at " ++ show p) p
                           (normCdf (normQuantile p))
        | p <- [1e-8, 1e-3, 0.02, 0.1, 0.5, 0.9, 0.99, 1 - 1e-8] ]
      -- the ends are infinities rather than errors
      assertBool "quantile 0 is -inf" (isInfinite (normQuantile 0)
                                        && normQuantile 0 < 0)
      assertBool "quantile 1 is +inf" (isInfinite (normQuantile 1)
                                        && normQuantile 1 > 0))

  , ("gaussian/cholesky-reproduces-its-matrix", do
      -- The defining property, on a matrix with no special structure.
      let r = [ [1, 0.4, -0.2], [0.4, 1, 0.6], [-0.2, 0.6, 1] ]
          l = cholesky r
          prod = [ [ sum (zipWith (*) ri rj) | rj <- l ] | ri <- l ]
      sequence_
        [ assertApproxWith 1e-14 ("L L^T at " ++ show (i, j)) a b
        | (i, ra, rb) <- zip3 [0 :: Int ..] r prod
        , (j, a, b)   <- zip3 [0 :: Int ..] ra rb ]
      -- lower triangular
      assertBool "and it is lower triangular"
                 (and [ l !! i !! j == 0
                      | i <- [0 .. 2], j <- [0 .. 2], j > i ]))

  , ("gaussian/a-singular-matrix-is-repaired-not-refused", do
      -- Two perfectly correlated coordinates: the second pivot is zero, which
      -- is what "the second coordinate equals the first" means.  A carrier
      -- assembling R pair by pair produces exactly this whenever the model has
      -- a copy in it, so refusing would refuse the commonest interesting case.
      let l = cholesky [[1, 1], [1, 1]]
      assertApproxWith 1e-15 "L11" 1 (l !! 0 !! 0)
      assertApproxWith 1e-15 "L21" 1 (l !! 1 !! 0)
      assertApproxWith 1e-15 "L22 is zero" 0 (l !! 1 !! 1)
      -- and an indefinite one is projected rather than producing a NaN
      let bad = cholesky [ [1, 0.9, -0.9], [0.9, 1, 0.9], [-0.9, 0.9, 1] ]
      assertBool "no NaN anywhere" (not (any isNaN (concat bad))))

  , ("gaussian/the-quadrature-is-exact-on-polynomials", do
      -- An n-point Gauss rule integrates degree 2n-1 exactly; that is the
      -- whole reason to compute the nodes rather than use a fixed grid.
      let n  = 8
          gl = gaussLegendre n
          int k = sum [ w * u ^^ k | (u, w) <- gl ]
      assertApproxWith 1e-15 "the weights sum to one" 1 (int (0 :: Int))
      sequence_
        [ assertApproxWith 1e-14 ("x^" ++ show k) (1 / fromIntegral (k + 1))
                           (int k)
        | k <- [1 .. 2 * n - 1] ]
      -- all nodes interior, which is what keeps a step-function integrand off
      -- the jump
      assertBool "every node is interior"
                 (all (\(u, _) -> u > 0 && u < 1) gl))

  , ("gaussian/THE-RECTANGLE-IS-QUADRATURE-LIMITED", do
      -- The measurement.  Recorded as bounds rather than as golden numbers:
      -- what is being pinned is the accuracy the node schedule buys, and a
      -- golden digit would pin the arithmetic of one machine instead.
      let err2 r = abs (orthant 2 r - sheppard r)
          err3 r = abs (orthant 3 r - plackett r)
      sequence_
        [ assertBool ("m=2 at r=" ++ show r ++ ": " ++ show (err2 r))
                     (err2 r < 1e-5)
        | r <- [-0.9, -0.5, -0.2, 0.1, 0.3, 0.5, 0.7, 0.9] ]
      sequence_
        [ assertBool ("m=3 at r=" ++ show r ++ ": " ++ show (err3 r))
                     (err3 r < 1e-4)
        | r <- [-0.4, -0.2, 0.2, 0.5, 0.9] ]
      -- and a bounded rectangle, where there is no infinite limit to integrate
      -- towards, is better than the orthant: P(|Z1|<1, |Z2|<1) at r = 0
      assertApproxWith 1e-12 "an independent bounded box factorises"
                       ((normCdf 1 - normCdf (-1)) ^ (2 :: Int))
                       (mvnRect [-1, -1] [1, 1] (cholesky (equi 2 0))))

  , ("gaussian/THE-DEGENERATE-CASES-ARE-EXACT", do
      -- The two configurations a Spyderisk model actually produces, and the
      -- reason the quadrature error above is not the carrier's error.
      --
      -- R = I: every d and e is independent of the earlier coordinates, so the
      -- integrand is constant and any rule integrates it exactly.
      sequence_
        [ assertApproxWith 1e-15 ("independent orthant at m=" ++ show m)
                           (0.5 ^^ m) (orthant m 0)
        | m <- [2, 3, 4] ]
      -- r = 1: the pivots after the first are zero, no quadrature dimension is
      -- consumed at all, and the answer is the comonotone one.
      sequence_
        [ assertApproxWith 1e-15 ("comonotone orthant at m=" ++ show m)
                           0.5 (orthant m 1)
        | m <- [2, 3, 4] ]
      -- r = -1 at m = 2 is the countermonotone pair: the two events are
      -- complementary, so their intersection is empty
      assertApproxWith 1e-15 "countermonotone" 0 (orthant 2 (-1)))
  ]
