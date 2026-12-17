-- | __The normal distribution, to double precision, and rectangle
-- probabilities for the multivariate one.__
--
-- Everything a Gaussian copula needs and nothing else: the scalar CDF and its
-- inverse, a Cholesky factorisation that tolerates a singular or slightly
-- indefinite matrix, Gauss--Legendre nodes, and Genz's transformation of an
-- \(m\)-dimensional normal rectangle probability into a smooth integral over
-- \((0,1)^{m-1}\).
--
-- __Why it is written here rather than depended on.__  The library builds
-- against @base@ and @containers@ alone, so a numerical dependency is not
-- available; each routine below is a published algorithm, cited, and checked
-- against values computed independently in "Test.Infer.GaussianSpec".
--
-- == Accuracy
--
-- @
--   normCdf         ~1e-15 relative        Hart's rational approximation
--   normQuantile    ~1e-15 relative        Acklam, plus one Halley step
--   mvnRect         quadrature-limited     Genz, Gauss--Legendre in m-1 dims
-- @
--
-- 'mvnRect' is the only one whose error is not near machine precision: it is a
-- product-rule quadrature, so its cost is \(q^{m-1}\) and its accuracy is
-- whatever that buys.  'mvnNodes' is the recommended budget as a function of
-- \(m\) and is what the callers here use.
module Math.Gaussian
  ( -- * The scalar normal
    normCdf
  , normQuantile
    -- * Linear algebra
  , cholesky
    -- * Quadrature
  , gaussLegendre
  , mvnNodes
    -- * The multivariate normal
  , mvnRect
  ) where

-- ---------------------------------------------------------------------------
-- The scalar normal

-- | \(\Phi(x)\), the standard normal CDF.
--
-- Hart's rational approximation, in the arrangement of G. West, /Better
-- approximations to cumulative normal functions/, Wilmott Magazine, May 2005,
-- <https://www.wilmott.com/better-approximations-to-cumulative-normal-functions/>.
-- Accurate to about \(10^{-15}\) relative over the whole line, which is as
-- good as a 'Double' represents.
--
-- Total on \(\pm\infty\) and on @NaN@-free input: beyond \(|x| = 37\) the
-- answer is \(0\) or \(1\) exactly, and the copula code below relies on that
-- to represent a degenerate margin's threshold as an infinity.
--
-- \(O(1)\).
normCdf :: Double -> Double
normCdf x
  | isNaN x     = x
  | x >  37     = 1
  | x < -37     = 0
  | x >= 0      = 1 - tail'
  | otherwise   = tail'
  where
    a     = abs x
    e     = exp (-a * a / 2)
    tail'
      | a < 7.07106781186547 = e * poly num / poly den
      | otherwise            = e / (cf * 2.506628274631)
    -- the continued fraction for the far tail
    cf    = foldl (\b k -> a + k / b) (a + 0.65) [4, 3, 2, 1 :: Double]
    poly  = foldl (\acc c -> acc * a + c) 0
    num   = [ 3.52624965998911e-02, 0.700383064443688, 6.37396220353165
            , 33.912866078383, 112.079291497871, 221.213596169931
            , 220.206867912376 ]
    den   = [ 8.83883476483184e-02, 1.75566716318264, 16.064177579207
            , 86.7807322029461, 296.564248779674, 637.333633378831
            , 793.826512519948, 440.413735824752 ]

-- | \(\Phi^{-1}(p)\), the probit.
--
-- P. Acklam's rational approximation (relative error \(< 1.15 \times
-- 10^{-9}\)), refined by one Halley step against 'normCdf', which takes it to
-- machine precision. The refinement is what makes the two mutually inverse to
-- the tolerance @gaussian\/THE-TWO-ARE-INVERSE@ asserts.
--
-- \(\pm\infty\) at \(p = 0, 1\): a degenerate margin has an infinite
-- threshold, and returning it rather than erroring is what lets 'mvnRect'
-- treat that coordinate as unconstrained without a special case at the call
-- site.
--
-- \(O(1)\).
normQuantile :: Double -> Double
normQuantile p
  | isNaN p || p < 0 || p > 1 = 0 / 0
  | p == 0    = -1 / 0
  | p == 1    =  1 / 0
  | otherwise = halley (acklam p)
  where
    halley x
      | isInfinite x || e == 0 = x
      | otherwise              = x - u / (1 + x * u / 2)
      where
        e = normCdf x - p
        u = e * 2.5066282746310002 * exp (x * x / 2)

-- | Acklam's approximation proper, before refinement.
--
-- P. J. Acklam, /An algorithm for computing the inverse normal cumulative
-- distribution function/, 2003,
-- <https://web.archive.org/web/20151110174102/http://home.online.no/~pjacklam/notes/invnorm/>.
acklam :: Double -> Double
acklam p
  | p < pLow  = tailAt (sqrt (-2 * log p))
  | p > pHigh = negate (tailAt (sqrt (-2 * log (1 - p))))
  | otherwise = central
  where
    pLow  = 0.02425
    pHigh = 1 - pLow

    tailAt q = (((((c1 * q + c2) * q + c3) * q + c4) * q + c5) * q + c6)
             / ((((d1 * q + d2) * q + d3) * q + d4) * q + 1)

    central = (((((a1 * r + a2) * r + a3) * r + a4) * r + a5) * r + a6) * q'
            / (((((b1 * r + b2) * r + b3) * r + b4) * r + b5) * r + 1)
      where q' = p - 0.5
            r  = q' * q'

    a1 = -3.969683028665376e+01; a2 =  2.209460984245205e+02
    a3 = -2.759285104469687e+02; a4 =  1.383577518672690e+02
    a5 = -3.066479806614716e+01; a6 =  2.506628277459239e+00
    b1 = -5.447609879822406e+01; b2 =  1.615858368580409e+02
    b3 = -1.556989798598866e+02; b4 =  6.680131188771972e+01
    b5 = -1.328068155288572e+01
    c1 = -7.784894002430293e-03; c2 = -3.223964580411365e-01
    c3 = -2.400758277161838e+00; c4 = -2.549732539343734e+00
    c5 =  4.374664141464968e+00; c6 =  2.938163982698783e+00
    d1 =  7.784695709041462e-03; d2 =  3.224671290700398e-01
    d3 =  2.445134137142996e+00; d4 =  3.754408661907416e+00

-- ---------------------------------------------------------------------------
-- Linear algebra

-- | The lower-triangular \(L\) with \(L L^{\mathsf T} = R\), for a symmetric
-- \(R\) given as a row-major list of lists.
--
-- __Singular and indefinite input is repaired rather than rejected.__  A pivot
-- that comes out at or below zero is set to zero, which makes that coordinate
-- an exact linear function of the earlier ones — a __deterministic__ component,
-- which is what a zero pivot means and which 'mvnRect' handles exactly.  A
-- correlation matrix assembled pair by pair, as
-- "Math.LocalComputation.Copula" assembles one, need not be positive
-- semidefinite; zeroing the pivot is the projection onto the nearest matrix
-- that is realisable by the construction, and it is the only place this module
-- silently changes its input.
--
-- \(O(m^3)\).
cholesky :: [[Double]] -> [[Double]]
cholesky r = rows
  where
    m    = length r
    rows = [ row i | i <- [0 .. m - 1] ]
    row i = go 0 []
      where
        go j acc
          | j > i     = acc ++ replicate (m - 1 - i) 0
          | j == i    = go (j + 1) (acc ++ [sqrt (max 0 (rij - dot acc acc))])
          | otherwise =
              let ljj = rows !! j !! j
                  v   = if ljj <= 0 then 0
                        else (r !! i !! j - dot acc (rows !! j)) / ljj
              in  go (j + 1) (acc ++ [v])
          where rij = r !! i !! i
        dot xs ys = sum (zipWith (*) xs ys)

-- ---------------------------------------------------------------------------
-- Quadrature

-- | The \(n\)-point Gauss--Legendre rule on \((0,1)\): abscissae and weights,
-- the weights summing to \(1\).
--
-- Nodes are the roots of \(P_n\), found by Newton's method from the standard
-- initial guess \(\cos\!\big(\pi (i - \tfrac14)/(n + \tfrac12)\big)\), with
-- \(P_n\) and \(P_n'\) evaluated by the three-term recurrence.  This is the
-- textbook construction — W. H. Press, S. A. Teukolsky, W. T. Vetterling and
-- B. P. Flannery, /Numerical Recipes: The Art of Scientific Computing/, 3rd
-- ed., Cambridge University Press, 2007, §4.6
-- (<https://numerical.recipes/>) — and converges in four or five iterations
-- at every \(n\) used here.
--
-- All nodes are interior, which matters: the integrand 'mvnRect' builds is a
-- step function at a degenerate coordinate, and an open rule never evaluates
-- it on the jump.
--
-- \(O(n^2)\), computed once per call.
gaussLegendre :: Int -> [(Double, Double)]
gaussLegendre n =
  [ let x = newton (cos (pi * (fromIntegral i - 0.25) / (fromIntegral n + 0.5)))
        (_, dp) = legendre n x
        w = 2 / ((1 - x * x) * dp * dp)
    in  ((1 - x) / 2, w / 2)
  | i <- [1 .. n] ]
  where
    newton x
      | abs dx < 1e-15 = x'
      | otherwise      = newton x'
      where
        (p, dp) = legendre n x
        dx      = p / dp
        x'      = x - dx

-- | \((P_n(x), P_n'(x))\) by the three-term recurrence.
legendre :: Int -> Double -> (Double, Double)
legendre n x = (pn, dp)
  where
    (pn, prev) = go 1 1 0
    go k p q
      | k > n     = (p, q)
      | otherwise = go (k + 1)
                       (((2 * fromIntegral k - 1) * x * p
                          - (fromIntegral k - 1) * q) / fromIntegral k)
                       p
    dp = fromIntegral n * (x * pn - prev) / (x * x - 1)

-- | __The quadrature budget 'mvnRect' should be given at dimension \(m\).__
--
-- The rule is a product one, so \(q^{m-1}\) evaluations: a constant \(q\)
-- makes a four-class rectangle cost a million points and a six-class one
-- unrunnable.  The schedule below holds the cost under about \(10^4\) points
-- while keeping the low dimensions — where a summary carrier spends most of
-- its time, and where its own accuracy claims are made — at full precision.
--
-- @
--   m ≤ 2     64      one dimension of quadrature, or none
--   m = 3     32
--   m = 4     16
--   m ≥ 5      8
-- @
--
-- The accuracy this buys is measured per dimension in
-- "Test.Infer.GaussianSpec".  The 'Math.LocalComputation.Copula' tolerance is
-- correspondingly a function of the number of classes.
mvnNodes :: Int -> Int
mvnNodes m
  | m <= 2    = 64
  | m == 3    = 32
  | m == 4    = 16
  | otherwise = 8

-- | \(P(a \leq Z \leq b)\) for \(Z \sim N(0, R)\), given \(a\), \(b\) and the
-- Cholesky factor \(L\) of \(R\).  Infinities are allowed in @a@ and @b@ and
-- are the ordinary way to leave a coordinate unbounded.
--
-- __Genz's transformation.__  A. Genz, /Numerical computation of multivariate
-- normal probabilities/, Journal of Computational and Graphical Statistics
-- 1(2), 1992, 141--149, <https://doi.org/10.1080/10618600.1992.10477010>.
-- Writing
-- \(Z = L Y\) with \(Y\) standard normal and substituting
-- \(y_i = \Phi^{-1}(d_i + w_i (e_i - d_i))\),
--
-- \[
--   P \;=\; \int_{(0,1)^{m-1}} \prod_{i=1}^{m} (e_i - d_i) \, dw,
--   \qquad
--   \begin{aligned}
--     d_i &= \Phi\Big(\big(a_i - \textstyle\sum_{j<i} L_{ij} y_j\big) / L_{ii}\Big) \\
--     e_i &= \Phi\Big(\big(b_i - \textstyle\sum_{j<i} L_{ij} y_j\big) / L_{ii}\Big)
--   \end{aligned}
-- \]
--
-- The integrand is bounded and smooth, which is the whole point of the
-- substitution: the original integrand is an unbounded-domain Gaussian
-- density, and this one is a product of probabilities on a unit cube.  The
-- rule used is 'gaussLegendre' at 'mvnNodes' points per dimension.
--
-- __A zero pivot is exact, not approximate.__  \(L_{ii} = 0\) says coordinate
-- \(i\) is determined by the earlier ones — a perfectly correlated pair is the
-- case that matters here — so its factor is the indicator that the determined
-- value lies in \([a_i, b_i]\), and it consumes no quadrature dimension.  So a
-- deterministic coupling costs /less/ than a generic one and is computed
-- without error, which is why a copy in the model comes out exactly right
-- rather than nearly.
--
-- \(O(q^{m-1} \cdot m^2)\) with \(q\) = @mvnNodes m@, and one dimension less
-- for every zero pivot.
mvnRect :: [Double] -> [Double] -> [[Double]] -> Double
mvnRect as bs l = go 0 []
  where
    m     = length as
    nodes = gaussLegendre (mvnNodes m)

    go i ys
      | i == m    = 1
      | s <= tol  = if a - tol <= mu && mu <= b + tol then go (i + 1) (ys ++ [mu])
                                                      else 0
      | p <= 0    = 0
      | i == m - 1 = p
      | otherwise = p * sum [ w * go (i + 1) (ys ++ [normQuantile (clamp (d + u * p))])
                            | (u, w) <- nodes ]
      where
        a  = as !! i
        b  = bs !! i
        s  = l !! i !! i
        mu = sum (zipWith (*) (l !! i) ys)
        d  = normCdf ((a - mu) / s)
        e  = normCdf ((b - mu) / s)
        p  = e - d

    tol   = 1e-12
    clamp v = max 1e-300 (min (1 - 1e-16) v)
