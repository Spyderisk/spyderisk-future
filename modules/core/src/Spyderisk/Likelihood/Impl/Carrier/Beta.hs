{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | __Two reals per class, whatever the population is__: the beta-binomial
-- margin and the Gaussian copula.
--
-- @
--   Φ_x  =  { (mass, (p_c, ρ_c)_{c ∈ x}, (R_cd)_{c < d ∈ x}) }
-- @
--
-- Every other carrier here stores something proportional to the frame. A class
-- of population \(N\) has \(N+1\) states, so
-- "Spyderisk.Likelihood.Impl.Carrier.Table" is \(\prod_c (N_c+1)\) cells and a model
-- with a class of \(10^6\) instances is not representable at all. This carrier
-- stores __two numbers per class and one per pair__ regardless of \(N\), which
-- is the only route on the table that scales in the population.
--
-- == Two sites, built as two things that compose
--
-- @
--   site 1   intra-class   N+1 counts ↦ (p, ρ)    a FRAME choice     'betaMargin'
--   site 2   inter-class   margins    ↦ a joint   a COMPLETION       "Math.LocalComputation.Copula"
-- @
--
-- The two are unrelated decisions and are written as unrelated functions.
-- 'betaMargin' turns a rate and an intra-class correlation into a pmf over
-- counts and knows nothing about other classes;
-- 'Math.LocalComputation.Copula.copulaJoint' turns a pmf per class and a
-- correlation per pair into a joint and knows nothing about where the pmfs
-- came from. 'include' is their composite and contains no arithmetic of its
-- own. Site 1 with site 2 at \(R = I\) and \(ρ = 0\) reproduces
-- 'Spyderisk.Likelihood.Impl.Carrier.Rates.Rates' exactly
-- (@beta\/SITE-1-AT-WIDTH-1-IS-RATES@), which is the test that the split is
-- real.
--
-- == The parametrisation is \((p, ρ)\), and that is a decision
--
-- Four forms store the same two reals — \((α, β)\), \((p, K)\), \((p, ρ)\),
-- and the pair of expected log-likelihoods. \((p, ρ)\) is the only one
-- whose __two exact limits sit at finite parameter values__:
--
-- @
--   ρ = 0    N instances i.i.d. at p       the binomial      EXACT
--   0 < ρ < 1                              beta-binomial     approximate
--   ρ = 1    the class fires all or none   Bernoulli         EXACT
-- @
--
-- so both limits are representable, testable, and reached continuously, and
-- \(ρ\) is a uniform error dial rather than a coordinate that runs off to
-- infinity. The conversion is \(ρ = 1/(α+β+1)\), \(p = α/(α+β)\).
--
-- == What it approximates, and where
--
-- @
--   within a class     the count distribution is forced into a beta-binomial
--   between classes    the joint is forced to be a Gaussian copula
--   the completion     a free choice, and a different one would give different
--                      answers --- exactly as the two completions of
--                      "Spyderisk.Likelihood.Impl.Carrier.Pairwise" do
-- @
--
-- __Correct by construction, and exponential.__  Nothing below computes an
-- operation. 'include' and 'retractAt' say what the summary /means/, and
-- 'Math.LocalComputation.Approx.Via' derives @combine@ and @marginalise@ from
-- them through the exact table. That is deliberately unusable at scale and is
-- the reference against which a fast form is checked. Two fast forms are
-- supplied and each is a theorem: 'betaRestrict' for marginalisation and
-- 'betaProduct' for combination on disjoint domains, both checked against
-- @Via Beta@ operation by operation in "Test.Infer.BetaSpec". Combination on
-- /overlapping/ domains has no closed form here and is left to @Via@.
--
-- == Laws, and the tolerance
--
-- The retraction law holds exactly on representable values: the copula
-- preserves margins, so \(p\) and \(ρ\) come back by moment matching, and
-- \(R\) comes back because 'Math.LocalComputation.Copula.copulaCorrFor'
-- inverts a monotone map. What it does not have is V5: a retraction at every
-- marginalisation makes the answer depend on the schedule, so the carrier
-- claims a tolerance ('vEps') and is measured against it in
-- "Test.Infer.ScheduleSpec". See 'Math.ValuationAlgebra.LaxValuationAlgebra'
-- for why a tolerance is admissible at all and for what it means.
--
-- __The instances for @Via Beta@ are orphans__, for the reason
-- given in "Spyderisk.Likelihood.Impl.Carrier.Table": 'Math.LocalComputation.Approx.Via'
-- is general mathematics and this carrier's tolerance is a fact about this
-- module, so the instance has a home in neither.
module Spyderisk.Likelihood.Impl.Carrier.Beta
  ( Beta(..)
  , betaOf
  , betaRate
  , betaRho
  , betaCorr
    -- * Site 1 — the intra-class frame compression
  , betaMargin
  , betaMoments
    -- * The fast forms, where they are theorems
  , betaRestrict
  , betaProduct
    -- * The fast form that is an approximation rather than a theorem
  , betaCombine
    -- * The tolerance
  , betaEps
  , betaCombineEps
  ) where

import Data.List (sortOn)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.LocalComputation.Copula
import Math.Metric
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Carrier.Approx
import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..), binom, choose)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics

-- | Per class a population, a rate and an intra-class correlation; per pair a
-- copula correlation; and the mass.
--
-- __Invariant.__  @bDom@ is in 'domain' normal form on its keys and pairs each
-- class with its population \(N\) (not its frame size); @bRate@ and @bRho@
-- have an entry for every class in it; @bCorr@ is keyed by ordered pairs
-- @(i, j)@ with @i < j@ and a missing pair means zero. Rates and both kinds of
-- correlation are in \([0,1]\) and \([-1,1]\) respectively.
data Beta = Beta
  { bDom  :: [(ClassId, Int)]              -- ^ class, and its population
  , bMass :: Double
  , bRate :: Map ClassId Double            -- ^ per-instance rate \(p\)
  , bRho  :: Map ClassId Double            -- ^ intra-class correlation \(ρ\)
  , bCorr :: Map (ClassId, ClassId) Double -- ^ inter-class copula \(R\), @i < j@
  } deriving (Eq, Show)

-- | Build from populations, rates, intra-class correlations and inter-class
-- correlations, normalising the domain and the pair keys.
betaOf :: Double -> [(ClassId, Int, Double, Double)]
       -> [((ClassId, ClassId), Double)] -> Beta
betaOf m xs cs = Beta [ (i, n) | (i, n, _, _) <- sorted ] m
                      (Map.fromList [ (i, p) | (i, _, p, _) <- sorted ])
                      (Map.fromList [ (i, r) | (i, _, _, r) <- sorted ])
                      (Map.fromList [ (ord2 k, v) | (k, v) <- cs ])
  where sorted = sortOn (\(i, _, _, _) -> i) xs

-- | The rate held for a class; @0@ outside the domain.  \(O(\log n)\).
betaRate :: Beta -> ClassId -> Double
betaRate b i = Map.findWithDefault 0 i (bRate b)

-- | The intra-class correlation held for a class; @0@ outside the domain.
-- \(O(\log n)\).
betaRho :: Beta -> ClassId -> Double
betaRho b i = Map.findWithDefault 0 i (bRho b)

-- | The copula correlation between two classes, symmetric in its arguments and
-- @1@ on the diagonal; @0@ if the pair carries none.  \(O(\log n)\).
betaCorr :: Beta -> ClassId -> ClassId -> Double
betaCorr b i j
  | i == j    = 1
  | otherwise = Map.findWithDefault 0 (ord2 (i, j)) (bCorr b)

ord2 :: (ClassId, ClassId) -> (ClassId, ClassId)
ord2 (a, b) = if a <= b then (a, b) else (b, a)

-- ---------------------------------------------------------------------------
-- Site 1: the intra-class frame compression

-- | __Site 1.__  The count distribution of \(N\) exchangeable instances with
-- marginal rate \(p\) and pairwise correlation \(ρ\): a list of \(N+1\)
-- probabilities.
--
-- This is the __beta-binomial__ \(\mathrm{BetaBin}(N, α, β)\) with
-- \(α = p(1-ρ)/ρ\) and \(β = (1-p)(1-ρ)/ρ\), written as a finite product so
-- that no gamma function is needed:
--
-- \[
--   P(k) \;=\; \binom{N}{k}
--     \frac{\prod_{i<k} (α + i) \; \prod_{i<N-k} (β + i)}
--          {\prod_{i<N} (α + β + i)}.
-- \]
--
-- __Both endpoints are exact and are computed as themselves__, not as a limit:
-- at \(ρ = 0\) this is the binomial, which is what
-- 'Spyderisk.Likelihood.Impl.Carrier.Rates.Rates' includes to, and at \(ρ = 1\) it
-- is the all-or-nothing pair \((1-p, 0, \ldots, 0, p)\), which is a single
-- Bernoulli scaled up to the class. That is the property that chose this
-- parametrisation.
--
-- Its moments are \(E[k] = Np\) and \(E[k(k-1)] = N(N-1)(p^2 + ρp(1-p))\),
-- which is exactly what 'betaMoments' inverts; the identity
-- \(E[Q^2] = p(α+1)/(α+β+1) = p^2 + ρp(1-p)\) is the computation, and
-- @beta\/THE-TWO-MOMENTS-ROUND-TRIP@ is the check.
--
-- \(O(N)\) per entry, \(O(N^2)\) for the list.
betaMargin :: Int -> Double -> Double -> [Double]
betaMargin n p rho
  | p <= 0    = point 0
  | p >= 1    = point nn
  | rho <= 0  = [ binom nn k p | k <- [0 .. nn] ]
  | rho >= 1  = [ if k == 0 then 1 - p else if k == nn then p else 0
                | k <- [0 .. nn] ]
  | otherwise = [ choose nn k * rise a k * rise b (nn - k) / rise (a + b) nn
                | k <- [0 .. nn] ]
  where
    nn      = max 1 n
    point k = [ if j == k then 1 else 0 | j <- [0 .. nn] ]
    s       = (1 - rho) / rho
    a       = p * s
    b       = (1 - p) * s
    rise x k = product [ x + fromIntegral i | i <- [0 .. k - 1] ]

-- | __Site 1, inverted.__  The \((p, ρ)\) of a count distribution, by matching
-- its first two moments.
--
-- \[
--   p = \frac{E[k]}{N}, \qquad
--   ρ = \frac{E[k(k-1)]/(N(N-1)) - p^2}{p(1-p)}.
-- \]
--
-- Three cases where the formula does not apply, each answered by the
-- parametrisation rather than by a fudge:
--
-- [\(N = 1\)] there is no second moment to match — \(E[k(k-1)] = 0\)
--     identically — so \(ρ\) is unidentifiable. It is reported as \(1\), the
--     exact Bernoulli regime, and nothing observes the difference: at \(N = 1\)
--     every \(ρ\) gives the same margin (@beta\/RHO-IS-FREE-AT-POPULATION-ONE@).
--
-- [\(p \in \{0, 1\}\)] the class is a point mass, its instances have no
--     variance, and \(ρ\) is again unobservable; \(0\) is reported and
--     'betaMargin' returns the point mass for any \(ρ\).
--
-- [\(ρ < 0\)] an under-dispersed count — "exactly one of the \(N\) fires" is
--     one — is a perfectly good exchangeable distribution and is __not__ in
--     the beta-binomial family, which has \(ρ \geq 0\). It is projected to
--     \(ρ = 0\). This is a genuine loss and is one of the two places the
--     carrier's error lives.
--
-- \(O(N)\).
betaMoments :: Int -> [Double] -> (Double, Double)
betaMoments n ws
  | total <= 0 = (0, 0)
  | nn <= 1    = (p, 1)
  | otherwise  = (p, rho)
  where
    nn    = max 1 n
    total = sum ws
    m1    = sum [ fromIntegral k * w | (k, w) <- zip [0 :: Int ..] ws ] / total
    m2    = sum [ fromIntegral (k * (k - 1)) * w
                | (k, w) <- zip [0 :: Int ..] ws ] / total
    p     = min 1 (max 0 (m1 / fromIntegral nn))
    var   = p * (1 - p)
    rho | var <= 0  = 0
        | otherwise = min 1 (max 0 ((m2 / fromIntegral (nn * (nn - 1)) - p * p)
                                      / var))

-- ---------------------------------------------------------------------------
-- The two maps

instance Summary Beta where
  type Sem Beta = P

-- | Not 'Exact', despite summarising a semiring that is: 'Sem' names what
-- 'include' targets, not what this carrier claims about itself.  'Beta'
-- retracts after every operation, and 'betaEps' is the tolerance it measures
-- itself against.
instance SummaryApprox Beta where
  summaryApproximates = Retracts (Just betaEps)

-- | __The summary against the dense table__: the reference, and exponential in
-- the domain twice over — once for the cells and once for the quadrature
-- inside each.
instance Approximates Beta (Tab P) where
  -- Site 1 for each class, site 2 across them, and the mass on the outside.
  -- There is no arithmetic here: the content is entirely in the two maps this
  -- composes.
  include b = scaleBy (bMass b)
                (copulaJoint [ (i, betaMargin n (betaRate b i) (betaRho b i))
                             | (i, n) <- bDom b ]
                             (betaCorr b))

  retractAt () t = Beta dom' total
                     (Map.fromList [ (i, fst (mom i)) | (i, _) <- dom' ])
                     (Map.fromList [ (i, snd (mom i)) | (i, _) <- dom' ])
                     (Map.fromList [ ((i, j), corr i j)
                                   | ((i, _), (j, _)) <- pairsOf dom' ])
    where
      dom'  = [ (i, n - 1) | (i, n) <- tabFrame t ]
      total = sum [ v | P v <- Map.elems (tabVal t) ]

      -- one class's count pmf, normalised
      pmf i = [ w / total
              | let Tab _ m = marginalise (domSingleton i) t
              , k <- [0 .. popOf i]
              , let P w = Map.findWithDefault (P 0) [k] m ]
      popOf i = maybe 0 id (lookup i dom')

      mom i = betaMoments (popOf i) (pmf i)

      -- the fitted margins, not the empirical ones: the correlation must be
      -- the one that reproduces the observed E[k_i k_j] under the margins
      -- 'include' will actually use, or the round trip would not close.
      fitted i = let (p, r) = mom i in betaMargin (popOf i) p r

      corr i j
        | total <= 0 = 0
        | otherwise  = copulaCorrFor (fitted i) (fitted j) (crossMoment i j)

      crossMoment i j = sum
        [ fromIntegral (ki * kj) * w
        | let Tab fr m = marginalise (domain [i, j]) t
        , (c, P w) <- Map.toList m
        , let ki = c !! idx fr i, let kj = c !! idx fr j ] / total
      idx fr x = length (takeWhile ((/= x) . fst) fr)

-- | Multiply every cell, which is how mass leaves and re-enters the
-- normalised completion.
scaleBy :: Double -> Tab P -> Tab P
scaleBy m (Tab fr v) = Tab fr (Map.map (\(P x) -> P (m * x)) v)

pairsOf :: [a] -> [(a, a)]
pairsOf d = [ (i, j) | (k, i) <- zip [0 :: Int ..] d, j <- drop (k + 1) d ]

-- ---------------------------------------------------------------------------
-- The fast forms

-- | __Marginalisation, in closed form and exactly.__  Restrict to a
-- sub-domain: keep each retained class's \((N, p, ρ)\), keep the submatrix of
-- \(R\), keep the mass.
--
-- __Why it is exact.__  A marginal of a multivariate normal is a multivariate
-- normal on the corresponding submatrix of \(R\), and the thresholds of a
-- retained class do not mention the dropped ones. So summing
-- @include b@ over the dropped classes gives precisely the copula joint of the
-- retained margins under the submatrix — which is @include@ of this value.
-- Retracting that returns the same parameters, so
-- @Via@\'s @marginalise@ and this agree; @beta\/MARGINALISE-HAS-A-CLOSED-FORM@
-- is the check, operation by operation.
--
-- \(O(|x|^2)\) against \(O(\prod_c (N_c+1) \cdot q^{m-1})\) for the reference.
betaRestrict :: Domain -> Beta -> Beta
betaRestrict xs b = b
  { bDom  = keep
  , bRate = Map.filterWithKey (\i _ -> i `elem` xs') (bRate b)
  , bRho  = Map.filterWithKey (\i _ -> i `elem` xs') (bRho b)
  , bCorr = Map.filterWithKey (\(i, j) _ -> i `elem` xs' && j `elem` xs')
                              (bCorr b)
  }
  where
    xs'  = xs
    keep = [ (i, n) | (i, n) <- bDom b, i `elem` xs' ]

-- | __Combination of disjoint summaries, in closed form and exactly.__  The
-- union of the parameters, the product of the masses, and __zero__ across the
-- two blocks.
--
-- __Why it is exact.__  @include a@ and @include b@ are on disjoint domains,
-- so their combination is the product measure. A product of two
-- Gaussian-copula joints /is/ the Gaussian-copula joint of the union under the
-- block-diagonal \(R\) — put the two latent vectors side by side and make them
-- independent — and independence gives \(E[k_i k_j] = E[k_i] E[k_j]\), so
-- retracting recovers cross-correlation zero. @beta\/DISJOINT-COMBINE-HAS-A-CLOSED-FORM@
-- is the check.
--
-- __Overlapping domains have no closed form here__ and this function refuses
-- them rather than guessing: the product of two copula joints that share a
-- class is not a copula joint, and its moments are not a function of the two
-- summaries' moments. That case goes through
-- 'Math.LocalComputation.Approx.Via'.
--
-- \(O(|x| + |y|)\).
betaProduct :: Beta -> Beta -> Beta
betaProduct a b
  | not (null shared) = error $
      "Spyderisk.Likelihood.Impl.Carrier.Beta.betaProduct: " ++ show shared
        ++ " is in both operands --- see the haddock"
  | otherwise = Beta
      { bDom  = sortOn fst (bDom a ++ bDom b)
      , bMass = bMass a * bMass b
      , bRate = Map.union (bRate a) (bRate b)
      , bRho  = Map.union (bRho a) (bRho b)
      , bCorr = Map.union (bCorr a) (bCorr b)
      }
  where shared = domMeet (domain (map fst (bDom a))) (domain (map fst (bDom b)))

-- ---------------------------------------------------------------------------
-- Combination on overlapping domains

-- | __Combination of two summaries that share a class, without the joint.__
--
-- 'betaProduct' refuses this case because it has no closed form: the product
-- of two copula joints sharing a class is not a copula joint, and its moments
-- are not a function of the two summaries' moments.  So this does not compute
-- the product's moments — it __approximates__ them, and is the only operation
-- here that is not a theorem.  Falls through to 'betaProduct' when the domains
-- are in fact disjoint, so it is a total replacement for it.
--
-- == The observation the method rests on
--
-- A 'Beta' keeps a margin per class and a correlation per pair, so
-- @'retractAt'@ reads the joint __only through its one- and two-class
-- marginals__ — it never looks at a cell of the full table.  A fast
-- combination therefore does not need the product joint; it needs the
-- product's low-order marginals.  That is a much smaller object, and this
-- computes it in the sub-world where it lives:
--
-- @
--   the margin at i     the two operands' margins at i, multiplied
--   the moment at i,j   the two operands' BIVARIATE joints at (i, j),
--                       multiplied cellwise
-- @
--
-- Each is the exact product computation carried out on one or two variables
-- instead of on all of them, so the cost is \(O(m^2 N^2 q)\) rather than
-- \(\prod_c (N_c + 1)\), and no dense table over the full domain is ever built
-- — which is the property the carrier exists for and which
-- 'Math.LocalComputation.Approx.Via' gives up.
--
-- == The tilt, and why a class the other operand never mentions still moves
--
-- Marginalising a product does not commute with taking the product of
-- marginals.  A class \(j\) that only \(A\) mentions is still reweighted by
-- \(B\) whenever \(j\) is correlated with something the two share:
-- conditioning on the shared class tilts everything attached to it.  Dropping
-- that was measured at __1.14__ on a three-class shape — a correlation wrong
-- by more than its own range — so it is not dropped.  Each low-order marginal
-- is tilted once per shared class, through the operand's own bivariate (for a
-- margin) or trivariate (for a pair moment) against the other operand's margin
-- at the shared class.  Those are \((N+1)^2\) and \((N+1)^3\) cells, not
-- \(\prod_c (N_c+1)\).
--
-- __Where the approximation is left.__  The tilts are applied __one shared
-- class at a time and multiplied__, so what is dropped is their joint effect.
-- The error is therefore zero at one shared class and grows with the number of
-- shared classes and with the correlation among them.
--
-- __Three cases where it is exact__, and they are not marginal ones:
--
-- [disjoint domains] delegates to 'betaProduct', which is a theorem.
-- [exactly one shared class] there is only one tilt, so nothing is dropped by
--     applying the tilts independently.  Every margin and every pair moment is
--     the true one, to the quadrature.
-- [uncorrelated operands] at \(R = I\) and \(ρ = 0\) each operand is a product
--     of its own margins, so the product's marginals factorise exactly.
--
-- The second is the common case in propagation: a bag's value meeting a
-- separator message on one class is exactly it.
--
-- __What it costs where it is not exact.__  Measured against
-- @'Math.LocalComputation.Approx.Via' Beta@ over three mutually correlated
-- shared classes, the worst parameter disagreement is __0.744__ at
-- \(r = -0.9\) and falls off fast with \(|r|\): 0.37 at \(r = -0.45\) and
-- \(10^{-16}\) at \(r = 0\).  'betaCombineEps' is that measurement, and
-- @beta\/BETACOMBINE-IS-WITHIN-ITS-TOLERANCE@ is where it is taken.
--
-- \(O(m^2 N^3 q^2)\) for \(m\) classes of population at most \(N\) — against
-- \(\prod_c (N_c + 1)\) for the route it replaces, which is the entire point.
betaCombine :: Beta -> Beta -> Beta
betaCombine a b
  | null shared = betaProduct a b
  | otherwise   = Beta
      { bDom  = dom'
      , bMass = mass'
      , bRate = Map.fromList [ (i, fst (mom i)) | (i, _) <- dom' ]
      , bRho  = Map.fromList [ (i, snd (mom i)) | (i, _) <- dom' ]
      , bCorr = Map.fromList [ ((i, j), corr i j)
                             | ((i, _), (j, _)) <- pairsOf dom' ]
      }
  where
    shared = domMeet (domain (map fst (bDom a))) (domain (map fst (bDom b)))

    -- A class in both must be the same variable, so its frames agree; `min`
    -- is a guard and not a policy, and truncation below keeps every list to it.
    popAt i = case (lookup i (bDom a), lookup i (bDom b)) of
      (Just na, Just nb) -> min na nb
      (Just na, Nothing) -> na
      (Nothing, Just nb) -> nb
      (Nothing, Nothing) -> 0

    dom' = [ (i, popAt i)
           | i <- domElems (domain (map fst (bDom a) ++ map fst (bDom b))) ]

    -- One operand's margin at a class, from its parameters alone.  'Nothing'
    -- when the operand does not mention the class, which is the vacuous factor
    -- and multiplies as a constant below.
    margOf x i = do
      n <- lookup i (bDom x)
      pure (take (popAt i + 1) (betaMargin n (betaRate x i) (betaRho x i)))

    -- One operand's margin over the combined frame, all ones where the operand
    -- does not mention the class --- the vacuous factor.
    margOr1 x i = maybe (replicate (popAt i + 1) 1) id (margOf x i)

    -- __The tilt on class j from a shared class i, through operand x.__  A
    -- class that only one operand mentions is still reweighted by the other
    -- operand, whenever it is correlated with something they share: summing
    -- @x@'s (j, i) bivariate against @y@'s margin at i is that reweighting, and
    -- it is exactly the true marginal when i is the only shared class.
    tilt x y j i = [ sum (zipWith (*) row (margOr1 y i)) | row <- biv x j i ]

    -- One operand's share of the product's margin at j: its own margin, tilted
    -- once per shared class.  The tilts are applied independently, which is
    -- what makes this a product of pairwise corrections rather than a joint
    -- one; at a single shared class there is exactly one and no independence
    -- is assumed.
    contribution x y j
      | Nothing <- margOf x j = replicate (popAt j + 1) 1
      | otherwise             = foldl step (margOr1 x j)
                                      [ i | i <- domElems shared, i /= j ]
      where
        -- acc * tilt_i / x_j : the tilt replaces x's own margin rather than
        -- multiplying it, so one shared class leaves the true marginal.
        step acc i = zipWith3 (\v t m -> if m <= 0 then 0 else v * t / m)
                              acc (tilt x y j i) (margOr1 x j)

    -- THE PRODUCT'S MARGIN AT ONE CLASS.
    marg i
      | popAt i < 0 = []
      | otherwise   = normalise (zipWith (*) (contribution a b i)
                                             (contribution b a i))

    mom i    = betaMoments (popAt i) (marg i)
    -- The refitted margin, not the empirical one, for the reason 'retractAt'
    -- gives: the correlation has to be the one that reproduces the moment
    -- under the margins 'include' will actually use.
    fitted i = let (p, r) = mom i in betaMargin (popAt i) p r

    -- One operand's BIVARIATE joint at a pair, over the combined frame.  A
    -- class the operand does not mention is unconstrained, so it contributes a
    -- constant along its axis --- which is what makes the disjoint case come
    -- out at correlation zero, exactly as 'betaProduct' has it.
    biv x i j = case (margOf x i, margOf x j) of
      (Just pi', Just pj') -> copulaBivariate pi' pj' (betaCorr x i j)
      (Just pi', Nothing)  -> [ replicate (nj + 1) v | v <- pi' ]
      (Nothing,  Just pj') -> replicate (ni + 1) pj'
      (Nothing,  Nothing)  -> replicate (ni + 1) (replicate (nj + 1) 1)
      where ni = popAt i
            nj = popAt j

    -- __x's trivariate at (j, k, s)__, when x mentions all three.  The general
    -- completion asked for three classes; \((N+1)^3\) cells and no more.
    tri x j k s kj kk ks = case mapM (margOf x) [j, k, s] of
      Nothing -> 0
      Just ms ->
        let Tab fr m = copulaJoint (zip [j, k, s] ms) (betaCorr x)
            sel v | v == j    = kj
                  | v == k    = kk
                  | otherwise = ks
        in  case Map.lookup [ sel v | (v, _) <- fr ] m of
              Just (P w) -> w
              Nothing    -> 0

    -- __The tilt on the pair (j, k) from a shared class s__, the two-class
    -- counterpart of 'tilt': x's (j, k, s) trivariate summed against the other
    -- operand's margin at s.  Only defined where x mentions all three; where it
    -- does not, 'biv' already carries the missing class as a constant along its
    -- axis and no tilt is owed.
    tiltPair x y j k s =
      [ [ sum [ tri x j k s kj kk ks * (margOr1 y s !! ks)
              | ks <- [0 .. popAt s] ]
        | kk <- [0 .. popAt k] ]
      | kj <- [0 .. popAt j] ]

    pairContribution x y j k = foldl step (biv x j k) tiltable
      where
        tiltable = [ s | s <- domElems shared, s /= j, s /= k
                       , Just _ <- [mapM (margOf x) [j, k, s]] ]
        step acc s = zipWith3 (zipWith3 (\v t m -> if m <= 0 then 0
                                                            else v * t / m))
                              acc (tiltPair x y j k s) (biv x j k)

    corr i j
      | tot <= 0  = 0
      | otherwise = copulaCorrFor (fitted i) (fitted j) (cross / tot)
      where
        prod  = zipWith (zipWith (*)) (pairContribution a b i j)
                                      (pairContribution b a i j)
        tot   = sum (map sum prod)
        cross = sum [ fromIntegral (ki * kj) * w
                    | (ki, row) <- zip [0 :: Int ..] prod
                    , (kj, w)   <- zip [0 :: Int ..] row ]

    -- The masses multiply, times what the shared classes' margins have in
    -- common: for one shared class that is the product's total exactly, and
    -- for several it is the same factorisation the margins above assume.
    mass' = bMass a * bMass b * product
      [ sum (zipWith (*) x y)
      | i <- domElems shared, Just x <- [margOf a i], Just y <- [margOf b i] ]

-- | Rescale to a pmf; an all-zero list is returned unchanged rather than
-- producing @NaN@, and 'betaMoments' reads that as the degenerate case.
normalise :: [Double] -> [Double]
normalise xs
  | t <= 0    = xs
  | otherwise = map (/ t) xs
  where t = sum xs

-- ---------------------------------------------------------------------------
-- The tolerance

-- | __The tolerance @Via Beta@ claims__, as an absolute difference between two
-- schedules' answers for one class.
--
-- Measured, not chosen: @schedule\/VIA-BETA-IS-NOT-SCHEDULE-INVARIANT@ runs
-- five named elimination orders over eight shapes and records the largest
-- disagreement, which is __0.281__ on @layered-3x3@. This is the value rounded
-- up, and it is the __largest tolerance any carrier here claims__ — @Fac 2..4@
-- and @Hyb 4@ reach 0.25, @Via Pair@ 0.067.
--
-- That ordering is not an accident and is the honest reading of the trade:
-- this carrier commits to more per class than any other summary, so a
-- retraction re-chooses more, and two schedules' choices can drift further
-- apart. Its answers are a function of the model /and/ the
-- 'Math.LocalComputation.Policy.OrderPolicy', and both must be reported.
betaEps :: Double
betaEps = 0.29

-- | __The tolerance 'betaCombine' claims__, as an absolute difference between
-- its answer and @'Math.LocalComputation.Approx.Via' Beta@'s on one operation.
--
-- Measured, not chosen: @beta\/BETACOMBINE-IS-WITHIN-ITS-TOLERANCE@ runs both
-- routes over the shared-domain shapes small enough for @Via@ to finish and
-- records the largest disagreement.  The worst is __0.744__, on three
-- mutually correlated shared classes at \(r = -0.9\); this is that rounded up.
--
-- It is far larger than 'betaEps' and that is the honest reading of the trade:
-- 'betaEps' bounds two /exact/ schedules against each other, where this bounds
-- an approximation against the exact route it replaces.  Both are worst cases
-- over an adversarial sweep and neither is typical — the same sweep is at
-- \(10^{-16}\) wherever the shared classes are uncorrelated, and 'betaCombine'
-- is exact outright at one shared class.  A carrier using it carries both
-- numbers.
betaCombineEps :: Double
betaCombineEps = 0.75

-- | The sup distance between what two summaries mean, which is the distance of
-- the tables they include to. Needed because
-- 'Math.ValuationAlgebra.LaxValuationAlgebra' is stated over a metric, and
-- there is no distance on \((p, ρ, R)\) that answers the question the law
-- asks: the law is about /answers/, so the metric must be on the joints.
instance MetricSpace (Via Beta) where
  dist (Via a) (Via b) = dist (include a :: Tab P) (include b :: Tab P)

-- | __Lax.__  V5 fails: this carrier retracts at every marginalisation, so two
-- elimination orders need not agree. 'betaEps' is what they are measured to
-- agree within.
instance LaxValuationAlgebra (Via Beta) where
  vEps = betaEps
