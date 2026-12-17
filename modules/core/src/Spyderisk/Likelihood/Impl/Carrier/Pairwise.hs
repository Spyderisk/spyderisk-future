{-# LANGUAGE TypeFamilies #-}

-- | The __two-moment__ carrier: per-class rates and pairwise correlations.
--
-- @
--   Φ_x  =  { (mass, (p_i)_{i∈x}, (ρ_ij)_{i<j∈x}) }
-- @
--
-- Defined by its 'Approximates' instance and nothing else: the carrier
-- supplies only the two maps that say what a two-moment summary /means/, and
-- @'Math.LocalComputation.Approx.Via' Pair@ derives every operation from them.
-- It is therefore __correct by construction, and exponential__ — a
-- specification a fast closed form can be checked against operation by
-- operation.
--
-- __Boolean frames only.__  A two-moment summary is a summary of a
-- /multivariate Bernoulli/: rates and pairwise correlations of __bits__.  A
-- class with a population holds a count, and a count has no rate-and-rho
-- summary of this shape — its own first two moments would be a different
-- object.  So 'include' and 'retract' reject anything but a size-2 frame
-- rather than quietly reading a count as a bit.  Populations are the
-- count-frame carrier's business
-- ("Spyderisk.Likelihood.Impl.Carrier.Table" over "Spyderisk.Likelihood.Impl.Value.SemiProb")
-- and the rate carrier's ("Spyderisk.Likelihood.Impl.Carrier.Rates").
--
-- __The completion.__  A pairwise summary does not determine a joint, so
-- 'include' has to choose one.  It uses the second-order
-- __Bahadur--Lazarsfeld expansion__
--
-- @
--   P(x)  =  mass · ∏ᵢ pᵢ(xᵢ) · ( 1 + Σ_{i<j} ρ_ij zᵢ zⱼ )
--   zᵢ    =  (xᵢ − pᵢ) / √(pᵢ(1−pᵢ))
-- @
--
-- which is the standard second-order expansion of a multivariate Bernoulli
-- around independence.  Truncating at second order can make a cell negative for
-- large @|ρ|@; those are clamped to zero, which costs a little mass and cannot
-- make the result meaningless.  At @ρ = 0@ it is the independent product, so
-- 'Spyderisk.Likelihood.Impl.Carrier.Factored.Fac' at width 1 sits inside this carrier
-- as the @ρ = 0@ subfamily.
--
-- __The completion is a free choice, and there are two of them.__
-- 'pairBahadur' is the sum above; 'pairProduct' is the same corrections
-- multiplied rather than added,
--
-- @
--   P(x)  =  mass · ∏ᵢ pᵢ(xᵢ) · ∏_{i<j} ( 1 + ρ_ij zᵢ zⱼ )
-- @
--
-- which is the pairwise log-linear form.  They agree to first order in @ρ@,
-- agree /exactly/ on one and two classes — where the moments determine the
-- joint and there is nothing to complete — and differ from three classes up.
-- 'include' is 'pairBahadur'.  How far apart they are is measured by
-- @schedule\/THE-TWO-COMPLETIONS-DIFFER@: the difference is of the same order
-- as the approximation itself, so a completion is a carrier-level freedom and
-- not a detail.
module Spyderisk.Likelihood.Impl.Carrier.Pairwise
  ( Pair(..)
  , pairOf
  , pairRate
  , pairRho
    -- * The two completions
  , pairBahadur
  , pairProduct
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.Impl.Carrier.Approx
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics

-- | Mass, marginal rates, and pairwise correlations.
--
-- __Invariant.__  @pDom@ is in 'domain' normal form; @pRate@ has a key for
-- every class in it; @pRho@ is keyed by ordered pairs @(i, j)@ with @i < j@,
-- and a missing pair means zero.
data Pair = Pair
  { pDom  :: Domain
  , pMass :: Double
  , pRate :: Map ClassId Double            -- ^ @P(i = True)@, normalised
  , pRho  :: Map (ClassId, ClassId) Double -- ^ Pearson @ρ@, @i < j@
  } deriving (Eq, Show)

-- | Build from rates and correlations, normalising the domain.
pairOf :: Double -> [(ClassId, Double)] -> [((ClassId, ClassId), Double)] -> Pair
pairOf m rs cs = Pair (domain (map fst rs)) m (Map.fromList rs)
                      (Map.fromList [ (ord2 k, v) | (k, v) <- cs ])

-- | The marginal rate of a class; @0@ if the class is outside the domain.
-- \\(O(\\log n)\\).
pairRate :: Pair -> ClassId -> Double
pairRate p i = Map.findWithDefault 0 i (pRate p)

-- | The correlation between two classes, symmetric in its arguments; @0@ if
-- the pair carries none.  \\(O(\\log n)\\).
pairRho :: Pair -> ClassId -> ClassId -> Double
pairRho p i j
  | i == j    = 1
  | otherwise = Map.findWithDefault 0 (ord2 (i, j)) (pRho p)

ord2 :: (ClassId, ClassId) -> (ClassId, ClassId)
ord2 (a, b) = if a <= b then (a, b) else (b, a)

-- ---------------------------------------------------------------------------

-- | __The Bahadur--Lazarsfeld completion__: the pairwise corrections summed.
-- What 'include' is.
--
-- \(O(2^{|x|} \cdot |x|^2)\): every cell, and every pair at every cell.
pairBahadur :: Pair -> Tab P
pairBahadur = completion (\cs -> 1 + sum cs)


-- | __The product completion__: the same corrections multiplied — the pairwise
-- log-linear form.
--
-- Same cost as 'pairBahadur', and the same information: both read only the
-- rates and the correlations, so any difference between them is the
-- completion's and nothing else's.
pairProduct :: Pair -> Tab P
pairProduct = completion (product . map (1 +))

-- | The two completions, sharing everything but how the per-pair corrections
-- are joined.  A negative cell is clamped to zero — a second-order truncation
-- can produce one at large @|ρ|@, and it costs a little mass rather than
-- meaning.
completion :: ([Double] -> Double) -> Pair -> Tab P
completion join p = mkTab [ (i, 2) | i <- domElems (pDom p) ] $ \at' ->
  let at i = at' i /= 0
  in  P (max 0 (pMass p * indep at * join (corrs at)))
  where
    indep at = product [ if at i then r i else 1 - r i | i <- domElems (pDom p) ]
    corrs at = [ pairRho p i j * z at i * z at j | (i, j) <- domPairs (pDom p) ]
    r i      = pairRate p i
    z at i
      | sd <= 0   = 0
      | otherwise = ((if at i then 1 else 0) - r i) / sd
      where sd = sqrt (r i * (1 - r i))

instance Summary Pair where
  type Sem Pair = P

-- | Retracts after every operation; no tolerance against the exact reference
-- has been measured for it, unlike 'Spyderisk.Likelihood.Impl.Carrier.Beta.Beta'.
instance SummaryApprox Pair where
  summaryApproximates = Retracts Nothing

instance Approximates Pair (Tab P) where
  include = pairBahadur

  -- Read the moments straight off the table.  Exact for any input, so the
  -- retraction law holds observationally for every table whose own moments are
  -- realisable — which is what makes representable summaries fixed points.
  -- The budget is @()@: two moments are two moments, and there is no dial.
  retractAt () t
    | any ((/= 2) . snd) (tabDom t) = error
        "Spyderisk.Likelihood.Impl.Carrier.Pairwise.retract: count frames have no \
        \two-moment summary of this shape --- see the module header"
    | otherwise = Pair d m
                    (domToMap rate d)
                    (Map.fromList [ ((i, j), rho i j) | (i, j) <- domPairs d ])
    where
      d      = frameDomain (tabDom t)
      total  = sumOver (const True)
      m      = total
      sumOver q = sum [ v | (c, P v) <- Map.toList (tabVal t), q (asAt c) ]
        where asAt c x = maybe False ((/= 0) . (c !!)) (indexOf x)
      indexOf x = lookup x (zip (frameVars (tabDom t)) [0 ..])

      rate i | total <= 0 = 0
             | otherwise  = sumOver (\at -> at i) / total

      rho i j
        | si <= 0 || sj <= 0 = 0
        | total <= 0         = 0
        | otherwise          = (joint - pi' * pj') / (si * sj)
        where
          pi'   = rate i
          pj'   = rate j
          joint = sumOver (\at -> at i && at j) / total
          si    = sqrt (pi' * (1 - pi'))
          sj    = sqrt (pj' * (1 - pj'))

