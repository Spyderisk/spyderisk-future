{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE TypeApplications #-}

-- | The __rate__ carrier: one number per class, and the derivation of what
-- that number costs.
--
-- @
--   Φ_x  =  { (mass, (p_i)_{i ∈ x}) }        one per-instance rate per class
-- @
--
-- This is the representation the Java Spyderisk uses and a Spyderisk report
-- prints.  It is not postulated: it is defined by an
-- 'Math.LocalComputation.Approx.Approximates' instance against the exact
-- count-frame carrier, so every population formula it obeys is a consequence
-- rather than an axiom, and every discrepancy is measurable.
--
-- __And against a second target__, the width-1 factored carrier, which is the
-- same statement at a cost linear in the domain rather than exponential in it.
-- The two agree operation by operation
-- (@approx\/THE-TWO-TARGETS-SPECIFY-THE-SAME-ALGEBRA@), which is what makes
-- "the target is a parameter" a fact about this summary rather than about the
-- class's signature.
--
-- == The two maps
--
-- @
--   include :  p  ↦  Binomial(N, p)      "N exchangeable instances, independent"
--   retract :  t  ↦  E[k] / N            the mean rate
-- @
--
-- __'include' is the whole content.__  Saying that a class is summarised by
-- one rate @p@ is saying that its @N@ instances are independent and
-- identically distributed at @p@ — and that /is/ the binomial.  Nothing else
-- about the summary needs stating, and the population arithmetic follows:
--
-- @
--   AnyAny existential   Σ_{k ≥ 1} C(N,k) p^k (1-p)^(N-k)  =  1 − (1−p)^N
--   AnyAny universal     Σ_{k = N} ...                     =  p^N
-- @
--
-- Those are Spyderisk's @L_S@ and @L_N@, and they are __theorems here__ rather
-- than rules of the scale.  @rates\/anyany-existential-is-one-minus-q-to-the-n@
-- checks exactly that, by running the solver rather than by evaluating a
-- formula.
--
-- == Where the error is, and where it is not
--
-- @
--   populations         EXACT — the binomial is what "one rate" means
--   within a class      EXACT — instances really are exchangeable and iid
--   between classes     LOSSY — two classes' rates say nothing about their
--                               joint, so a shared cause is forgotten
-- @
--
-- That is a much better-behaved failure than the width-1 factored carrier's:
-- there, retracting a /gate/ deleted the model
-- (@solve\/factored-width-1-destroys-the-gate@).  Here gates are never
-- retracted — 'Math.LocalComputation.Approx.Via' includes both operands
-- before combining, so a gate's coupling is used in full and only the
-- /result/ is summarised.  The diamond therefore comes out at @p²@ rather
-- than at nothing: a wrong answer to the right question, which is what an
-- approximation should be.
module Spyderisk.Likelihood.Impl.Carrier.Rates
  ( Rates(..)
  , ratesOf
  , rateAt
  ) where

import Data.List (sortOn)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.Impl.Carrier.Approx
import Math.LocalComputation.Carrier.Factored
  (Fac, Width(..), facExpand, facParts, facDense)
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..), binom)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))

-- | A per-instance rate for each class, and the mass.
--
-- __Invariant.__  @rDom@ is in 'domain' normal form and pairs each class with
-- its population @N@ (not its frame size); @rRate@ has an entry for every
-- class in it.
data Rates = Rates
  { rDom  :: [(ClassId, Int)]      -- ^ class, and its population
  , rMass :: Double
  , rRate :: Map ClassId Double    -- ^ per-instance rate
  } deriving (Eq, Show)

-- | Build from populations and rates.
ratesOf :: Double -> [(ClassId, Int, Double)] -> Rates
ratesOf m xs = Rates [ (i, n) | (i, n, _) <- sorted ] m
                     (Map.fromList [ (i, p) | (i, _, p) <- sorted ])
  where sorted = sortOn (\(i, _, _) -> i) xs

-- | The rate held for a class; @0@ if the class is outside the domain.
-- \\(O(\\log n)\\).
rateAt :: Rates -> ClassId -> Double
rateAt r i = Map.findWithDefault 0 i (rRate r)

-- ---------------------------------------------------------------------------

instance Summary Rates where
  type Sem Rates = P

-- | Retracts after every operation, like every summary family here; no
-- tolerance against the exact reference has been measured for it, unlike
-- 'Spyderisk.Likelihood.Impl.Carrier.Beta.Beta'.
instance SummaryApprox Rates where
  summaryApproximates = Retracts Nothing

-- | The summary against the __dense table__: the reference, and exponential in
-- the domain.
instance Approximates Rates (Tab P) where
  -- N independent instances at rate p: the binomial, per class, multiplied.
  include r = mkTab [ (i, frameSize @P n) | (i, n) <- rDom r ] $ \at ->
    P (rMass r * product [ binom n (at i) (rateAt r i) | (i, n) <- rDom r ])

  -- The mean rate, which is exactly 'readAt'.  Stating it that way is not a
  -- shortcut: it says the summary keeps precisely what the model boundary
  -- reports and nothing else, which is what makes the retraction law hold
  -- observationally by construction.
  retractAt () t = Rates dom' total
                     (Map.fromList [ (i, readAt t i n) | (i, n) <- dom' ])
    where
      dom'  = [ (i, n - 1) | (i, n) <- tabFrame t ]
      total = sum [ v | P v <- Map.elems (tabVal t) ]

-- | __The same summary against the width-1 factored carrier__, which is the
-- one place the generality of 'Approximates' is used rather than merely
-- available.
--
-- Saying that a class is one rate /is/ saying that the classes are independent,
-- so the object @ι@ builds is a product of one binomial per class — which is
-- a 'Fac' of width 1 exactly, with no dense table anywhere.  The two targets
-- specify the __same algebra__ (@approx\/THE-TWO-TARGETS-SPECIFY-THE-SAME-ALGEBRA@)
-- and they cost differently:
--
-- @
--   Tab   ∏_c (N_c + 1) cells                    exponential in the domain
--   Fac   Σ_c (N_c + 1) cells, one part each     linear in it
-- @
--
-- So a summary can be specified against an algebra it can afford, rather than
-- through a table it cannot.
instance Approximates Rates (Fac P) where
  include r = facDense (Width 1)
    [ mkTab [(i, frameSize @P n)] (\at -> P (binom n (at i) (rateAt r i)))
    | (i, n) <- rDom r ]

  -- Read each class's marginal from its own part.  The mass of a product of
  -- parts is the product of their masses, so neither the rates nor the total
  -- needs the joint --- which is the whole point of this target.
  retractAt () f = Rates dom' total
                     (Map.fromList [ (i, readAt (marg i) i n) | (i, n) <- dom' ])
    where
      -- through a Map, because a product may hold several parts on one class
      -- and each names the same frame; the keys come out sorted, which is the
      -- normal form 'rDom' promises.
      dom'   = [ (i, n - 1)
               | (i, n) <- Map.toList
                             (Map.fromList (concatMap tabDom (facParts f))) ]
      marg i = facExpand (marginalise (domSingleton i) f)
      total  = product [ sum [ v | P v <- Map.elems (tabVal p) ]
                       | p <- facParts f ]
