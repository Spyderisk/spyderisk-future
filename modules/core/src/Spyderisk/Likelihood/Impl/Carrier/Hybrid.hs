{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Where a Spyderisk model enters the hybrid carrier.
--
-- The carrier is "Math.LocalComputation.Carrier.Hybrid": exact while a valuation is
-- narrower than its 'Width', retracted above it.  This module supplies the
-- model boundary and 'hybAt', the carrier policy that names a threshold.  What
-- it turns on is that —
--
-- > __the site of approximation must never be the gate factor.__
--
-- 'Math.LocalComputation.Approx.Via' retracts after /every/ operation, 'gateFactor'
-- included, so a summary carrier used through it never sees an exact gate.
-- Here a gate is built exactly ('hybExact') and can be trimmed only by what
-- the caller asks for afterwards.
--
-- __The instance is an orphan__, for the reason given in
-- "Spyderisk.Likelihood.Impl.Carrier.Table".
module Spyderisk.Likelihood.Impl.Carrier.Hybrid
  ( module Math.LocalComputation.Carrier.Hybrid
    -- * Solving at a width
  ) where

import Math.LocalComputation.Approx (Approximates, Budget, Summary(Sem))
import Math.LocalComputation.Carrier.Hybrid

import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics

instance forall r. (Approximates r (Tab (Sem r)), Monoid (Budget r),
                     TabularModel (Sem r), SummaryApprox r)
    => LikelihoodCalculationModelSemantics (Hyb r) where
  type Val (Hyb r) = MVal (Sem r)
  type Pop (Hyb r) = MPop (Sem r)

  approximates  = summaryApproximates @r
  vNoFire       = noFire @(Sem r)

  -- Exact, whatever the run's threshold is.  Whether the gate survives what
  -- follows is the caller's 'hybAt' to decide; nothing is lost here.
  gateFactor ps a g    = hybExact (gateFactor ps a g)
  priorOf a n v        = hybExact (priorOf a n v)
  readAt (Hyb _ t) a p = readAt t a p

