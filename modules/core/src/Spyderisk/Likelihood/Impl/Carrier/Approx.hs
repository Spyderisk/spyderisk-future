{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Where a Spyderisk model enters a carrier defined by retraction.
--
-- "Math.LocalComputation.Approx" derives the /algebra/ of a summary family from two
-- maps: include what the summary means, do the operation exactly, retract.
-- That construction mentions no Spyderisk.  This module adds the boundary —
-- what a gate and a prior become in such a family, and what comes back out.
--
-- __Use 'Math.LocalComputation.Approx.Via' one operation at a time.__  It retracts
-- after /every/ step, including 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.gateFactor', so a
-- summary carrier used through it never sees an exact gate.  That is the right
-- object for measuring a retraction's error per operation, and the wrong one
-- for running a model; "Spyderisk.Likelihood.Impl.Carrier.Hybrid" is the latter.
--
-- __The instance is an orphan__, for the reason given in
-- "Spyderisk.Likelihood.Impl.Carrier.Table".
module Spyderisk.Likelihood.Impl.Carrier.Approx
  ( module Math.LocalComputation.Approx
  ) where

import Math.LocalComputation.Approx
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)

import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))

instance forall r. (Approximates r (Tab (Sem r)), Monoid (Budget r),
                     TabularModel (Sem r), SummaryApprox r)
    => LikelihoodCalculationModelSemantics (Via r) where
  type Val (Via r) = MVal (Sem r)
  type Pop (Via r) = MPop (Sem r)

  approximates  = summaryApproximates @r
  vNoFire       = noFire @(Sem r)

  gateFactor ps a g = Via (retract (gateFactor ps a g :: Tab (Sem r)))
  priorOf a n v       = Via (retract (priorOf a n v :: Tab (Sem r)))
  readAt (Via r) a p  = readAt (include r :: Tab (Sem r)) a p
