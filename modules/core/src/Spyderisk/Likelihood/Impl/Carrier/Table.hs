{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Where a Spyderisk model enters the exact table carrier.
--
-- The carrier itself is "Math.LocalComputation.Carrier.Table": a valuation is one
-- semiring value per assignment, and nothing about it mentions Spyderisk.
-- This module supplies the one thing that does — the
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.LikelihoodCalculationModelSemantics' instance that turns a gate into a factor
-- and reads an answer back out.
--
-- __The instance is an orphan.__  'Tab' is general mathematics
-- and 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.LikelihoodCalculationModelSemantics' is the Spyderisk boundary, so the
-- instance has no home in either module.  It is harmless here: the library is
-- closed and always ships both, so no second, conflicting instance can exist.
--
-- __Counts, not bits.__  A class is a /population/ of exchangeable Boolean
-- instances, so its state is the __count__ of instances that hold: the frame
-- of a class of population \(N\) has \(N+1\) states.  Population 1 is the
-- Boolean case at size 2, and everything written for bits still runs
-- unchanged.
module Spyderisk.Likelihood.Impl.Carrier.Table
  ( module Math.LocalComputation.Carrier.Table
  , module Math.LocalComputation.Frame
  ) where

import qualified Data.Map.Strict as Map

import Math.Semiring
import Math.ValuationAlgebra
import Math.LocalComputation.Carrier.Table
import Math.LocalComputation.Frame

import Spyderisk.Likelihood.API.Gate (edgePops, gatePop)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..), states)

instance forall s. (TabularModel s, Semiring s) => LikelihoodCalculationModelSemantics (Tab s) where
  type Val (Tab s) = MVal s
  type Pop (Tab s) = MPop s

  approximates  = frameApproximates @s
  vNoFire       = noFire @s

  -- A gate is a factor on parents u {child}, over their frames.  The
  -- populations come off the gate itself: the child's from gateNodePop, each
  -- parent's from its edge.
  --
  -- __This is the one place indices become states.__  The table indexes rows
  -- by Int because a table must; 'Spyderisk.Likelihood.Impl.Carrier.stateAt' turns each
  -- index into whatever the instance says a class can be, and past here
  -- nothing is positional.  The state lists are built once per class rather
  -- than once per row, since the row function runs over the whole frame.
  gateFactor ps a g = mkTab fr $ \at ->
      gateRow g [ st !! at p | (p, st) <- parStates ] (childStates !! at a)
    where
      nChild      = frameSize @s (gatePop g)
      childStates = states @s (gatePop g)
      parStates   = [ (p, states @s q) | (p, q) <- zip ps (edgePops g) ]
      fr          = (a, nChild)
                      : [ (p, frameSize @s q) | (p, q) <- zip ps (edgePops g) ]

  priorOf a n v = mkTab [(a, frameSize @s n)] $ \at ->
                    priorRow n v (stateAt @s n (at a))

  readAt t a pop
    | a `notElem` vDomain t = error $
        "Spyderisk.Likelihood.Impl.Carrier.Table.readAt: " ++ show a ++ " not in "
          ++ show (vDomain t)
    | n /= frameSize @s pop = error $
        "Spyderisk.Likelihood.Impl.Carrier.Table.readAt: " ++ show a ++ " has "
          ++ show n ++ " states in the factor but its population declares "
          ++ show (frameSize @s pop)
    | otherwise = readFrame (zip (states @s pop)
                                 [ Map.findWithDefault zero [k] m
                                 | k <- [0 .. n - 1] ])
    where
      Tab fr m = marginalise (domSingleton a) t
      n        = frameSizeOf fr a
