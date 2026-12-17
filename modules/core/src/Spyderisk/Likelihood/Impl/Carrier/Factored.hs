{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Where a Spyderisk model enters the width-bounded factored carrier.
--
-- The carrier is "Math.LocalComputation.Carrier.Factored": a valuation is a product
-- of tables no wider than its 'Width', which is mini-bucket elimination and
-- mentions no Spyderisk.  This module supplies the model boundary, and 'facAt',
-- the carrier policy that names a width.
--
-- __A gate is placed exactly, and narrowed afterwards.__  'gateFactor' hands
-- the carrier a 'Math.LocalComputation.Carrier.Factored.Defer'red part at the
-- gate's own width, so a factor enters intact whatever width the run is at;
-- 'facAt', applied as a 'Spyderisk.Infer.Solver.Solve.CarrierPolicy' by
-- 'Spyderisk.Catalogue.facSolver', is what decides how much of it to keep.
-- The approximation
-- therefore happens at one site, chosen at the call site.
--
-- __And it is placed without being built.__  The part is the gate's frame plus
-- 'gateMarginal', a closed form for its marginal onto any chunk, so narrowing
-- to width \(w\) builds \(O(2^{w} n)\) cells and never the table's
-- \(2^{n+1}\).  The width therefore bounds what is __built__ and not only what
-- is kept; a gate the closed form declines
-- ('gateClosedFrame') falls back to the dense table and gets the same answer.
-- @Test.Infer.FactoredSpec@ checks both halves — the agreement at every width,
-- and a 24-parent gate whose table has 33 million rows being marginalised
-- without one.
--
-- __The instance is an orphan__, for the reason given in
-- "Spyderisk.Likelihood.Impl.Carrier.Table".
module Spyderisk.Likelihood.Impl.Carrier.Factored
  ( module Math.LocalComputation.Carrier.Factored
    -- * Solving at a width
    -- * The closed form a gate enters by
  , gateClosedFrame
  , gateMarginal
  , sTimesN
  ) where

import Data.List (nub)

import Math.Semiring (Semiring, ssum, zero, (<+>))
import Math.ValuationAlgebra
import Math.LocalComputation.Carrier.Factored
import Math.LocalComputation.Carrier.Table (mkTab)
import Math.LocalComputation.Frame (Frame, normFrame, frameMeet)

import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Gate

instance forall s. (TabularModel s, Semiring s) => LikelihoodCalculationModelSemantics (Fac s) where
  type Val (Fac s) = MVal s
  type Pop (Fac s) = MPop s

  approximates  = frameApproximates @s
  vNoFire       = noFire @s

  -- The gate enters as a DEFERRED part: its frame, and a closed form for its
  -- marginal onto any chunk.  Nothing is approximated here — the part is at
  -- its own width, so a run without a 'facAt' still holds every gate exactly,
  -- and a run WITH a width does not build the full table first.
  gateFactor ps a g
    | Just fr <- gateClosedFrame @s ps a g = facDeferred fr (gateMarginal @s ps a g fr)
    | otherwise                            = facExact (gateFactor ps a g :: Tab s)

  priorOf a n v = facExact (priorOf a n v :: Tab s)

  readAt f a p = readAt (facExpand (marginalise (domSingleton a) f)) a p

-- ---------------------------------------------------------------------------
-- The closed form

-- | The gate's frame, when 'gateMarginal' \'s closed form applies to it, and
-- 'Nothing' when the dense route has to be taken instead.
--
-- Three conditions, each of them what one step of the derivation needs:
--
-- [binary frames] every class is population 1, so a parent has two states and
--   the /one/ state that leaves its edge inactive is unique.  Above population
--   1 a class holds a count and the excluded assignments no longer split two
--   ways — @'Spyderisk.Likelihood.Impl.Value.Multiset'@ and the level frames land here.
-- [no repeated parent] a class read by two edges is one frame variable driving
--   two literals, so the excluded assignments are not a free product and the
--   count below is wrong.
-- [child not a parent] the same, for a self-loop.
--
-- Falling back rather than failing is deliberate: the answer is identical
-- either way, so this predicate is a /cost/ decision and never a modelling
-- one.  @factored\/the-closed-form-and-the-dense-route-agree@ checks the two
-- against each other wherever both apply, and
-- @factored\/an-excluded-gate-still-gets-the-right-answer@ covers the fallback.
gateClosedFrame :: forall s. TabularModel s
                => [ClassId] -> ClassId -> Gate (MPop s) -> Maybe Frame
gateClosedFrame ps a g
  | all (== 2) (nChild : nPars)
  , length (nub ps) == length ps
  , a `notElem` ps
  = Just (normFrame ((a, nChild) : zip ps nPars))
  | otherwise
  = Nothing
  where
    nChild = frameSize @s (gatePop g)
    nPars  = map (frameSize @s) (edgePops g)

-- | __A gate's marginal onto a chunk, without the gate's table.__
--
-- The table has \(2^{n+1}\) rows; this reads \(O(2^{|d|} n)\) of them, which is
-- what makes the width bound what is /built/ and not merely what is kept.
--
-- __The derivation.__  A gate is @'Combine' comb es@, so its row depends on the
-- parents only through the fold of their literals — @gateRow@ cannot see an
-- excluded parent except through @comb@.  At binary frames each excluded
-- parent has exactly one state whose literal is @comb@'s unit (0 for
-- 'Disjunctive', 1 for 'Conjunctive', inverted by a 'Negative' polarity), so
-- over \(k\) excluded parents:
--
-- \[
--   \sum_{E} \mathrm{row}(E) \;=\; \mathrm{row}(E_{0}) \;+\;
--     (2^{k}-1)\cdot \mathrm{row}(E_{1})
-- \]
--
-- where \(E_0\) is that one distinguished assignment and \(E_1\) is any other
-- — every other assignment drives the fold identically, so they are one term
-- with a multiplicity.  The multiplicity is taken in the semiring by
-- 'sTimesN', which is the sum the dense route would have formed and therefore
-- agrees on an idempotent semiring (where it collapses to one term) exactly as
-- it does on \(\mathbb{R}_{\ge 0}\).
--
-- The child is summed over when the chunk excludes it, which is two terms and
-- needs no such argument.
gateMarginal :: forall s. (TabularModel s, Semiring s)
             => [ClassId] -> ClassId -> Gate (MPop s) -> Frame
             -> Domain -> Tab s
gateMarginal ps a g fr d = mkTab (frameMeet fr d) cell
  where
    specs    = edgeSpecs g
    childPop = gatePop g
    comb     = case gateBody g of Combine c _ -> c

    excluded = [ (p, sp) | (p, sp) <- zip ps specs, p `notElem` d ]
    k        = length excluded

    -- The state whose literal is the combinator's unit.
    restState sp = case (comb, esPolarity sp) of
      (Disjunctive, Positive) -> 0
      (Disjunctive, Negative) -> 1
      (Conjunctive, Positive) -> 1
      (Conjunctive, Negative) -> 0

    distinguished = [ (p, restState sp) | (p, sp) <- excluded ]
    theOther      = case distinguished of
      []            -> []
      ((p, v) : rs) -> (p, 1 - v) : rs

    cell at = ssum [ row at cs | cs <- childStates at ]

    childStates at
      | a `elem` d = [ at a ]
      | otherwise  = [ 0 .. frameSize @s childPop - 1 ]

    row at cs
      | k == 0    = rowWith at [] cs
      | otherwise = rowWith at distinguished cs
                      <+> sTimesN (2 ^ k - 1) (rowWith at theOther cs)

    rowWith at rep cs =
      gateRow g [ stateAt @s (esParentPop sp) (stateOf at rep p)
                | (p, sp) <- zip ps specs ]
                (stateAt @s childPop cs)

    stateOf at rep p = maybe (at p) id (lookup p rep)

-- | @n@ copies of a value summed, by doubling: \(O(\log n)\) additions rather
-- than \(n\).
--
-- The multiplicity in 'gateMarginal'.  On an idempotent semiring every @n > 0@
-- gives the value back, which is why the closed form is right there too and
-- not only over \(\mathbb{R}_{\ge 0}\).
sTimesN :: Semiring s => Integer -> s -> s
sTimesN n x
  | n <= 0    = zero
  | odd n     = x <+> doubled
  | otherwise = doubled
  where
    doubled = let h = sTimesN (n `div` 2) x in h <+> h

