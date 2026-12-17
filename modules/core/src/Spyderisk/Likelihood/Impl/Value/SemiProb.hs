{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | The probability semiring @(ℝ≥0, +, ×)@ — __and the exact population
-- semantics__.
--
-- Over "Spyderisk.Likelihood.Impl.Carrier.Table" this is the exact instance, so every
-- solver here computes exact marginals on it, at @∏(N_v + 1)@ per factor.  It
-- is the reference the summary carriers are measured against.
--
-- __It is not idempotent__, and that is the whole difference from
-- "Spyderisk.Likelihood.Impl.Value.SemiOrdinal": no
-- 'Math.Semiring.Idempotent' instance, so no
-- 'Math.Lattice' instance, so no fixpoint solver.  Cycles
-- here must go through "Spyderisk.Infer.Solver.Unroll" instead.
--
-- == Populations, exactly
--
-- A class of population @N@ is @N@ exchangeable Boolean instances, so its
-- state is the __count__ @k ∈ {0..N}@ and its frame has @N + 1@ points.  Three
-- consequences, and not one of them needed a new semiring:
--
-- [priors]  @N@ instances each holding independently at rate @p@ gives the
--           __binomial__ @C(N,k) p^k (1-p)^(N-k)@ — 'priorRow'.
--
-- [gates]   each edge turns its parent's count into how many child instances
--           it drives; the combinator says how many are driven overall
--           — 'gateRow', via 'Spyderisk.Likelihood.Impl.Carrier.driven'.
--
-- [readout] a class's answer is the __mean rate__ @E[k] \/ N@, which at
--           @N = 1@ is exactly @P(active)@, so nothing written for the Boolean
--           case changes meaning — 'readFrame'.
--
-- __What this buys.__  The population formulae stop being arithmetic /rules/
-- that have to be justified.  @1 − (1−p)^N@ is nowhere in this module: it
-- falls out of summing a binomial prior against an @AnyAny@ gate's indicator.
-- Compare "Spyderisk.Likelihood.Impl.Value.SemiOrdinal", where the corresponding
-- quantity is an axiom of the scale.
--
-- __One modelling convention, stated because it is a choice.__
--
-- Across /edges/, the driven sets are taken to be __nested__: the child
-- instances are ordered consistently, so a disjunctive gate drives @maximum@
-- of the per-edge counts and a conjunctive one @minimum@.  This is exact for
-- every count-determined arity (their driven sets are all-or-nothing or
-- index-aligned) and is an assumption for @ManyToOne@.  At population 1 it is
-- just @or@ and @and@.
--
-- __The 'Spyderisk.Likelihood.API.Tabular.TabularModel' instance is an
-- orphan.__  The semiring is general mathematics and the class is the
-- Spyderisk model boundary, so the instance has no home in either module.
-- Harmless here: the library is closed and always ships it, so no second,
-- conflicting instance can exist.
module Spyderisk.Likelihood.Impl.Value.SemiProb
  ( module Math.Semiring.Prob
  , gateOut
  , holdingCount
  , hyper
  , exactlyOccupied
  , exactlyFull
  ) where

import Spyderisk.Likelihood.API.Gate
import Math.Semiring.Prob
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Math.Metric

-- ---------------------------------------------------------------------------
-- How a parent's count spreads over the children

-- | The wiring, as a plain function: 'Spyderisk.Likelihood.Impl.Carrier.driven' for this
-- instance is exactly this, and it is kept separate so that
-- "Test.Infer.WiringSpec" can exercise the occupancy arithmetic without going
-- through the class.
drivenP :: Arity -> Quantifier -> Int -> Int -> Int -> Int -> P
drivenP ar q nP nC h j = P $ case ar of
    -- Child i sees parent i, for the first min(nP, nC) of each.  The holders
    -- are a uniformly random h-subset of the parents, so how many of them
    -- index a child is HYPERGEOMETRIC --- not min h nC, which would assume
    -- the holders always land on the children's side.  When nC >= nP the
    -- hypergeometric degenerates to j = h.
    OneToOne  -> hyper nP (min nP nC) h j

    -- Each child has exactly ONE parent, and a parent has nC/nP children.
    -- So the driven count is a function of h --- which is what makes this
    -- arity count-determined, unlike ManyToOne where which holders land in
    -- which block matters.  The quantifier is irrelevant: a child that sees
    -- one parent needs it whether the edge says "any" or "all".
    --
    -- When nP does not divide nC the fan-out cannot be equal and no count is
    -- exactly right; the proportional one is taken, and that rounding is a
    -- modelling approximation rather than a derivation.
    OneToMany -> ind (j == (h * nC) `div` max 1 nP)

    -- each child sees the whole parent class
    AnyAny    -> allOrNothing (case q of
                                 Existential -> h >= 1
                                 Universal   -> h >= nP)

    -- the parents tile the children: child i owns block i
    ManyToOne -> manyToOne q nP nC h j
    where
      ind b = if b then 1 else 0
      allOrNothing yes = ind (j == (if yes then nC else 0))

-- | @hyper nP m h j@ — of a uniformly random @h@-subset of @nP@ parents, the
-- probability that exactly @j@ fall in a distinguished set of @m@.
hyper :: Int -> Int -> Int -> Int -> Double
hyper nP m h j
  | tot == 0  = if j == 0 then 1 else 0
  | otherwise = ratio (chooseI m j * chooseI (nP - m) (h - j)) tot
  where tot = chooseI nP h

-- | @ManyToOne@: the @nP@ parents tile the @nC@ children in disjoint blocks of
-- @b = nP \/ nC@, child @i@ owning block @i@ — which is what the arity means
-- ("Spyderisk.Vocab.Cardinality").  Existential: a block is driven when it
-- receives at least one holder, so this is classical occupancy.  Universal:
-- when it receives all @b@ of its members.
manyToOne :: Quantifier -> Int -> Int -> Int -> Int -> Double
manyToOne q nP nC h j
  | nC <= 0 || nP <= 0 = if j == 0 then 1 else 0
  | otherwise = case q of
      Existential -> exactlyOccupied nC b h j
      Universal   -> exactlyFull     nC b h j
  where
    b = max 1 (nP `div` nC)

-- | Of @nC@ disjoint blocks of @b@, the probability that exactly @j@ receive
-- at least one of the @h@ holders --- the holders being a uniform @h@-subset.
-- Inclusion--exclusion over which of the chosen blocks stay empty.
--
-- __Computed over 'Integer'.__  This is an alternating sum, and in 'Double'
-- the terms cancel catastrophically once the blocks are more than a handful:
-- a small probability is reached by subtracting large binomial coefficients
-- from each other.  Exact integer arithmetic costs nothing at these sizes and
-- removes the question entirely; 'ratio' converts once, at the end.
exactlyOccupied :: Int -> Int -> Int -> Int -> Double
exactlyOccupied nC b h j
  | total == 0 = if j == 0 then 1 else 0
  | otherwise  = ratio (chooseI nC j * alt) total
  where
    total = chooseI (nC * b) h
    alt   = sum [ (-1) ^ i * chooseI j i * chooseI ((j - i) * b) h
                | i <- [0 .. j] ]

-- | The same, for blocks that are entirely filled.
exactlyFull :: Int -> Int -> Int -> Int -> Double
exactlyFull nC b h j
  | total == 0 = if j == 0 then 1 else 0
  | otherwise  = ratio (sum [ (-1) ^ (i - j) * chooseI i j * atLeast i
                            | i <- [j .. nC] ]) total
  where
    total     = chooseI (nC * b) h
    atLeast i = chooseI nC i * chooseI (nC * b - i * b) (h - i * b)


-- ---------------------------------------------------------------------------

instance TabularModel P where
  type MVal P = Double
  type MPop P = Int

  -- A population-N class holds a COUNT of firing instances, which is the
  -- sufficient statistic of N exchangeable Booleans.
  type MState P = Int

  -- A population-N class holds a count in {0..N}.
  frameSize n = max 1 n + 1

  -- The count frame is the full frame the population determines.
  frameApproximates = FullFrame

  -- The index IS the count, which is what makes the count frame exact.
  stateAt _ i = i

  driven = drivenP

  noFire = 0

  -- Sum over the ways the edges could drive their children, keeping the
  -- combinations that produce this child count.
  --
  -- __Only the non-zero driven-counts are enumerated.__  A product with a zero
  -- factor is zero and adds nothing to a sum, so dropping those terms is an
  -- identity, not an approximation --- but it is the difference between
  -- @(nC+1)^k@ combinations per row and, at population 1 where every 'driven'
  -- is an indicator, exactly one.  Enumerating them all made a gate of arity
  -- @k@ cost @2^(2k+1)@ where its factor is only @2^(k+1)@.
  gateRow g ks child = P $ sum
    [ product (map snd combo)
    | combo <- sequence perEdge
    , combineDriven comb nC (map fst combo) == child
    ]
    where
      specs   = edgeSpecs g
      comb    = case gateBody g of Combine c _ -> c
      nC      = max 1 (gatePop g)
      popOf s = max 1 (esParentPop s)

      -- per edge: the child-counts it can drive, with their weights, zeros
      -- omitted
      perEdge =
        [ [ (d, wt)
          | d <- [0 .. nC]
          , let wt = unP (drivenP (esMultiplicity s) (esQuantifier s)
                                  (popOf s) nC (holdingCount s (popOf s) k) d)
          , wt /= 0 ]
        | (s, k) <- zip specs ks ]

  -- N instances holding independently at rate p.
  priorRow n p k = P (binom (max 1 n) k p)

  -- The mean rate.  At N = 1 this is P(active).
  readFrame ws
    | total <= 0 || n <= 0 = 0
    | otherwise            = expect / (fromIntegral n * total)
    where
      n      = length ws - 1
      total  = sum [ v | (_, P v) <- ws ]
      expect = sum [ fromIntegral k * v | (k, P v) <- ws ]

-- | How many parent instances __hold for this edge__: the polarity is a
-- relabelling of the parent's frame, which is why
-- 'Spyderisk.Likelihood.Impl.Carrier.driven' does not take one.
holdingCount :: EdgeSpec pop -> Int -> Int -> Int
holdingCount s nP k = case esPolarity s of
  Positive -> k
  Negative -> nP - k

-- | How the per-edge driven-counts combine into the child's count, under the
-- nesting convention documented in the module header.
combineDriven :: Combinator -> Int -> [Int] -> Int
combineDriven Disjunctive _  ds = if null ds then 0  else maximum ds
combineDriven Conjunctive nC ds = if null ds then nC else minimum ds

-- | The Boolean a gate produces from its parents' Booleans, at population 1.
--
-- Kept because it is the specification the count version must agree with at
-- @N = 1@ — checked in @population\/counts-degenerate-to-bits-at-population-one@
-- — and because "Spyderisk.Likelihood.Impl.Value.SemiBool" and
-- "Spyderisk.Likelihood.Impl.Value.SemiOrdinal" read it directly.
gateOut :: Gate pop -> [Bool] -> Bool
gateOut g ps = case gateBody g of
  Combine comb specs ->
    agg comb [ contribution s v | (s, v) <- zip specs ps ]
  where
    contribution s v = case esPolarity s of
      Positive -> v
      Negative -> not v
    agg Disjunctive = or
    agg Conjunctive = and

-- | __The absolute difference.__  The one semiring here with a real metric,
-- and therefore the one where a carrier may claim a tolerance other than zero
-- and have it mean something numeric.
instance MetricSpace P where
  dist (P a) (P b) = abs (a - b)
