{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}

-- | __S13: the sampled triple, propagated.__  The Java Spyderisk's algorithm,
-- as a value type.
--
-- @
--   Triple v  =  (typical, all of them fire, at least one fires)
-- @
--
-- A class carries three levels rather than one: what a typical member is at,
-- what it takes for /every/ member to fire, and what it takes for /some/
-- member to.  That is the @minOf@ \/ average \/ @maxOf@ triple the Java system
-- keeps per attribute set, read in likelihood rather than trustworthiness
-- space.
--
-- == There is no frame and no factor here
--
-- A 'Triple' is a __value__:
-- it has no domain, is never combined with another factor, and is never
-- marginalised.  It presents itself through
-- 'Spyderisk.Likelihood.API.GateEval.GateEval' rather than through the factor
-- boundary, so 'Math.Lattice' is all it needs and
-- 'Math.LocalComputation.Algorithm.Kleene.kleeneValues' drives it.
-- "Spyderisk.Likelihood.Impl.Carrier.TripleTot" is the same value reached
-- through the factor interface instead.
--
-- So it is the cheapest thing available — @O(E)@ over the whole model, no
-- treewidth anywhere — and it reaches exactly one algorithm.  Contrast
-- "Spyderisk.Likelihood.Impl.Value.Multiset", which represents a population exactly and
-- costs @C(N+4,4)@ states per class.
--
-- == Two readings of the same triple, and only one is propagated
--
-- The triple can be __computed__ from an exact population
-- ("Spyderisk.Likelihood.Impl.Value.Multiset": its minimum, its typical member and its
-- maximum), in which case it is exact.  Or it can be __propagated__, which is
-- what this module does and what the Java does.
--
-- Propagating is lossy.  At each gate
-- the child's @tAll@ and @tAny@ are __re-derived__ from its typical level and
-- its population through the spread model, rather than tracked.  Minimum and
-- maximum are a sufficient statistic for /one/ fold — \"all of them\" reads
-- the weakest member, \"at least one\" the strongest — and stop being one the
-- moment a fold's result feeds another fold, because the weakest member of two
-- different classes need not be the same instance.
--
-- == The spread model is the value type
--
-- @v@ is 'Spyderisk.Likelihood.Impl.Value.Ordinal.DeMorganLik' or
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.JavaLik', as for
-- "Spyderisk.Likelihood.Impl.Value.LevelFrame".  Which one is a modelling decision, and
-- @multiset\/THE-SPREAD-MODELS-MEASURED-AGAINST-IT@ measures both against the
-- exact reading.
module Spyderisk.Likelihood.Impl.Value.Triple
  ( Triple(..)
  , tripleOf
  , tripleFloor
  , gateEvalTriple
  ) where

import Math.Lattice
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.API.GateEval (GateEval(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics (Approximation(..))
import Spyderisk.Likelihood.Impl.Value.Ordinal

-- | A class's three levels, under whichever spread model @v@ is.
--
-- __Invariant, where the triple was built by 'tripleOf'.__
-- @tAll <= tTypical <= tAny@: \"all of them fire\" is never easier than a
-- typical member, and \"at least one fires\" never harder.  'vJoin' preserves
-- it, being pointwise on a chain.
data Triple v = Triple
  { tAll     :: v   -- ^ every member fires
  , tTypical :: v   -- ^ a typical member fires
  , tAny     :: v   -- ^ at least one member fires
  }
  deriving (Eq, Ord, Show)

-- | The triple a population of that size at that typical level has, under the
-- chosen spread model.
--
-- __This is where the loss enters__, and the only place it does: @tAll@ and
-- @tAny@ are functions of the typical level and the population, so a triple
-- carries no information the pair does not.  Propagating it is therefore the
-- Java's approximation exactly.
tripleOf :: Spread v Opop => Opop -> v -> Triple v
tripleOf k p = Triple { tAll     = allOf p k
                      , tTypical = p
                      , tAny     = anyOf p k }

-- | \"Known not to fire\", at every reading.  The floor an ascent starts from.
tripleFloor :: Bounded v => Triple v
tripleFloor = Triple minBound minBound minBound

-- | Pointwise on three chains.
--
-- __No 'Math.ValuationAlgebra.ValuationAlgebra' in sight__, which is the point: this
-- instance exists because 'Math.Lattice' has no superclass, and it
-- is what lets 'Math.LocalComputation.Algorithm.Kleene.kleeneValues' drive the model.
--
-- The floor an ascent starts from is 'tripleFloor', which is a modelling fact
-- and not a member of the class; 'Math.Lattice.Lattice' has no least element.
instance Ord v => Lattice (Triple v) where
  vJoin a b = Triple (mx tAll) (mx tTypical) (mx tAny)
    where mx f = max (f a) (f b)
  vLte a b  = tAll a <= tAll b && tTypical a <= tTypical b && tAny a <= tAny b

-- | __The gate, on values.__  The parents' triples in, the child's out.
--
-- Each edge reads the parent through its own quantifier — a universal edge
-- needs every parent instance, so it reads @tAll@; an existential edge needs
-- one, so it reads @tAny@ — then polarity inverts and the combinator folds
-- across edges.  The result is the child's /typical/ level, and its own triple
-- follows from its population through the spread model.
--
-- That last step is the Java's, and it is where composition loses: see the
-- module header.
gateEvalTriple :: (Spread v Opop, Invertible v, Bounded v, Ord v)
               => Gate Opop -> [Triple v] -> Triple v
gateEvalTriple g ts = tripleOf (gatePop g) typical
  where
    specs = edgeSpecs g
    comb  = case gateBody g of Combine c _ -> c

    typical = case zipWith edgeLevel specs ts of
      [] -> minBound
      ls -> foldr1 (case comb of
                      Conjunctive -> min
                      Disjunctive -> max) ls

    edgeLevel s t = polarise (esPolarity s) $ case esQuantifier s of
      Universal   -> tAll t
      Existential -> tAny t

    polarise Positive = id
    polarise Negative = invert

-- | The Java algorithm's gate evaluator, and the triple's own floor.
instance (Spread v Opop, Invertible v, Ord v, Bounded v)
    => GateEval (Triple v) where
  type EvVal (Triple v) = v
  type EvPop (Triple v) = Opop

  evFloor = tripleFloor

  evGate = gateEvalTriple

  evPrior = tripleOf

  evRead = tTypical

  evNoFire = minBound

  -- Retracts: the child's triple is re-derived from its typical level and its
  -- population at every gate, so a parent's spread is summarised once and read
  -- everywhere.  No tolerance against an exact reference is claimed --- the
  -- scale is a finite chain and the gap is combinatorial rather than metric.
  evApproximates = Retracts Nothing
