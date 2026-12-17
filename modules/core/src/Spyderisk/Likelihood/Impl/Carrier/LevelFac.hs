{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | __One level per class, with \"all fire\" and \"any fire\" recomputed at
-- every edge.__  The level-framed reading of a model, carried as a value
-- rather than as a table.
--
-- @
--   LevelFac v  =  PerClass (Lev v)
-- @
--
-- == Why a level and not a triple
--
-- 'Spyderisk.Likelihood.Impl.Value.Triple.Triple' carries three levels because
-- \"all of them fire\" and \"at least one fires\" are summarised once per
-- class and read back at every edge.  Here 'Spyderisk.Likelihood.Impl.Value.SemiOrdinal.gateGrade'
-- computes both afresh at each edge, from the parent's single level and that
-- edge's own effective population
-- ('Spyderisk.Vocab.Population.share'), so there is nothing for a class to
-- carry but the level itself.
--
-- == What it is exact against
--
-- The gate rows are 'Spyderisk.Likelihood.Impl.Value.SemiOrdinal.gateGrade' and the
-- priors are indicators, which is exactly
-- 'Spyderisk.Likelihood.Impl.Value.LevelFrame.Lvl' 's
-- 'Spyderisk.Likelihood.API.Tabular.TabularModel' instance.  So this carrier and
-- @'Math.LocalComputation.Carrier.Table.Tab' ('Spyderisk.Likelihood.Impl.Value.LevelFrame.Lvl' v)@
-- read the same model, at \(O(1)\) per class instead of \(5^k\) per factor —
-- and they agree on every class of every model whose schedule marginalises
-- after combining, which is the content of the retraction below.  Checked by
-- @levelfac\/AGREES-WITH-THE-EXACT-LEVEL-TABLE@ in "Test.Infer.PerClassSpec".
--
-- == The approximation, named
--
-- @
--   ι : LevelFac v -> Tab (Lvl v)      each class's level as an indicator
--                                      factor, each open gate as its own
--                                      indicator row over parents u {child}
--   ρ : Tab (Lvl v) -> LevelFac v      each class's own marginal, read as a
--                                      level
-- @
--
-- @ρ@ keeps every single-class marginal and discards everything else: two
-- joints agreeing on every class separately but differing in how those classes
-- are correlated retract to the same value.  That is the whole of what this
-- carrier gives up against the table.
--
-- __Where it costs nothing.__  A value with no open gate is a product of
-- independent per-class points ('Spyderisk.Likelihood.Impl.Carrier.PerClass.singleValued'),
-- and a deterministic gate applied to independent points produces a joint that
-- is again a single point — there is no correlation for @ρ@ to lose.  Every
-- result of 'Math.ValuationAlgebra.marginalise' is such a value, so a schedule
-- that marginalises after each combination never presents @ρ@ with anything it
-- can damage, and this carrier is then exact against the table rather than
-- approximate.
--
-- __Where it costs something.__  Combining two still-open gates, or reading
-- one ancestor through two edges with no intervening marginalisation, builds a
-- genuine joint over several classes; @ρ@ flattens it.  That is the one place
-- the answer can differ from the table's.
--
-- [retraction]
--     @'Math.LocalComputation.Approx.retractAt' () . 'Math.LocalComputation.Approx.include' == id@
--     on values with no open gate.  Checked exhaustively over the scale by
--     @levelfac\/THE-RETRACTION-LAW-HOLDS-ON-SINGLE-VALUED-VALUES@ in
--     "Test.Infer.PerClassSpec".
module Spyderisk.Likelihood.Impl.Carrier.LevelFac
  ( LevelFac
  , Lev(..)
  ) where

import qualified Data.Map.Strict as Map

import Math.Lattice
import Math.LocalComputation.Approx
import Math.LocalComputation.Carrier.Table (Tab, tabOne)
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.Ordinal (Opop(..), Spread, Invertible)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.GateEval (GateEval(..))
import Spyderisk.Likelihood.Impl.Carrier.PerClass
import Spyderisk.Likelihood.Impl.Carrier.Table ()
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (gateGrade)

-- | A class's level, ordered by the scale.
--
-- A wrapper rather than @v@ itself, so that 'Math.Lattice.Lattice' names the
-- scale's own order here and nothing else acquires one.
newtype Lev v = Lev { unLev :: v }
  deriving (Eq, Ord, Show)

-- | The scale is a chain, so its join is @max@.
instance Ord v => Lattice (Lev v) where
  vJoin (Lev a) (Lev b) = Lev (max a b)
  vLte  (Lev a) (Lev b) = a <= b

-- | One level per class, with the bookkeeping that makes it total.
type LevelFac v = PerClass (Lev v)

-- | The level-framed gate evaluator: every edge's contribution computed at
-- that edge's own effective population.
instance (Spread v Opop, Invertible v, Ord v, Bounded v)
    => GateEval (Lev v) where
  type EvVal (Lev v) = v
  type EvPop (Lev v) = Opop

  evFloor = Lev minBound

  evGate g ls = Lev (gateGrade g (map unLev ls))

  -- An exogenous class is AT its prior level; a population shifts a level at
  -- an edge, not at a prior.
  evPrior _ = Lev

  evRead = unLev

  evNoFire = minBound

  -- Retracts: to independent per-class levels, which is exact on every
  -- operand a marginalise-after-combine schedule builds.  See the header.
  evApproximates = Retracts Nothing

-- ---------------------------------------------------------------------------
-- The approximation, as a specification

-- | The semiring the exact reading is built over: Boolean admissibility of a
-- level, "Spyderisk.Likelihood.Impl.Value.LevelFrame".
instance Summary (PerClass (Lev v)) where
  type Sem (PerClass (Lev v)) = Lvl v
  type Budget (PerClass (Lev v)) = ()

-- | @ι@ builds the same factors "Spyderisk.Likelihood.Impl.Carrier.Table" builds
-- from the model — a class's level as its prior's indicator, an open gate as
-- its own row — so the target is the model's own exact table and not a
-- re-encoding of it.  @ρ@ reads each class's marginal back.
--
-- \(O(|d| \cdot 5^{|d|})\) for a domain of size \(|d|\): @ι@ combines
-- \(|d|\)-many factors over the joint frame and @ρ@ marginalises it once per
-- class.  This is a specification, and pays the table's cost by construction.
instance (Spread v Opop, Invertible v, Ord v, Bounded v, Enum v)
    => Approximates (PerClass (Lev v)) (Tab (Lvl v)) where
  include (PerClass vals gates)
    | null fs   = tabOne []
    | otherwise = combineAll fs
    where
      fs :: [Tab (Lvl v)]
      fs = [ priorOf a PSingleton (unLev p) | (a, p) <- Map.toList vals ]
        ++ [ gateFactor (ogParents g) c (ogGate g) | (c, g) <- Map.toList gates ]

  retractAt _ t = PerClass
    (domToMap (\a -> Lev (readAt t a PSingleton)) (vDomain t))
    Map.empty
