{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | __One value per class, and the gates not yet applied to them.__  A total
-- valuation algebra for any carrier that keeps a single independent value per
-- class and evaluates a gate as a function of its parents' values.
--
-- == The value
--
-- @
--   PerClass w  =  ( class -> w        , class -> its gate )
--                    values known         gates not yet applied
-- @
--
-- Both halves are maps keyed by class, so a valuation names as many
-- independent classes and as many still-open gates as it likes.  That is what
-- makes 'combine' and 'marginalise' total: every shape the
-- 'Math.ValuationAlgebra.ValuationAlgebra' signature admits has a
-- representation here, and none of them is refused.
--
-- == Where the work happens
--
-- 'combine' is __pure bookkeeping__: merge the two value maps with
-- 'Math.Lattice.vJoin', merge the two gate maps.  It applies no gate and
-- computes no value.
--
-- 'marginalise' is where the model's logic runs.  It 'resolve's — applies
-- every gate whose parents are known, repeatedly, until no more can be
-- applied — and then restricts to the requested domain.  Its result therefore
-- carries __no open gates at all__: every value 'marginalise' returns is a
-- product of independent per-class values.
--
-- Splitting the two this way is what gives V1 and V2 exactly (see the laws
-- below): a merge of maps under a commutative, associative, idempotent
-- 'Math.Lattice.vJoin' is itself commutative, associative and idempotent, and
-- no gate has been applied at a point where a later operand could still raise
-- one of its parents.
--
-- == What a gate does with a parent it does not have
--
-- 'resolve' reaches a fixed point when no remaining gate has all its parents.
-- A gate still open at that point — one inside a cycle, or one whose parent
-- was marginalised away — is applied with its __missing parents at
-- 'evFloor'__: \"not known to fire\".  That is the floor a Kleene ascent
-- starts from, so a gate resolved this way agrees with the first sweep of an
-- ascent that has not yet reached it.
--
-- == The laws
--
-- [V1 labelling]
--     Holds.  @vDomain@ is the union of the two maps' keys and each gate's
--     parents, and both maps are merged by key.
--
-- [V2 commutative semigroup]
--     Holds, provided a class carries at most one gate — which
--     'Spyderisk.Infer.Solver.Network.mkNetwork' establishes, one gate per
--     endogenous class.  Under that condition the gate maps never disagree
--     where they overlap, so merging them is commutative, and merging the
--     value maps is commutative because 'Math.Lattice.vJoin' is.
--
-- [V3 projection]
--     Holds: @marginalise x@ returns exactly the classes in @x@, filling any
--     it has no value for with 'evFloor'.
--
-- [V4 transitivity of projection]
--     Holds.  @marginalise@ leaves no open gates, so re-resolving its result
--     is the identity and the second projection only restricts further.
--
-- [V5 combination--marginalisation]
--     __Holds when every gate's parents survive the projection, and not in
--     general.__  Marginalising an operand first can remove a class that one
--     of its own gates reads; that gate is then applied at 'evFloor' where
--     combining first would have supplied the parent's value.  This is the
--     one axiom this carrier gives up, and the condition above says exactly
--     where.
--
-- All five are checked in "Test.Infer.PerClassSpec".
module Spyderisk.Likelihood.Impl.Carrier.PerClass
  ( PerClass(..)
  , OpenGate(..)
  , resolve
  , singleValued
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.Lattice
import Math.ValuationAlgebra
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.API.GateEval (GateEval(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics

-- ---------------------------------------------------------------------------
-- The carrier

-- | A gate that has not been applied yet: its parents in edge order, and the
-- gate itself.  The child is the key it is filed under.
data OpenGate p = OpenGate
  { ogParents :: [ClassId]   -- ^ in edge order, which is the order 'evGate' reads
  , ogGate    :: Gate p      -- ^ the model's logic at the child
  } deriving (Eq, Show)

-- | Values known for some classes, and gates waiting on their parents.
--
-- __Invariant.__  A class appearing as a key of 'pcGates' is that gate's
-- child.  Nothing requires a gate's parents to have values, or a class with a
-- value to have no gate.
data PerClass w = PerClass
  { pcVals  :: Map ClassId w          -- ^ classes whose value is known
  , pcGates :: Map ClassId (OpenGate (EvPop w))
                                    -- ^ child -> the gate still to apply
  }

deriving instance (Eq w,   Eq   (EvPop w)) => Eq   (PerClass w)
deriving instance (Show w, Show (EvPop w)) => Show (PerClass w)

-- | Is this a __single-valued__ object — independent per-class values, with no
-- gate left to apply?
--
-- Every result of 'marginalise' is one, and a gate applied to single-valued
-- operands loses nothing that a joint over the same classes would have kept:
-- a deterministic constraint over independent points has no correlation among
-- them to discard.  So a schedule that marginalises after every combination
-- keeps this property throughout, and the projection this carrier performs is
-- exact on every operand such a schedule ever builds.
--
-- Checked by @perclass\/marginalise-is-always-single-valued@ in
-- "Test.Infer.PerClassSpec".
singleValued :: PerClass w -> Bool
singleValued = Map.null . pcGates

-- | __Apply every gate that can be applied.__  The values a valuation
-- determines, gates and all.
--
-- Each round applies every gate whose parents are /all/ known, computing them
-- from the round's own starting values, and joins the results in.  A gate that
-- fires is removed.  Rounds stop when none can fire; whatever is left is
-- applied once with its missing parents at 'evFloor'.
--
-- __Computing a whole round from one starting state is what makes this a
-- function of the valuation alone__ rather than of an order over its gates:
-- no gate in a round sees another's output.
--
-- \(O(G^2 A)\) for \(G\) gates of arity at most \(A\): a round costs
-- \(O(GA)\) map lookups and removes at least one gate, so there are at most
-- \(G\) rounds.  Every schedule in "Math.LocalComputation.Algorithm.Kleene"
-- calls this with \(G = 1\), where it is \(O(A)\).
resolve :: GateEval w => PerClass w -> Map ClassId w
resolve (PerClass vals gates) = go (Map.size gates) vals gates
  where
    go n vs gs
      | Map.null gs = vs
      | n <= (0 :: Int) || null ready = floored vs gs
      | otherwise = go (n - 1) vs' (foldr (Map.delete . fst) gs ready)
      where
        ready = [ (c, evGate (ogGate g) ts)
                | (c, g) <- Map.toList gs
                , Just ts <- [traverse (`Map.lookup` vs) (ogParents g)] ]
        vs'   = Map.unionWith vJoin vs (Map.fromListWith vJoin ready)

    -- The gates that never became ready: a parent is missing, so it reads as
    -- the floor.
    floored vs gs = Map.unionWith vJoin vs $ Map.fromListWith vJoin
      [ (c, evGate (ogGate g)
              [ Map.findWithDefault evFloor p vs | p <- ogParents g ])
      | (c, g) <- Map.toList gs ]

-- ---------------------------------------------------------------------------
-- The algebra

instance GateEval w => ValuationAlgebra (PerClass w) where
  vDomain (PerClass vals gates) =
    domain (Map.keys vals ++ concat [ c : ogParents g | (c, g) <- Map.toList gates ])

  -- Bookkeeping only.  No gate is applied, so no later operand can arrive too
  -- late to be read by one --- which is what makes this exactly associative.
  combine (PerClass v1 g1) (PerClass v2 g2) =
    PerClass (Map.unionWith vJoin v1 v2) (Map.union g1 g2)

  -- Resolve, then keep the requested classes.  A class of @x@ this valuation
  -- says nothing about comes back at the floor, so the domain is @x@ exactly.
  marginalise x v = PerClass vals Map.empty
    where
      res  = resolve v
      vals = domToMap (\a -> Map.findWithDefault evFloor a res) x

-- | Pointwise on the values, and the union of the gates.
--
-- The one shape "Math.LocalComputation.Algorithm.Kleene" joins is two beliefs
-- of the same class, where this is @'Math.Lattice.vJoin'@ on that class's
-- value.
instance GateEval w => Lattice (PerClass w) where
  vJoin (PerClass v1 g1) (PerClass v2 g2) =
    PerClass (Map.unionWith vJoin v1 v2) (Map.union g1 g2)

  vLte a b =
    and [ vLte t (Map.findWithDefault evFloor c (pcVals b))
        | (c, t) <- Map.toList (pcVals a) ]
      && Map.isSubmapOfBy (\_ _ -> True) (pcGates a) (pcGates b)

-- | 'vJoin' is the value's own join taken class by class, so it is idempotent
-- exactly when the value's is.
instance GateEval w => IdempotentValuation (PerClass w)

-- ---------------------------------------------------------------------------
-- The model boundary

instance forall w. GateEval w => LikelihoodCalculationModelSemantics (PerClass w) where
  type Val (PerClass w) = EvVal w
  type Pop (PerClass w) = EvPop w

  priorOf a k p = PerClass (Map.singleton a (evPrior k p)) Map.empty

  gateFactor ps a g = PerClass Map.empty (Map.singleton a (OpenGate ps g))

  readAt v a _ = evRead (Map.findWithDefault evFloor a (resolve v))

  vNoFire = evNoFire @w

  approximates = evApproximates @w
