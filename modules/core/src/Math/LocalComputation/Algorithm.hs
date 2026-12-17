{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | __Each algorithm names its own policy.__
--
-- One class, one associated type per algorithm-specific thing: the policy it
-- accepts, the constraint it needs of a carrier, what it consumes and what it
-- answers.
--
-- @
--   class 'Algorithm' a where
--     type 'Pol' a          the dials, as data      "Math.LocalComputation.Policy"
--     type 'Ctx' a v        what the carrier owes
--     type 'In'  a v        what it consumes
--     type 'Out' a v        what it answers
--     'runAlg' :: 'Pol' a -> 'In' a v -> 'Out' a v
-- @
--
-- A 'Math.LocalComputation.Policy.WidthDecomp' handed to 'Kleene' is a __type
-- error__, while 'Math.LocalComputation.Policy.WidthDecomp' itself stays
-- shared, so min-fill is written once.
--
-- == Who takes what
--
-- @
--                     decomposition   width   budget
--   'VarElim'           Width           —       —
--   'JunctionTree'      Width           —       —
--   'Hugin'             Width           —       —      DIVISIBLE carriers
--   'Lazy'              Width           —       —
--   'IdempotentArch'    Width           —       —      ABSORPTIVE carriers
--   'MiniBucket'        Width           ✓       —
--   'IJGP'              JoinGraph       ✓       ✓
--   'Kleene'            Dep             —       ✓
-- @
--
-- __'Math.LocalComputation.Policy.Width' appears in the approximate rows
-- only__: an algorithm meant to be exact has nowhere to put a width, and the
-- compiler checks it.  'IJGP' carries its inside the decomposition, because
-- there the width is what /built/ the graph rather than a bound applied to a
-- schedule over it.  A carrier may still approximate
-- independently, and
-- @eliminate\/MINI-BUCKET-AND-THE-FACTORED-CARRIER-ARE-NOT-THE-SAME-KNOB@
-- measures how the two knobs differ.
--
-- __Remark.__ 'Spyderisk.Infer.Solver.Enumerate.Enumerate' takes none of
-- these: no policy, no width, no budget.
-- 'Spyderisk.Likelihood.Impl.Carrier.Factored' is the carrier that approximates
-- independently of the algorithm.
--
-- == Calling one
--
-- Neither 'Pol' nor 'In' determines @a@, so the algorithm is named by type
-- application and the carrier follows it:
--
-- @
--   'runAlg' \@'JunctionTree' \@(Tab P) wd fs
--   'runAlg' \@'MiniBucket'   \@(Tab P) (wd, 'Math.LocalComputation.Policy.Width' 2) fs
-- @
module Math.LocalComputation.Algorithm
  ( -- * The class
    Algorithm(..)
    -- * The exact elimination family
  , VarElim
  , JunctionTree
  , Hugin
  , Lazy
  , IdempotentArch
    -- * The bounded ones
  , MiniBucket
  , IJGP
    -- * The fixpoint family
  , Kleene
  ) where

import Data.Kind (Constraint)
import Data.Map.Strict (Map)

import Math.ValuationAlgebra
import Math.LocalComputation.Algorithm.Condense (membersOf)
import Math.LocalComputation.Algorithm.Eliminate (marginalsBounded, marginalsBy)
import Math.LocalComputation.Algorithm.Hugin (huginMarginals)
import Math.LocalComputation.Algorithm.Idempotent (idempotentMarginals)
import Math.LocalComputation.Algorithm.Lazy (lazyMarginalsWith)
import Math.LocalComputation.Algorithm.JoinGraph (allMarginalsIter)
import Math.LocalComputation.Algorithm.JunctionTree (allMarginalsWith)
import Math.LocalComputation.Algorithm.Kleene (Beliefs, kleeneByComponent)
import Math.LocalComputation.Divisible (DivisibleValuation)
import Math.LocalComputation.Idempotence (IdempotentCombination)
import Math.LocalComputation.Policy

-- | An algorithm, together with the policy it accepts.
--
-- @a@ is a tag: an uninhabited type naming the algorithm, so that the four
-- associated types have something to hang from.  Nothing is ever a value of
-- it.
class Algorithm a where
  -- | The dials this algorithm exposes, as data.  @()@ for one that exposes
  -- none, which is a statement worth being able to make.
  type Pol a
  -- | What the carrier must supply.  'ValuationAlgebra' unless the algorithm
  -- needs more — 'Kleene' needs an order as well.
  type Ctx a v :: Constraint
  type Ctx a v = ValuationAlgebra v
  -- | What the algorithm consumes.
  type In a v
  -- | What it answers.
  type Out a v

  -- | Run it.
  runAlg :: forall v. Ctx a v => Pol a -> In a v -> Out a v

-- ---------------------------------------------------------------------------
-- The exact elimination family

-- | __A1__ variable elimination: "Math.LocalComputation.Algorithm.Eliminate".
--
-- Exact, and the one-query algorithm — asking it for every variable's marginal
-- costs one elimination per variable.  Kept alongside 'JunctionTree' as an
-- independent implementation of the same answer; see 'marginalsBy'.
data VarElim

instance Algorithm VarElim where
  type Pol VarElim   = WidthDecomp
  type In  VarElim v = [v]
  type Out VarElim v = Map VarId v
  runAlg = marginalsBy

-- | __A2__ junction tree: "Math.LocalComputation.Algorithm.JunctionTree".
--
-- Exact, and the default: two passes give every variable's marginal for
-- roughly the cost of one elimination.
data JunctionTree

instance Algorithm JunctionTree where
  type Pol JunctionTree   = WidthDecomp
  type In  JunctionTree v = [v]
  type Out JunctionTree v = Map VarId v
  runAlg = allMarginalsWith

-- | __A3__ the HUGIN architecture: "Math.LocalComputation.Algorithm.Hugin".
--
-- Exact, two passes, and the same marginals 'JunctionTree' gives — reached by
-- dividing a separator back out instead of recomputing a product per
-- neighbour.  __The one algorithm here that asks a carrier for more than
-- 'ValuationAlgebra'__, and the reason 'Ctx' is an associated type at all: a
-- carrier without division does not compile against it, and the message names
-- 'DivisibleValuation' at the point the constant is used.
--
-- Its policy is 'JunctionTree' 's, unchanged: the two differ in what they do
-- with a tree and not in which tree they want.
data Hugin

instance Algorithm Hugin where
  type Pol Hugin   = WidthDecomp
  type Ctx Hugin v = DivisibleValuation v
  type In  Hugin v = [v]
  type Out Hugin v = Map VarId v
  runAlg = huginMarginals

-- | __A4__ lazy propagation: "Math.LocalComputation.Algorithm.Lazy".
--
-- Exact, two passes, Shenoy--Shafer's schedule and answer — with a bag's
-- potential kept as the /set/ of factors assigned to it rather than as their
-- product, so a bag of width \(w\) need never hold \(|\Omega_w|\) cells.  It
-- asks the carrier for nothing beyond the algebra, which is what separates it
-- from 'Hugin' and 'IdempotentArch'.
--
-- Its policy is 'JunctionTree' 's, and a 'Math.LocalComputation.Policy.Binary'
-- decomposition is the shape it is usually given: the two savings are
-- independent and compose.
data Lazy

instance Algorithm Lazy where
  type Pol Lazy   = WidthDecomp
  type In  Lazy v = [v]
  type Out Lazy v = Map VarId v
  runAlg = lazyMarginalsWith

-- | __A4′__ the idempotent architecture:
-- "Math.LocalComputation.Algorithm.Idempotent".
--
-- 'Hugin' 's mirror image.  It updates a clique in place as HUGIN does and
-- reaches the same consistent tree, but sends a separator back without
-- dividing, which absorption makes safe.  So it needs
-- 'Math.LocalComputation.Idempotence.IdempotentCombination' where 'Hugin' needs
-- 'DivisibleValuation', and the carriers each accepts are complementary: the
-- ordinal ones here, @Tab P@ there.
data IdempotentArch

instance Algorithm IdempotentArch where
  type Pol IdempotentArch   = WidthDecomp
  type Ctx IdempotentArch v = IdempotentCombination v
  type In  IdempotentArch v = [v]
  type Out IdempotentArch v = Map VarId v
  runAlg = idempotentMarginals

-- ---------------------------------------------------------------------------
-- The bounded ones

-- | __A5__ mini-bucket elimination (Dechter \& Rish):
-- "Math.LocalComputation.Algorithm.Eliminate".
--
-- Its factors stay exact tables obeying V1--V5; what the width changes is
-- which of them are combined before a sum, which is to say the /schedule/.
-- Compare 'IJGP', which bounds the same buckets and keeps the partition.
data MiniBucket

instance Algorithm MiniBucket where
  type Pol MiniBucket   = (WidthDecomp, Width)
  type In  MiniBucket v = [v]
  type Out MiniBucket v = Map VarId v
  runAlg (wd, w) = marginalsBounded w wd

-- | __A6__ iterative join-graph propagation (Dechter, Kask \& Mateescu):
-- "Math.LocalComputation.Algorithm.JoinGraph".
--
-- The second approximate algorithm, and the one whose approximation is in the
-- __shape__ rather than in the schedule.  'MiniBucket' splits a bucket, sums
-- each piece and throws the partition away; this splits the same bucket, keeps
-- the partition as a graph, and iterates messages over it.
--
-- Its policy carries both knobs it has and they are independent: the i-bound
-- inside the 'Math.LocalComputation.Policy.JoinGraphDecomp' — which also
-- carries the 'Math.LocalComputation.Policy.ConnectPolicy', because /which/
-- reconnection is chosen changes the answer — and a
-- 'Math.LocalComputation.Policy.Budget' of rounds.
--
-- __The budget is not the fixpoint family's.__  'Kleene' iterates to a least
-- fixpoint and reports whether it got there; this runs its rounds and stops,
-- and has nothing to converge to on a general carrier.  Hence no
-- 'Math.Lattice.Lattice' in 'Ctx', and hence no @Either@ in 'Out'.
data IJGP

instance Algorithm IJGP where
  type Pol IJGP   = (JoinGraphDecomp, Budget)
  type In  IJGP v = [v]
  type Out IJGP v = Map VarId v
  runAlg (jgd, Budget r) = allMarginalsIter r jgd

-- ---------------------------------------------------------------------------
-- The fixpoint family

-- | __C1__ Kleene iteration over beliefs: "Math.LocalComputation.Algorithm.Kleene".
--
-- One valuation per variable, swept to a least fixpoint, one component of the
-- 'DepDecomp' at a time.  Needs a 'Math.Lattice.Lattice' as well as
-- the algebra, which is to say an idempotent semiring.
--
-- __The decomposition is the whole difference between two architectures.__
-- Under 'Math.LocalComputation.Policy.depDecomp' this is a topological sweep over
-- strongly connected components; under 'Math.LocalComputation.Policy.flatDep' — one
-- component holding everything — it is global iteration over the whole
-- model.  Same answer, same code, one policy field apart; see
-- @policy\/DECLINING-TO-CONDENSE-IS-A-POLICY@.
--
-- @In@ is the pair the iteration needs and cannot get from a factor list: what
-- defines each variable, and where every variable starts.  The floor is the
-- model's and not the lattice's, so it is not the all-'Math.Semiring.zero'
-- valuation; see "Math.LocalComputation.Algorithm.Kleene".
--
-- __Remark.__ 'Math.LocalComputation.Policy.flatDep' is the Java Spyderisk's
-- algorithm, and costs a factor of the model's depth over the topological
-- sweep; see 'Spyderisk.Infer.Solver.Solve.kleeneAll'.
--
-- @Out@ is @Left@ if the budget ran out, so a truncated run cannot be mistaken
-- for a converged one.
data Kleene

instance Algorithm Kleene where
  type Pol Kleene   = (DepDecomp, Budget)
  type Ctx Kleene v = OrderedValuationAlgebra v
  type In  Kleene v = (VarId -> [v], Beliefs v)
  type Out Kleene v = Either (Beliefs v) (Beliefs v)

  runAlg :: forall v. OrderedValuationAlgebra v
         => (DepDecomp, Budget)
         -> (VarId -> [v], Beliefs v)
         -> Either (Beliefs v) (Beliefs v)
  runAlg (dd, Budget b) (factorsOf, start) =
    kleeneByComponent b factorsOf (map membersOf (ddComponents dd)) start
