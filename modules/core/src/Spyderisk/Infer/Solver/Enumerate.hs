{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}

-- | __Enumeration: the model, with no carrier at all.__
--
-- Every assignment to every class, weighted by the model's own local
-- functions, summed.  The definition of what the other solvers compute
-- cleverly.
--
-- @
--   answer(a, k)  =  ⊕ { ⊗_c row(c, ω) | ω an assignment, ω(a) = k }
-- @
--
-- == What it needs, and what it does not
--
-- 'Spyderisk.Likelihood.API.Tabular.TabularModel' and 'Math.Semiring.Semiring', and
-- __nothing else__.  No 'Math.ValuationAlgebra.ValuationAlgebra', no domain, no
-- combination of factors, no marginalisation — it reads
-- 'Spyderisk.Likelihood.Impl.Carrier.gateRow' and
-- 'Spyderisk.Likelihood.Impl.Carrier.priorRow' at a full instantiation and multiplies
-- scalars.
--
-- __It is also the only algorithm here that needs a 'Math.Semiring.Semiring'
-- at all.__  Every other solver is written against
-- "Math.ValuationAlgebra" and "Math.Lattice"; the semiring survives in
-- "Math.LocalComputation.Carrier.Table" and
-- "Math.LocalComputation.Carrier.Factored", which need it to /implement/ the
-- algebra, and here, which needs it to fold rows.  See "Math.Semiring".
--
-- That is the shape of a whole family: enumeration, cutset and recursive
-- conditioning, AND\/OR search, knowledge compilation and sampling all read
-- the model's rows and never construct a carrier value.  This module is that
-- family's smallest member, and the standing evidence that the family is
-- reachable from the interfaces here.
--
-- == What it is for
--
-- A __third__ exact solver, independent of both
-- "Math.LocalComputation.Algorithm.JunctionTree" and
-- "Math.LocalComputation.Algorithm.Eliminate" — those two share the valuation algebra,
-- while this one does not use it.  So a defect in the algebra itself, which
-- the other two would agree about, shows up here.
--
-- \(O\!\left(\prod_c |\Omega_c|\right)\): exponential in the number of
-- classes by construction, so this is an oracle for small models and never
-- anything else.
module Spyderisk.Infer.Solver.Enumerate
  ( enumerateAll
  , assignmentsOf
  , weightOf
  , Enumerate
  , ModelOver(..)
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.Semiring
import Math.LocalComputation.Algorithm (Algorithm(..))
import Spyderisk.Likelihood.API.Gate (gatePop)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..), states)
import Spyderisk.Infer.Solver.Network

-- | Every assignment of a state to every class, as a map.
--
-- \(\prod_c |\Omega_c|\) of them, which is the whole cost of this module.
assignmentsOf :: forall s val. TabularModel s
              => Network val (MPop s) -> [Map ClassId (MState s)]
assignmentsOf net = go (allClasses net)
  where
    go []       = [Map.empty]
    go (c : cs) = [ Map.insert c st rest
                  | rest <- go cs, st <- states @s (popOf c) ]
    popOf c = case specOf net c of
      Input n _ -> n
      Gated g   -> gatePop g

-- | The model's weight for one complete assignment: the product of every
-- class's own row.
--
-- An exogenous class contributes its prior's row; an endogenous one its
-- gate's, read at its parents' states and its own.
weightOf :: forall s. (TabularModel s, Semiring s)
         => Network (MVal s) (MPop s) -> Map ClassId (MState s) -> s
weightOf net om = sproduct (map rowOf (allClasses net))
  where
    at c = Map.findWithDefault
             (error ("Spyderisk.Infer.Solver.Enumerate: unassigned " ++ show c)) c om

    -- 'mkNetwork' has already checked every gate's arity against its node's
    -- in-degree, so 'parentsOf' always arrives at the gate's own arity here.
    rowOf c = case specOf net c of
      Input n v -> priorRow n v (at c)
      Gated g   -> gateRow g (map at (parentsOf net c)) (at c)

-- | Every class's answer, by summing over every assignment.
--
-- The reference the other solvers are checked against; see
-- @enumerate\/agrees-with-the-junction-tree-and-with-elimination@.
--
-- The carrier is not mentioned anywhere in the signature, which is the point.
-- Give the semiring by type application: @enumerateAll \@P net@.
enumerateAll :: forall s. (TabularModel s, Semiring s, Eq (MState s))
             => Network (MVal s) (MPop s) -> Map ClassId (MVal s)
enumerateAll net = Map.fromList [ (c, answer c) | c <- allClasses net ]
  where
    oms = assignmentsOf @s net

    answer c = readFrame
      [ (st, ssum [ weightOf @s net om | om <- oms, om Map.! c == st ])
      | st <- states @s (popOf c) ]

    popOf c = case specOf net c of
      Input n _ -> n
      Gated g   -> gatePop g

-- | A network, tagged with the semiring it is to be read in.
--
-- @'MVal'@ and @'MPop'@ are not injective, so a bare
-- @'Network' ('MVal' s) ('MPop' s)@ leaves @s@ undetermined and every use has
-- to name it by type application.  Carrying it in a wrapper determines it
-- instead — which is what makes 'Enumerate' expressible as an
-- 'Math.LocalComputation.Algorithm.Algorithm' at all, since an instance signature
-- cannot pin down a variable the argument types do not mention.
newtype ModelOver s = ModelOver (Network (MVal s) (MPop s))

-- | __B1__ enumeration, as an algorithm with __no policy at all__.
--
-- @'Math.LocalComputation.Algorithm.Pol' 'Enumerate' = ()@, and that is the content
-- of the instance: there is nothing to choose.  No order, because nothing is
-- eliminated; no width, because nothing is approximated; no budget, because
-- nothing iterates.  Being able to /say/ that is why the policy is an
-- associated type rather than a record of @Maybe@s — see
-- "Math.LocalComputation.Algorithm".
--
-- Note what the class's parameter ranges over here: the __semiring__, not a
-- valuation carrier.  'Math.LocalComputation.Algorithm.Algorithm' is indexed by
-- whatever an algorithm computes over, and this family computes over scalars —
-- which is the same freedom that lets family B exist at all.
data Enumerate

instance Algorithm Enumerate where
  type Pol Enumerate   = ()
  type Ctx Enumerate s = (TabularModel s, Semiring s, Eq (MState s))
  type In  Enumerate s = ModelOver s
  type Out Enumerate s = Map ClassId (MVal s)

  runAlg :: forall s. (TabularModel s, Semiring s, Eq (MState s))
         => () -> ModelOver s -> Map ClassId (MVal s)
  runAlg _ (ModelOver net) = enumerateAll @s net
