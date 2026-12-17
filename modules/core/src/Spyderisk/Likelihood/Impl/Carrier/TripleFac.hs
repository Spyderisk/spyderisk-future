{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE UndecidableInstances #-}

-- | __The propagated triple, given a domain.__
-- "Spyderisk.Likelihood.Impl.Value.Triple" has no domain and is never combined with
-- another factor — that module says why. This one gives it both, so that the
-- same per-gate arithmetic can be driven by the generic
-- "Math.LocalComputation.Algorithm.Kleene" solver through
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics' instead of by the
-- bespoke sweep in 'Spyderisk.Infer.Solver.Solve.tripleAll'.
--
-- == The value
--
-- A valuation is either a single class's known triple, or a gate still
-- collecting its parents':
--
-- @
--   Prior a t           class a's whole answer is the triple t
--   GateF ps a g m       a's gate g, its parents ps in edge order, and
--                        whichever parents' triples are known so far
-- @
--
-- == Why 'combine' need only handle one shape
--
-- 'Math.LocalComputation.Algorithm.Kleene.kleeneStep' recomputes a class @a@ as
-- @marginalise [a] (combineAll (phi : known))@, where @phi@ is @a@'s own
-- factor and each element of @known@ is some other class's /current/,
-- already single-class belief. When @phi@ is a 'GateF' every element of
-- @known@ names one of its own parents, so the only shape 'combine' is ever
-- asked for is folding a parent's current belief into its child's
-- still-open gate — never two multi-class factors, and never two
-- single-class ones. Every other shape is refused rather than guessed at.
--
-- == The law this module exists to state
--
-- For a gate @g@ on parents @ps@ (in edge order) and child @a@, and current
-- parent beliefs @ts@ read off in that same order,
--
-- @
--   marginalise (domain [a])
--     (foldl' combine (gateFactor ps a g) [ Prior p t | (p, t) <- zip ps ts ])
--     == Prior a ('Spyderisk.Likelihood.Impl.Value.Triple.gateEvalTriple' g ts)
-- @
--
-- holds __by construction__: 'combine' only ever inserts a parent's triple
-- under its own class, and 'marginalise' on a complete 'GateF' reads the
-- parents back in @ps@'s order — the order they arrived in does not matter,
-- only where they are filed. So running this carrier through
-- 'Math.LocalComputation.Algorithm.Kleene.kleeneStep' performs, sweep for
-- sweep, the same update 'Spyderisk.Infer.Solver.Solve.tripleAll' performs by
-- calling 'Spyderisk.Likelihood.Impl.Value.Triple.gateEvalTriple' directly —
-- checked, not merely argued, by
-- @triplefac\/AGREES-WITH-THE-OLD-JAVA-ALGORITHM@ in "Test.Infer.TripleFacSpec".
--
-- == What is deliberately not here
--
-- Combining two factors that both still carry more than one class — the
-- shape a junction tree with wider cliques would need — has no definition
-- here and is refused loudly. Nothing in the Kleene schedule needs it: this
-- carrier exists to reproduce one particular schedule exactly, not to be a
-- general-purpose one.
module Spyderisk.Likelihood.Impl.Carrier.TripleFac
  ( TripleFac(..)
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.Lattice
import Math.ValuationAlgebra
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Opop, Spread, Invertible)
import Spyderisk.Likelihood.Impl.Value.Triple
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics

-- | See the module header.
data TripleFac v
  = Prior ClassId (Triple v)
  | GateF [ClassId] ClassId (Gate Opop) (Map ClassId (Triple v))
  deriving (Eq, Show)

instance (Spread v Opop, Invertible v, Ord v, Bounded v)
    => ValuationAlgebra (TripleFac v) where
  vDomain (Prior a _)      = domain [a]
  vDomain (GateF ps a _ _) = domain (ps ++ [a])

  combine (GateF ps a g m) (Prior p t) | p `elem` ps =
    GateF ps a g (Map.insert p t m)
  combine (Prior p t) (GateF ps a g m) | p `elem` ps =
    GateF ps a g (Map.insert p t m)
  combine f g' = error $
    "Spyderisk.Likelihood.Impl.Carrier.TripleFac.combine: unsupported shape ("
      ++ show (vDomain f) ++ ", " ++ show (vDomain g') ++ ") --- only a gate "
      ++ "factor combined with the current belief of one of its own parents "
      ++ "is implemented; see the module header."

  marginalise x (Prior a t) | x == domain [a] = Prior a t
  marginalise x (GateF ps a g m)
    | x == domain [a], Just ts <- traverse (`Map.lookup` m) ps =
        Prior a (gateEvalTriple g ts)
  marginalise x v = error $
    "Spyderisk.Likelihood.Impl.Carrier.TripleFac.marginalise: " ++ show x
      ++ " on " ++ show (vDomain v) ++ " --- only marginalising a complete "
      ++ "gate factor down to its own child is implemented; see the module "
      ++ "header."

-- | Pointwise on 'Triple' 's own order, the one shape
-- 'Math.LocalComputation.Algorithm.Kleene.kleeneStep' ever joins: two
-- single-class beliefs of the same class.
instance Ord v => Lattice (TripleFac v) where
  vJoin (Prior a t) (Prior a' t') | a == a' = Prior a (vJoin t t')
  vJoin _ _ = error
    "Spyderisk.Likelihood.Impl.Carrier.TripleFac.vJoin: only two single-class \
    \beliefs of the same class are supported."

  vLte (Prior a t) (Prior a' t') | a == a' = vLte t t'
  vLte _ _ = error
    "Spyderisk.Likelihood.Impl.Carrier.TripleFac.vLte: only two single-class \
    \beliefs of the same class are supported."

-- | 'vJoin' is pointwise 'max' on 'Triple' 's three chains, which is
-- idempotent — the same fact 'Spyderisk.Likelihood.Impl.Value.Triple.Triple' 's own use
-- under 'Math.LocalComputation.Algorithm.Kleene.kleeneValues' already relies on.
instance Ord v => IdempotentValuation (TripleFac v)

instance (Spread v Opop, Invertible v, Ord v, Bounded v)
    => LikelihoodCalculationModelSemantics (TripleFac v) where
  type Val (TripleFac v) = v
  type Pop (TripleFac v) = Opop

  priorOf a k p = Prior a (tripleOf k p)

  gateFactor ps a g = GateF ps a g Map.empty

  readAt (Prior a' t) a _ | a == a' = tTypical t
  readAt v a _ = error $
    "Spyderisk.Likelihood.Impl.Carrier.TripleFac.readAt: " ++ show a
      ++ " is not the class of the single-class belief " ++ show (vDomain v)

  vNoFire = minBound

  -- | Retracts — the child's triple is re-derived from its typical level and
  -- population at every gate, exactly as "Spyderisk.Likelihood.Impl.Value.Triple"
  -- documents — and no tolerance against the /exact/ reference has been
  -- measured for this carrier. What is claimed, and checked exactly, is
  -- agreement with 'Spyderisk.Infer.Solver.Solve.tripleAll'; see the module
  -- header.
  approximates = Retracts Nothing
