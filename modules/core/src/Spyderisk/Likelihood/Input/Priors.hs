{-# LANGUAGE DataKinds #-}

-- | __What a modeller asserts, and how it reaches the chosen
-- implementation.__
--
-- An implementation fixes two types: the value it answers about a class
-- ('Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.Val') and the
-- population it reads
-- ('Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.Pop').  A
-- modeller states a likelihood per exogenous domain type and a count per
-- asset.  This module holds the part of the journey between them that does not
-- depend on which implementation was chosen:
--
-- @
--   'priorsByType'   one statement per domain type -> one per system class
--   'groundingOf'    a stated count per class -> the implementation\'s population
-- @
--
-- Both are parametric in the stated type.
--
-- == The input methods themselves are elsewhere
--
-- __Each likelihood type has its own input method, and so does each population
-- type__, and each lives beside the type it produces:
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.olikOfProbability' and
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.opopOf' are the ordinal family\'s.  An
-- implementation whose 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.Val'
-- is @Double@ and whose
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.Pop' is @Int@
-- has none: a modeller states those directly.
--
-- Converting between two stated scales — a probability read onto an ordinal
-- scale — is therefore a named function a caller applies, and never something
-- an input path does on its way past.
module Spyderisk.Likelihood.Input.Priors
  ( Priors
  , priorsByType
  , groundingOf
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Spyderisk.Model.Sort (Sort(..), Nid)
import Math.TypedGraph (FiberedTypedGraph)
import Spyderisk.Model.System (systemNodeType)
import Spyderisk.Likelihood.Input.Grounding (Grounding)

-- | __What the modeller asserts about an exogenous class__, at whatever value
-- type the chosen implementation reads.
--
-- A total function rather than a map, so that the default for a class the
-- modeller was silent about is the caller's policy and not this module's.
type Priors v = Nid 'System -> v

-- | __One statement per domain type, read at every instance of it.__
--
-- A modeller states a likelihood for a /type/ — "an attacker's motivation is
-- medium" — and a model may hold many classes of that type.  This is the
-- reading that gives each of them the type's statement, and gives a class
-- whose type was not mentioned the default.
--
-- \(O(\log |byType|)\) per lookup.  The stated type is whatever the chosen
-- implementation reads; nothing here converts.
-- | __Generalised beyond 'Spyderisk.Model.System.SystemModel'__: reads only
-- the model's own typing morphism, so this reads a narrow
-- 'Spyderisk.Model.System.CausalModel'
-- exactly as it reads a full one.
priorsByType
  :: FiberedTypedGraph t      -- ^ the model whose classes are being read
  -> v                       -- ^ what an unmentioned class reads as
  -> Map (Nid 'Domain) v     -- ^ what the modeller stated, per domain type
  -> Priors v
priorsByType m unstated byType n =
  Map.findWithDefault unstated (systemNodeType m n) byType

-- | __A grounding restated at the implementation's population type.__
--
-- A modeller counts in whole instances; an implementation may read counts, an
-- ordinal scale, or only whether a class is a singleton.  The function is that
-- implementation's population input method —
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.opopOf' for the ordinal scales, @id@
-- for one that reads counts.
--
-- \(O(n)\) in the number of classes stated.
groundingOf :: (Int -> p) -> Grounding Int -> Grounding p
groundingOf = Map.map
