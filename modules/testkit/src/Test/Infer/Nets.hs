{-# LANGUAGE DataKinds #-}

-- | __Case studies as networks__: the translation of a case study's causal
-- model for the probability carrier and for the ordinal one, with the prior
-- the demo gives it.  Shared by the specifications that solve a case study and
-- by the benchmark, which is why it is not in a specification.
module Test.Infer.Nets
  ( causalModelOf
  , priorFor
  , priorAt
  , netOf
  , ordinalNetOf
  ) where

import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)

import Spyderisk.Model.Sort (Sort(..), Nid(..))
import Spyderisk.Model.System (CausalModel, systemNodeType)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API
import Spyderisk.Infer.Solver.Translate (toNetworkIndependent)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..), opopOf)

import Test.Spyderisk.CaseStudy
import Test.Spyderisk.DemoPipeline (groundedOf)

-- | The causal model alone, for callers that do not need the grounding.
causalModelOf :: CaseStudy -> CausalModel
causalModelOf cs = let (cm, _, _) = groundedOf cs in cm

-- | The demo's prior lookup: 0.5 where the case study is silent.
--
-- Keyed by the /domain type/, which the @'Spyderisk.Model.Sort.Domain'@ tag
-- states: a different sort from the model nodes 'netOf' hands back, and a
-- different type again from the graph's @ClassId@.
priorFor :: CaseStudy -> Nid 'Domain -> Double
priorFor cs dt =
  getProbability (fromMaybe (Probability 0.5) (Map.lookup dt (csExogenous cs)))

-- | The same lookup, per class of the causal model: every instance of a type
-- gets that type's number.
priorAt :: CaseStudy -> CausalModel -> Nid 'System -> Double
priorAt cs cm = priorFor cs . systemNodeType cm

-- | A case study, translated for the probability carrier.
netOf :: CaseStudy -> Network Double Int
netOf cs = fst (toNetworkIndependent cm cas (priorAt cs cm) g)
  where (cm, cas, g) = groundedOf cs

-- | The same model on the ordinal scale.
ordinalNetOf :: CaseStudy -> Network Olik Opop
ordinalNetOf cs = fst (toNetworkIndependent cm cas (toOlik . priorAt cs cm)
                        (Map.map opopOf g))
  where
    (cm, cas, g) = groundedOf cs
    toOlik p | p >= 0.9  = LVeryHigh
             | p >= 0.7  = LHigh
             | p >= 0.4  = LMedium
             | p >= 0.15 = LLow
             | otherwise = LNegligible

