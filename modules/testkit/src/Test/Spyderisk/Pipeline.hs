-- | __The assembled spaces domain, and the three stages run on it.__
--
-- "Test.Spyderisk.Spaces.Domain" declares the types but registers no rules,
-- because the rule modules import it.  This module closes the loop: it takes
-- that domain graph together with the asset-property rules of
-- "Test.Spyderisk.Spaces.Rules.AssetProperty" and the threat rules of
-- "Test.Spyderisk.Spaces.Rules.ThreatRules", and builds the model everything
-- downstream uses.
--
-- @
--   test1TangibleModel     the asserted instances
--        |  applyStructuralRules
--   test1StructuralModel
--        |  the causal rules, one exhaustive pass
--   test1CausalModel
-- @
module Test.Spyderisk.Pipeline
  ( spacesDomainFull
  , test1StructuralModel
  , test1SystemModel
  , test1CausalModel
  , runPipeline
  ) where

import Data.Maybe (fromJust)

import Math.TypedGraph.Rewrite (applyRules)
import Spyderisk.Model.Domain
import Spyderisk.Model.Generate (widenToSystem, narrowToCausal)
import Spyderisk.Model.System
  (applyStructuralRules, StructuralModel, SystemModel, CausalModel)
import Spyderisk.Model.Pretty

import Test.Spyderisk.Spaces.Domain
import Test.Spyderisk.Spaces.Rules.AssetProperty (assetPropertyRules)
import Test.Spyderisk.Spaces.Rules.ThreatRules (threatCausalRules)
import Test.Spyderisk.Spaces.TangibleModel (test1TangibleModel)

-- ---------------------------------------------------------------------------
-- Full domain model (all causal rules registered)

-- | The spaces domain model with all causal rules:
-- 16 asset-property rules (Part 4) followed by 13 threat rules (Parts 5+6).
-- Assembled here to avoid circular imports between Domain, AssetProperty,
-- and ThreatRules.
spacesDomainFull :: DomainModel
spacesDomainFull = fromJust $
  mkDomainModel
    spacesStructuralDomainGraph
    spacesCausalDomainGraph
    spacesDomainConnectors
    spacesArityAnnotation
    spacesRoleAnnotation
    []   -- no structural rules
    (map getCausalRule assetPropertyRules ++ map getCausalRule threatCausalRules)

-- ---------------------------------------------------------------------------
-- Three-stage pipeline for test1

-- | 'Test.Spyderisk.Spaces.TangibleModel.test1TangibleModel' closed under the
-- domain's structural rules.
test1StructuralModel :: StructuralModel
test1StructuralModel = applyStructuralRules spacesDomainFull test1TangibleModel

-- | 'test1StructuralModel', widened onto the full domain schema and run
-- through every causal rule of the domain at every match it has, in one pass
-- --- the model 'test1CausalModel' narrows down from.
-- 'Spyderisk.Model.System.applyCausalRules' says why a single pass rather
-- than a fixpoint, and the rule order in 'spacesDomainFull' is what puts the
-- asset-property rules before the threat rules that match what they create.
--
-- Exposed alongside the narrow model because a caller that needs to see
-- structural content next to what it produced --- which asset an
-- @Entrance@-typed node is, say --- cannot reach it through
-- 'Spyderisk.Model.System.CausalModel', which by construction holds none.
test1SystemModel :: SystemModel
test1SystemModel =
  case applyRules (map getCausalRule (causalRules spacesDomainFull))
                   (widenToSystem spacesDomainFull test1StructuralModel) of
    Right result -> result
    Left  msg    -> error ("test1SystemModel: " ++ msg)

-- | 'test1SystemModel', narrowed to its causal content: threats, behaviours,
-- controls and the edges between them, and nothing structural.
test1CausalModel :: CausalModel
test1CausalModel = narrowToCausal spacesDomainFull test1SystemModel

-- ---------------------------------------------------------------------------
-- End-to-end runner (suitable for use from Main)

-- | Run all three stages on @test1@ and print each model.  Called from the
-- @spyderisk-demo@ executable.
runPipeline :: IO ()
runPipeline = do
  putStrLn "=== Spaces Domain Model (full, with rules) ==="
  putStrLn (renderPretty (ppDomainModel spacesDomainFull))
  putStrLn ""
  putStrLn "=== test1 Causal Model ==="
  putStrLn (renderPretty (ppCausalModel spacesDomainFull test1CausalModel))
