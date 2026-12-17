{-# LANGUAGE DataKinds #-}

-- | Concrete case studies for the lifted causal network pipeline demo.
--
-- Each 'CaseStudy' bundles a tangible model with the user-supplied inputs
-- required by the pipeline: exogenous prior probabilities (keyed by domain
-- node type) and structural population sizes (keyed by tangible model node).
module Test.Spyderisk.CaseStudy
  ( Probability(..)
  , CaseStudy(..)
  , bareCase
  , smallCase
  , populousCase
  , singletonCase
  , illustrativeCase
  , allCaseStudies
  ) where

import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)

import Spyderisk.Model.Sort (Sort(..), Nid(..))
import Spyderisk.Model.System (TangibleModel)
import Spyderisk.Model.Arity (RelationArities)
import Test.Spyderisk.Spaces.Domain
  ( occupantTWNode, fireResistanceNode, inaccessibleNode, physicalSafetyNode
  , fireSprinkersNode, physicalLockNode, emergencyExitNode
  )
import Test.Spyderisk.Spaces.TangibleModel
  ( test2TangibleModel, n2Space
  , test1TangibleModel
  , nWorld, nStreet, nVestibule, nOffice, nStrongRoom, nBarn
  , nWorldStreet, nStreetBarn, nVestibuleOffice, nOfficeWorld
  )

-- | A prior, as a case study supplies it.  Was imported from the obsolete
-- layer; defined here now that the layer is gone.
newtype Probability = Probability { getProbability :: Double }
  deriving (Eq, Ord, Show)

-- | All user-supplied inputs for one pipeline run.
data CaseStudy = CaseStudy
  { csName             :: String
  , csTangible         :: TangibleModel
  , csPopulations      :: Map (Nid 'System) Int
    -- ^ Number of real-world instances each tangible model node represents.
    --   Keyed by tangible model node; currently displayed only.
  , csNodePopulations  :: Map (Nid 'Domain) Int
    -- ^ Lifted causal network node populations keyed by domain node type.
    --   Absent entries default to 1 during translation.
  , csExogenous        :: Map (Nid 'Domain) Probability
    -- ^ Prior probabilities for exogenous nodes, keyed by domain node type.
  , csRelationArities  :: RelationArities
    -- ^ Arities asserted on individual asset-relation classes, narrowing what
    --   their domain type permits.  Empty in every case study here, so the
    --   domain decides; the field is what a system model would use to say
    --   that /these two/ assets are related one-to-one though their types
    --   allow many.
  }

-- | Bare case study: a single isolated private space.
--
-- Only the arson threat (S.F.S.1) fires, giving a 5-node Lifted Causal Network.
-- Useful as a minimal smoke test.
bareCase :: CaseStudy
bareCase = CaseStudy
  { csName            = "bare"
  , csTangible        = test2TangibleModel
  , csPopulations     = Map.fromList [(Nid n2Space, 1)]
  , csNodePopulations = Map.empty
  , csExogenous       = Map.fromList
      [ (Nid occupantTWNode,     Probability 0.3)
      , (Nid fireResistanceNode, Probability 0.3)
      , (Nid fireSprinkersNode,  Probability 0.7)
      ]
  , csRelationArities = Map.empty
  }

-- | Small case study: the full six-space test system (Test Case 1.3).
--
-- Matches the structural model in the reference pipeline
-- (Spyderisk_pipeline/base_model/structural_model.ttl): World, Street,
-- Vestibule, Office, StrongRoom, Barn, and the four entrances connecting them.
-- All eleven threat types can fire, producing the complete causal model from the
-- reference output (Spyderisk_pipeline/output/causal_model_output.ttl).
--
-- Exogenous priors represent plausible baseline values for an office building:
-- occupants are generally trustworthy (0.8), construction is fire-resistant
-- (0.7), spaces start inaccessible (0.9), and most entrances have both a
-- physical lock (0.8) and a fire escape (0.5).
smallCase :: CaseStudy
smallCase = CaseStudy
  { csName            = "small"
  , csTangible        = test1TangibleModel
    -- Per ASSET, and deliberately varied: this node stands for three
    -- offices, that one for two barns.  Generation carries these down to
    -- every class the rules create, so an office property is a population-3
    -- class and a barn property a population-2 one -- which a population
    -- stated per domain TYPE could not express.
  , csPopulations     = Map.fromList
      [ (Nid nWorld,           1), (Nid nStreet,          1), (Nid nVestibule,       1)
      , (Nid nOffice,          3), (Nid nStrongRoom,      1), (Nid nBarn,            2)
      , (Nid nWorldStreet,     1), (Nid nStreetBarn,      2), (Nid nVestibuleOffice, 3)
      , (Nid nOfficeWorld,     1)
      ]
    -- Nothing pinned: every population here is DERIVED from the per-asset
    -- counts above as the rules fire.  Contrast 'illustrativeCase', which
    -- pins one.
  , csNodePopulations = Map.empty
  , csExogenous       = Map.fromList
      [ (Nid occupantTWNode,     Probability 0.8)
      , (Nid fireResistanceNode, Probability 0.7)
      , (Nid inaccessibleNode,   Probability 0.9)
      , (Nid physicalSafetyNode, Probability 0.9)
      , (Nid fireSprinkersNode,  Probability 0.6)
      , (Nid physicalLockNode,   Probability 0.8)
      , (Nid emergencyExitNode,  Probability 0.5)
      ]
  , csRelationArities = Map.empty
  }

-- | Populous case study: 'smallCase' with the FireSprinklers control's
-- population raised from the default of 1 to 5 -- five sprinkler heads per
-- private space, rather than one system judged as a whole.
--
-- Shares 'smallCase' in every other respect: same tangible model, same
-- per-asset structural populations (three offices, two barns), same
-- exogenous priors. 'Spyderisk.Likelihood.Input.Grounding.groundingByType' applies the population to every
-- 'Test.Spyderisk.Spaces.Domain.fireSprinkersNode' class alike, so the
-- ManyToOne effect 'illustrativeCase' isolates on one space here composes
-- with the structural populations already present in the six-space model --
-- e.g. the three-office SprinklerSystem class draws on 3 x 5 = 15 sprinkler
-- heads.
populousCase :: CaseStudy
populousCase = smallCase
  { csName            = "populous"
  , csNodePopulations = Map.fromList [(Nid fireSprinkersNode, 5)]
  }

-- | __'smallCase' with every population reset to one__: the same graph, the
-- same priors, and nothing for a population to do.
--
-- The control for every population claim made about the reference model.
-- @small@ against @populous@ varies one pinned control's population and
-- reaches only @OneToOne@ edges with it; @small@ against this varies /every/
-- population at once, across all four arities, so a calculation whose answer
-- is the same on both does not read a population on this model at all.
--
-- Every arity survives the reset — an arity is derived from the /ratio/ of a
-- threat's population to its causes', and at a uniform one that ratio is
-- one, so the model degenerates to @OneToOne@ throughout.  That is the
-- point: it is the population-free reading of the same six spaces.
singletonCase :: CaseStudy
singletonCase = smallCase
  { csName        = "singletons"
  , csPopulations = Map.map (const 1) (csPopulations smallCase)
  }

-- | Illustrative case study: a single private space, numbers chosen to be legible.
--
-- Same graph as 'bareCase' (1 space → 6-node Lifted Causal Network via S.F.S.1 only), but
-- with priors and populations designed so the arithmetic illustrates the
-- ManyToOne / population effect:
--
--   P(FireSprinklers) = 0.2  (each sprinkler asset, N=5)
--   P(SprinklerSystem) = 1 − (1−0.2)^5 ≈ 0.672  (derived, ManyToOne effectiveN=5)
--   P(OccupantTW) = 0.5
--   P(FireResistance) = 0.8
--
--   P(ArsonThreat) = 0.5 × 0.8 × 0.672 ≈ 0.269
--   P(Fire) = 1 − (1 − 0.269)^1 ≈ 0.269
illustrativeCase :: CaseStudy
illustrativeCase = CaseStudy
  { csName            = "illustrative"
  , csTangible        = test2TangibleModel
  , csPopulations     = Map.fromList [(Nid n2Space, 1)]
  , csNodePopulations = Map.fromList [(Nid fireSprinkersNode, 5)]
  , csExogenous       = Map.fromList
      [ (Nid occupantTWNode,     Probability 0.5)
      , (Nid fireResistanceNode, Probability 0.8)
      , (Nid fireSprinkersNode,  Probability 0.2)
      ]
  , csRelationArities = Map.empty
  }

-- | All available case studies, keyed by name for CLI lookup.
allCaseStudies :: [(String, CaseStudy)]
allCaseStudies = map (\cs -> (csName cs, cs)) [illustrativeCase, bareCase, singletonCase, smallCase, populousCase]
