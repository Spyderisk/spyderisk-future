-- | __The sixteen asset-property rules__ of the spaces domain.
--
-- Each is the same shape: match an asset of some type, and create the
-- trustworthiness attribute, behaviour or control it carries, joined by the
-- domain's @hasProperty@ edge.  They run before the threat rules of
-- "Test.Spyderisk.Spaces.Rules.ThreatRules", which match the properties these
-- create.
--
-- Subtyping does the work of generality here: a rule written against
-- 'Test.Spyderisk.Spaces.Domain.spacesAssetNode' fires on every asset, because
-- matching is subtype-aware.
module Test.Spyderisk.Spaces.Rules.AssetProperty
  ( assetPropertyRules
  ) where

import Data.Maybe (fromJust)
import qualified Data.Set as Set

import Math.TypedGraph
import Math.Quiver (emptyQuiver, addObject, addArrow)
import Math.Preorder (trivialPreorder)
import Math.TypedGraph.Rewrite (mkRule, mkDistinctConstraints)
import Spyderisk.Model.Domain (CausalRule, mkCausalRule)
import Test.Spyderisk.Spaces.Domain

-- | Build one hasProperty causal rule.
-- LHS: a single node typed to @assetNode@.
-- RHS: adds a property node typed to @propNode@ via the domain edge @propEdge@.
mkAssetPropertyRule :: NodeId -> NodeId -> EdgeId -> CausalRule
mkAssetPropertyRule assetNode propNode propEdge = fromJust $ do
  let domTrgPQ = lhSrc (fibMap spacesDomainGraph)
      n0       = NodeId "n0"
      n1       = NodeId "n1"
      e0       = EdgeId "e0"
  lhsBase <- addObject n0 emptyQuiver
  let lhsLax = LaxQuiverHom
                 { lhSrc    = PQuiver lhsBase trivialPreorder trivialPreorder
                 , lhTrg    = domTrgPQ
                 , lhObjMap = fromList [(n0, assetNode)]
                 , lhArrMap = empty
                 }
  lhsTG   <- mkTypedGraph lhsLax spacesDomainGraph
  rhsBase <- addObject n0 emptyQuiver >>= addObject n1 >>= addArrow e0 n0 n1
  let rhsLax = LaxQuiverHom
                 { lhSrc    = PQuiver rhsBase trivialPreorder trivialPreorder
                 , lhTrg    = domTrgPQ
                 , lhObjMap = fromList [(n0, assetNode), (n1, propNode)]
                 , lhArrMap = fromList [(e0, propEdge)]
                 }
  rhsTG    <- mkTypedGraph rhsLax spacesDomainGraph
  plainEmb <- mkQuiverHom lhsBase rhsBase (fromList [(n0, n0)]) (empty :: PlainMap EdgeId EdgeId)
  emb      <- mkInjQuiverHom plainEmb
  rule <- mkRule lhsTG rhsTG emb (mkDistinctConstraints Set.empty)
  mkCausalRule spacesDomainGraph rule

-- ---------------------------------------------------------------------------
-- The 12 hasProperty causal rules

rAssetInaccessible :: CausalRule
rAssetInaccessible =
  mkAssetPropertyRule spacesAssetNode inaccessibleNode e_asset_inaccessible

rAssetAccessible :: CausalRule
rAssetAccessible =
  mkAssetPropertyRule spacesAssetNode accessibleNode e_asset_accessible

rAssetPhysSafety :: CausalRule
rAssetPhysSafety =
  mkAssetPropertyRule spacesAssetNode physicalSafetyNode e_asset_physSafety

rAssetPhysDanger :: CausalRule
rAssetPhysDanger =
  mkAssetPropertyRule spacesAssetNode physicalDangerNode e_asset_physDanger

rAssetFireResistance :: CausalRule
rAssetFireResistance =
  mkAssetPropertyRule spacesAssetNode fireResistanceNode e_asset_fireResistance

rAssetLossFireResistance :: CausalRule
rAssetLossFireResistance =
  mkAssetPropertyRule spacesAssetNode lossOfFireResistanceNode e_asset_lossFireResistance

rSpaceOccupantTW :: CausalRule
rSpaceOccupantTW =
  mkAssetPropertyRule spaceNode occupantTWNode e_space_occupantTW

rSpacePhysIntrusion :: CausalRule
rSpacePhysIntrusion =
  mkAssetPropertyRule spaceNode physicalIntrusionNode e_space_physIntrusion

rSpaceFire :: CausalRule
rSpaceFire =
  mkAssetPropertyRule spaceNode fireNode e_space_fire

rPrivateSpaceFireSprinks :: CausalRule
rPrivateSpaceFireSprinks =
  mkAssetPropertyRule privateSpaceNode fireSprinkersNode e_privateSpace_fireSprinklers

rEntrancePhysLock :: CausalRule
rEntrancePhysLock =
  mkAssetPropertyRule entranceNode physicalLockNode e_entrance_physLock

rEntranceEmergencyExit :: CausalRule
rEntranceEmergencyExit =
  mkAssetPropertyRule entranceNode emergencyExitNode e_entrance_emergencyExit

-- The criminality subsystem: LawAbiding and Criminality belong to a
-- Space, PoliceAccess and CriminalAccess to a Boundary.  These are what
-- 'Test.Spyderisk.Spaces.Rules.ThreatRules.bCSBS8Rule' and
-- 'Test.Spyderisk.Spaces.Rules.ThreatRules.sCSBSmE3Rule' cause and induce.

rSpaceLawAbiding :: CausalRule
rSpaceLawAbiding =
  mkAssetPropertyRule spaceNode lawAbidingNode e_space_lawAbiding

rSpaceCriminality :: CausalRule
rSpaceCriminality =
  mkAssetPropertyRule spaceNode criminalityNode e_space_criminality

rSpacePoliced :: CausalRule
rSpacePoliced =
  mkAssetPropertyRule spaceNode policedNode e_space_policed

rBoundaryPoliceAccess :: CausalRule
rBoundaryPoliceAccess =
  mkAssetPropertyRule boundaryNode policeAccessNode e_boundary_policeAccess

rBoundaryCriminalAccess :: CausalRule
rBoundaryCriminalAccess =
  mkAssetPropertyRule boundaryNode criminalAccessNode e_boundary_criminalAccess

-- ---------------------------------------------------------------------------

-- | All sixteen rules, in the order the pipeline applies them.
assetPropertyRules :: [CausalRule]
assetPropertyRules =
  [ rAssetInaccessible
  , rAssetAccessible
  , rAssetPhysSafety
  , rAssetPhysDanger
  , rAssetFireResistance
  , rAssetLossFireResistance
  , rSpaceOccupantTW
  , rSpacePhysIntrusion
  , rSpaceFire
  , rPrivateSpaceFireSprinks
  , rEntrancePhysLock
  , rEntranceEmergencyExit
  , rSpaceLawAbiding
  , rSpaceCriminality
  , rSpacePoliced
  , rBoundaryPoliceAccess
  , rBoundaryCriminalAccess
  ]
