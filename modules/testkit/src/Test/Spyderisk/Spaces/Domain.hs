{-# LANGUAGE DataKinds #-}

-- | __The spaces domain__: the worked example the pipeline tests run on.
--
-- It declares seven asset types, three relation types, the trustworthiness
-- attributes and behaviours they carry, three controls, three control
-- strategies, and eleven threats.  The causal rules over it are in
-- "Test.Spyderisk.Spaces.Rules.AssetProperty" and
-- "Test.Spyderisk.Spaces.Rules.ThreatRules"; "Test.Spyderisk.Pipeline"
-- assembles the whole domain model, and "Test.Spyderisk.Spaces.TangibleModel"
-- supplies an instance model to run it on.
--
-- == Naming
--
-- Every identifier here is a name in the domain graph, not a Haskell value
-- with behaviour.  Nodes are @\<thing\>Node@ and carry their Spyderisk
-- identifier as a @spaces:@-prefixed string; edges are
-- @e_\<source\>_\<relation\>_\<target\>@.
--
-- == The asset hierarchy
--
-- @
--   Asset
--    ├── Space
--    │    ├── PublicSpace ── World
--    │    └── PrivateSpace
--    └── Boundary ── Entrance
-- @
--
-- and on relations, @from@ and @to@ are both subtypes of @with@ — which is
-- what "Test.Spyderisk.ArrowSubtypingSpec" exercises.
--
-- == The eleven threats
--
-- Named by their Spyderisk codes.  What each one does is its wiring:
--
-- @
--   S.P.SBPS.3    induces PhysicalIntrusion    roles: inside, door, outside
--   S.F.S.1       induces Fire                 roles: space
--   S.F.SBS.0     induces Fire                 roles: outside, boundary, inside
--   E.D.BnS.0     induces PhysicalDanger       roles: boundary, space
--   E.D.SPES.6    induces PhysicalDanger       roles: inside, door, outside
--   S.D.nBPS.0    induces PhysicalDanger       roles: space, boundary
--   B.IS.BnUS.8   induces Accessible           roles: boundary, publicSpace
--   S.IS.BPSoB.8  induces Accessible           roles: space, boundary
--   S.E.pBPS.9    (no induced behaviour)       roles: space
--   B.C.SBS.8     induces CriminalAccess       roles: outside, door, inside
--   S.C.SBSmE.3   induces Criminality          roles: outside, door, inside,
--                                                     EXIT (non-unique)
-- @
--
-- @E.D.SPES.6@ is the only threat with a @triggeredBy@ edge, so it is the only
-- source of a negative causal edge in this domain.  It is also the only one
-- whose door is __oriented__: its two relations are @from@ and
-- @to@, where every other three-role threat asks for @with@ in both places.
--
-- @S.C.SBSmE.3@ is the only threat with three unique roles /and/ a fold, and
-- the criminality subsystem it belongs to is inherently
-- __cyclic__: criminal control in one space causes a threat that establishes
-- it in the next.
module Test.Spyderisk.Spaces.Domain
  ( -- * Asset type nodes
    spacesAssetNode, spaceNode, publicSpaceNode, worldNode
  , privateSpaceNode, boundaryNode, entranceNode
    -- * Asset relation type nodes
  , withRelTypeNode, fromRelTypeNode, toRelTypeNode
    -- * TW attribute nodes
  , inaccessibleNode, physicalSafetyNode, fireResistanceNode, occupantTWNode
  , lawAbidingNode, policeAccessNode
    -- * Asset behaviour nodes
  , accessibleNode, physicalDangerNode, lossOfFireResistanceNode
  , physicalIntrusionNode, fireNode
  , criminalityNode, criminalAccessNode
    -- * Asset control nodes
  , physicalLockNode, emergencyExitNode, fireSprinkersNode, policedNode
    -- * Threat nodes
  , sPSBPS3Node, sFS1Node, sFSBS0Node, eDbnS0Node, eDSPES6Node
  , sDnBPS0Node, bISBnUS8Node, sISBPSoB8Node, sEpBPS9Node
  , bCSBS8Node, sCSBSmE3Node
    -- * Control strategy nodes
  , lockedDoorCSNode, sprinklerSystemCSNode, fireEscapeCSNode
  , policedInsideCSNode, policedOutsideCSNode
    -- * Asset relation edges
  , e_with_src, e_with_tgt
  , e_from_src, e_from_tgt, e_to_src, e_to_tgt
    -- * Undermines edges
  , e_accessible_undermines_inaccessible, e_physDanger_undermines_physSafety
  , e_lossFireRes_undermines_fireRes, e_physIntrusion_undermines_occupantTW
  , e_criminality_undermines_lawAbiding
  , e_criminalAccess_undermines_policeAccess
    -- * Has-property edges
  , e_asset_inaccessible, e_asset_accessible, e_asset_physSafety
  , e_asset_physDanger, e_asset_fireResistance, e_asset_lossFireResistance
  , e_space_occupantTW, e_space_physIntrusion, e_space_fire
  , e_privateSpace_fireSprinklers, e_entrance_physLock, e_entrance_emergencyExit
  , e_space_lawAbiding, e_space_criminality, e_space_policed
  , e_boundary_policeAccess, e_boundary_criminalAccess
    -- * Induces edges
  , e_sPSBPS3_induces_physIntrusion, e_sFS1_induces_fire, e_sFSBS0_induces_fire
  , e_eDbnS0_induces_physDanger, e_eDSPES6_induces_physDanger
  , e_sDnBPS0_induces_physDanger, e_bISBnUS8_induces_accessible
  , e_sISBPSoB8_induces_accessible, e_sISBPSoB8_induces_exitAccessible
  , e_bCSBS8_induces_criminalAccess, e_sCSBSmE3_induces_criminality
    -- * Triggered-by edges
  , e_eDSPES6_triggeredBy_lockedDoor
    -- * Has-control edges
  , e_lockedDoor_hasControl_physLock, e_sprinklerSystem_hasControl_sprinklers
  , e_fireEscape_hasControl_emergExit
  , e_policedInside_hasControl_policed, e_policedOutside_hasControl_policed
    -- * Caused-by edges
  , e_sPSBPS3_causedBy_occupantTW, e_sPSBPS3_causedBy_inaccessible
  , e_sPSBPS3_causedBy_lockedDoor
  , e_sFS1_causedBy_occupantTW, e_sFS1_causedBy_fireRes
  , e_sFS1_causedBy_sprinklerSystem
  , e_sFSBS0_causedBy_fire, e_sFSBS0_causedBy_fireRes_inside
  , e_sFSBS0_causedBy_fireRes_boundary
  , e_eDbnS0_causedBy_fire
  , e_eDSPES6_causedBy_insideFire, e_eDSPES6_causedBy_fireEscape
  , e_sDnBPS0_causedBy_fire, e_sDnBPS0_causedBy_physDanger
  , e_bISBnUS8_causedBy_fireEscape
  , e_sISBPSoB8_causedBy_inaccessible, e_sISBPSoB8_causedBy_fireEscape
  , e_bCSBS8_causedBy_accessible
  , e_sCSBSmE3_causedBy_criminality, e_sCSBSmE3_causedBy_accessible
  , e_bCSBS8_causedBy_policedOutside, e_bCSBS8_causedBy_policedInside
  , e_sCSBSmE3_causedBy_criminalAccess
    -- * Involves edges
  , e_sPSBPS3_involves_inside, e_sPSBPS3_involves_door, e_sPSBPS3_involves_outside
  , e_sFS1_involves_space
  , e_sFSBS0_involves_outside, e_sFSBS0_involves_boundary, e_sFSBS0_involves_inside
  , e_eDbnS0_involves_boundary, e_eDbnS0_involves_space
  , e_eDSPES6_involves_inside, e_eDSPES6_involves_door, e_eDSPES6_involves_outside
  , e_sDnBPS0_involves_space, e_sDnBPS0_involves_boundary
  , e_bISBnUS8_involves_boundary, e_bISBnUS8_involves_publicSpace
  , e_sISBPSoB8_involves_space, e_sISBPSoB8_involves_boundary, e_sISBPSoB8_involves_exit
  , e_sEpBPS9_involves_space
  , e_bCSBS8_involves_outside, e_bCSBS8_involves_door, e_bCSBS8_involves_inside
  , e_sCSBSmE3_involves_outside, e_sCSBSmE3_involves_door
  , e_sCSBSmE3_involves_inside, e_sCSBSmE3_involves_exit
    -- * Domain model components
  , spacesDomainGraph
  , spacesStructuralDomainGraph
  , spacesCausalDomainGraph
  , spacesDomainConnectors
  , spacesIsaPreorder
  , spacesArrowIsaPreorder
  , spacesArityAnnotation
  , spacesRoleAnnotation
    -- * Assembled domain model (rules added in Parts 4 & 5)
  , spacesDomain
  ) where

import Control.Monad (foldM)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Maybe (fromJust)

import Math.TypedGraph
import Math.TypedGraph.Union (Connector(..), ConnectorEnd(..))
import Math.Quiver (emptyQuiver, addObject, addArrow)
import Math.Preorder (Preorder, unsafeDAG, toPreorder, trivialPreorder)
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Spyderisk.Model.Core
import Spyderisk.Model.Domain

-- =========================================================================
-- § 3.1  Domain node IDs
-- =========================================================================

-- Asset type nodes (7)
-- | The root asset type; every other asset type is below it.
spacesAssetNode :: NodeId
spacesAssetNode = NodeId "spaces:Asset"

-- | A region occupants can be in.
spaceNode :: NodeId
spaceNode = NodeId "spaces:Space"

-- | A space anyone may enter.
publicSpaceNode :: NodeId
publicSpaceNode = NodeId "spaces:PublicSpace"

-- | The outermost public space.
worldNode :: NodeId
worldNode = NodeId "spaces:World"

-- | A space entry to which is controlled.
privateSpaceNode :: NodeId
privateSpaceNode = NodeId "spaces:PrivateSpace"

-- | What separates two spaces.
boundaryNode :: NodeId
boundaryNode = NodeId "spaces:Boundary"

-- | A boundary that can be passed through.
entranceNode :: NodeId
entranceNode = NodeId "spaces:Entrance"

-- Asset relation type nodes (3)
-- | A boundary is /with/ a space: the general adjacency relation, and the supertype of the other two.
withRelTypeNode :: NodeId
withRelTypeNode = NodeId "spaces:with"

-- | An entrance leads /from/ the space outside it.  A subtype of 'withRelTypeNode'.
fromRelTypeNode :: NodeId
fromRelTypeNode = NodeId "spaces:from"

-- | An entrance leads /to/ the space inside it.  A subtype of 'withRelTypeNode'.
toRelTypeNode :: NodeId
toRelTypeNode = NodeId "spaces:to"

-- TW attribute nodes (4)
-- | The asset cannot be reached.  Undermined by 'accessibleNode'.
inaccessibleNode :: NodeId
inaccessibleNode = NodeId "spaces:Inaccessible"

-- | The asset is physically safe.  Undermined by 'physicalDangerNode'.
physicalSafetyNode :: NodeId
physicalSafetyNode = NodeId "spaces:PhysicalSafety"

-- | The asset resists fire.  Undermined by 'lossOfFireResistanceNode'.
fireResistanceNode :: NodeId
fireResistanceNode = NodeId "spaces:FireResistance"

-- | The space's occupants behave as assumed.  Undermined by 'physicalIntrusionNode'.
occupantTWNode :: NodeId
occupantTWNode = NodeId "spaces:OccupantTW"

-- | The occupants of a Space are subject to the law.  Undermined by
-- 'criminalityNode'.
lawAbidingNode :: NodeId
lawAbidingNode = NodeId "spaces:LawAbiding"

-- | Law enforcers control the Boundary and can rapidly deploy across it.
-- Undermined by 'criminalAccessNode'.
policeAccessNode :: NodeId
policeAccessNode = NodeId "spaces:PoliceAccess"

-- Asset behaviour nodes (5)
-- | The asset can be reached.
accessibleNode :: NodeId
accessibleNode = NodeId "spaces:Accessible"

-- | The asset is physically dangerous to be at.
physicalDangerNode :: NodeId
physicalDangerNode = NodeId "spaces:PhysicalDanger"

-- | The asset has stopped resisting fire.
lossOfFireResistanceNode :: NodeId
lossOfFireResistanceNode = NodeId "spaces:LossOfFireResistance"

-- | Someone is in the space who should not be.
physicalIntrusionNode :: NodeId
physicalIntrusionNode = NodeId "spaces:PhysicalIntrusion"

-- | The asset is on fire.
fireNode :: NodeId
fireNode = NodeId "spaces:Fire"

-- | Law enforcement has broken down, leaving criminals in control of the
-- Space.
criminalityNode :: NodeId
criminalityNode = NodeId "spaces:Criminality"

-- | Criminals can use the Boundary for their own purposes, including
-- obstructing law enforcers who would use it.  A normal operational
-- effect related to 'accessibleNode', which is why 'bCSBS8Node' induces it.
criminalAccessNode :: NodeId
criminalAccessNode = NodeId "spaces:CriminalAccess"

-- Asset control nodes (3)
-- | A lock on an entrance.  The control behind 'lockedDoorCSNode'.
physicalLockNode :: NodeId
physicalLockNode = NodeId "spaces:PhysicalLock"

-- | An emergency exit on an entrance.  The control behind 'fireEscapeCSNode'.
emergencyExitNode :: NodeId
emergencyExitNode = NodeId "spaces:EmergencyExit"

-- | Sprinklers in a private space.  The control behind 'sprinklerSystemCSNode'.
fireSprinkersNode :: NodeId
fireSprinkersNode = NodeId "spaces:FireSprinkers"

-- | A continuous police presence in a space.  The control behind
-- 'policedInsideCSNode' and 'policedOutsideCSNode'.
policedNode :: NodeId
policedNode = NodeId "spaces:Policed"

-- Threat nodes (9)
-- | Threat @S.P.SBPS.3@ — induces 'physicalIntrusionNode'; roles @inside@, @door@, @outside@.
sPSBPS3Node :: NodeId
sPSBPS3Node = NodeId "spaces:S.P.SBPS.3"

-- | Threat @S.F.S.1@ — induces 'fireNode'; role @space@.
sFS1Node :: NodeId
sFS1Node = NodeId "spaces:S.F.S.1"

-- | Threat @S.F.SBS.0@ — induces 'fireNode' across a boundary; roles @outside@, @boundary@, @inside@.
sFSBS0Node :: NodeId
sFSBS0Node = NodeId "spaces:S.F.SBS.0"

-- | Threat @E.D.BnS.0@ — induces 'physicalDangerNode' at a boundary; roles @boundary@, @space@.
eDbnS0Node :: NodeId
eDbnS0Node = NodeId "spaces:E.D.BnS.0"

-- | Threat @E.D.SPES.6@ — induces 'physicalDangerNode'; roles @inside@, @door@, @outside@.  The only threat with a @triggeredBy@ edge, and so the only source of a negative causal edge here.
eDSPES6Node :: NodeId
eDSPES6Node = NodeId "spaces:E.D.SPES.6"

-- | Threat @S.D.nBPS.0@ — induces 'physicalDangerNode' in a space; roles @space@, @boundary@.
sDnBPS0Node :: NodeId
sDnBPS0Node = NodeId "spaces:S.D.nBPS.0"

-- | Threat @B.IS.BnUS.8@ — induces 'accessibleNode' on a boundary; roles @boundary@, @publicSpace@.
bISBnUS8Node :: NodeId
bISBnUS8Node = NodeId "spaces:B.IS.BnUS.8"

-- | Threat @B.C.SBS.8@ — criminals can use a boundary to pass between
-- spaces.  Induces 'criminalAccessNode' at the boundary; roles @outside@,
-- @door@, @inside@, all unique and all joined by @with@.
bCSBS8Node :: NodeId
bCSBS8Node = NodeId "spaces:B.C.SBS.8"

-- | Threat @S.C.SBSmE.3@ — criminal control spreads into a space through one
-- of its boundaries.  Induces 'criminalityNode' on the inside
-- space; roles @outside@, @door@, @inside@ (unique) and @exit@ (__non-unique__,
-- every Entrance of the inside space).  The domain's only threat with three
-- unique roles /and/ a fold.
sCSBSmE3Node :: NodeId
sCSBSmE3Node = NodeId "spaces:S.C.SBSmE.3"

-- | Threat @S.IS.BPSoB.8@ — induces 'accessibleNode' on a space; roles @space@, @boundary@.
sISBPSoB8Node :: NodeId
sISBPSoB8Node = NodeId "spaces:S.IS.BPSoB.8"

-- | Threat @S.E.pBPS.9@ — role @space@; induces no behaviour in this domain.
sEpBPS9Node :: NodeId
sEpBPS9Node = NodeId "spaces:S.E.pBPS.9"

-- Control strategy nodes (3)
-- | Control strategy: the door is locked.  Realised by 'physicalLockNode'.
lockedDoorCSNode :: NodeId
lockedDoorCSNode = NodeId "spaces:LockedDoor"

-- | Control strategy: sprinklers are installed.  Realised by 'fireSprinkersNode'.
sprinklerSystemCSNode :: NodeId
sprinklerSystemCSNode = NodeId "spaces:SprinklerSystem"

-- | Control strategy: a fire escape exists.  Realised by 'emergencyExitNode'.
fireEscapeCSNode :: NodeId
fireEscapeCSNode = NodeId "spaces:FireEscape"

-- | Control strategy: the space a criminal comes from is policed.  Realised by
-- 'policedNode'; blocks @B.C.SBS.8@.
policedOutsideCSNode :: NodeId
policedOutsideCSNode = NodeId "spaces:PolicedOutside"

-- | Control strategy: the space a criminal goes into is policed.  Realised by
-- 'policedNode'; blocks @B.C.SBS.8@.
policedInsideCSNode :: NodeId
policedInsideCSNode = NodeId "spaces:PolicedInside"

-- =========================================================================
-- § 3.2  Domain edge IDs
-- =========================================================================

-- Asset relation src/tgt
-- | The source endpoint of the @with@ relation type.
e_with_src :: EdgeId
e_with_src = EdgeId "with:src"

-- | The target endpoint of the @with@ relation type.
e_with_tgt :: EdgeId
e_with_tgt = EdgeId "with:tgt"

-- | The source endpoint of the @from@ relation type.
e_from_src :: EdgeId
e_from_src = EdgeId "from:src"

-- | The target endpoint of the @from@ relation type.
e_from_tgt :: EdgeId
e_from_tgt = EdgeId "from:tgt"

-- | The source endpoint of the @to@ relation type.
e_to_src :: EdgeId
e_to_src = EdgeId "to:src"

-- | The target endpoint of the @to@ relation type.
e_to_tgt :: EdgeId
e_to_tgt = EdgeId "to:tgt"

-- Undermines (assetBehaviourNode → assetTWAttributeNode)
-- | @Accessible@ undermines @Inaccessible@.
e_accessible_undermines_inaccessible :: EdgeId
e_accessible_undermines_inaccessible = EdgeId "undermines:accessible-inaccessible"

-- | @PhysicalDanger@ undermines @PhysicalSafety@.
e_physDanger_undermines_physSafety :: EdgeId
e_physDanger_undermines_physSafety = EdgeId "undermines:physDanger-physSafety"

-- | @LossOfFireResistance@ undermines @FireResistance@.
e_lossFireRes_undermines_fireRes :: EdgeId
e_lossFireRes_undermines_fireRes = EdgeId "undermines:lossFireRes-fireRes"

-- | @PhysicalIntrusion@ undermines @OccupantTW@.
e_physIntrusion_undermines_occupantTW :: EdgeId
e_physIntrusion_undermines_occupantTW = EdgeId "undermines:physIntrusion-occupantTW"

-- | @Criminality@ undermines @LawAbiding@.
e_criminality_undermines_lawAbiding :: EdgeId
e_criminality_undermines_lawAbiding = EdgeId "undermines:criminality-lawAbiding"

-- | @CriminalAccess@ undermines @PoliceAccess@.
e_criminalAccess_undermines_policeAccess :: EdgeId
e_criminalAccess_undermines_policeAccess =
  EdgeId "undermines:criminalAccess-policeAccess"

-- Has-property from spacesAssetNode (6)
-- | An @Asset@ has the property @Inaccessible@.
e_asset_inaccessible :: EdgeId
e_asset_inaccessible = EdgeId "hasProp:asset-inaccessible"

-- | An @Asset@ has the property @Accessible@.
e_asset_accessible :: EdgeId
e_asset_accessible = EdgeId "hasProp:asset-accessible"

-- | An @Asset@ has the property @PhysicalSafety@.
e_asset_physSafety :: EdgeId
e_asset_physSafety = EdgeId "hasProp:asset-physSafety"

-- | An @Asset@ has the property @PhysicalDanger@.
e_asset_physDanger :: EdgeId
e_asset_physDanger = EdgeId "hasProp:asset-physDanger"

-- | An @Asset@ has the property @FireResistance@.
e_asset_fireResistance :: EdgeId
e_asset_fireResistance = EdgeId "hasProp:asset-fireRes"

-- | An @Asset@ has the property @LossOfFireResistance@.
e_asset_lossFireResistance :: EdgeId
e_asset_lossFireResistance = EdgeId "hasProp:asset-lossFireRes"

-- Has-property from spaceNode (3)
-- | An @Space@ has the property @OccupantTW@.
e_space_occupantTW :: EdgeId
e_space_occupantTW = EdgeId "hasProp:space-occupantTW"

-- | An @Space@ has the property @PhysicalIntrusion@.
e_space_physIntrusion :: EdgeId
e_space_physIntrusion = EdgeId "hasProp:space-physIntrusion"

-- | An @Space@ has the property @Fire@.
e_space_fire :: EdgeId
e_space_fire = EdgeId "hasProp:space-fire"

-- Has-property from privateSpaceNode (1) and entranceNode (2)
-- | An @PrivateSpace@ has the property @FireSprinkers@.
e_privateSpace_fireSprinklers :: EdgeId
e_privateSpace_fireSprinklers = EdgeId "hasProp:privateSpace-fireSprinklers"

-- | An @Entrance@ has the property @PhysicalLock@.
e_entrance_physLock :: EdgeId
e_entrance_physLock = EdgeId "hasProp:entrance-physLock"

-- | An @Entrance@ has the property @EmergencyExit@.
e_entrance_emergencyExit :: EdgeId
e_entrance_emergencyExit = EdgeId "hasProp:entrance-emergExit"

-- Induces (threatNode → assetBehaviourNode)
-- | Threat @S.P.SBPS.3@ induces @PhysicalIntrusion@.
e_sPSBPS3_induces_physIntrusion :: EdgeId
e_sPSBPS3_induces_physIntrusion = EdgeId "induces:SBPS3-physIntrusion"

-- | Threat @S.F.S.1@ induces @Fire@.
e_sFS1_induces_fire :: EdgeId
e_sFS1_induces_fire = EdgeId "induces:FS1-fire"

-- | Threat @S.F.SBS.0@ induces @Fire@.
e_sFSBS0_induces_fire :: EdgeId
e_sFSBS0_induces_fire = EdgeId "induces:FSBS0-fire"

-- | Threat @E.D.BnS.0@ induces @PhysicalDanger@.
e_eDbnS0_induces_physDanger :: EdgeId
e_eDbnS0_induces_physDanger = EdgeId "induces:BnS0-physDanger"

-- | Threat @E.D.SPES.6@ induces @PhysicalDanger@.
e_eDSPES6_induces_physDanger :: EdgeId
e_eDSPES6_induces_physDanger = EdgeId "induces:SPES6-physDanger"

-- | Threat @S.D.nBPS.0@ induces @PhysicalDanger@.
e_sDnBPS0_induces_physDanger :: EdgeId
e_sDnBPS0_induces_physDanger = EdgeId "induces:nBPS0-physDanger"

-- | Threat @B.IS.BnUS.8@ induces @Accessible@.
e_bISBnUS8_induces_accessible :: EdgeId
e_bISBnUS8_induces_accessible = EdgeId "induces:BnUS8-accessible"

-- | Threat @S.IS.BPSoB.8@ induces @Accessible@.
e_sISBPSoB8_induces_accessible :: EdgeId
e_sISBPSoB8_induces_accessible = EdgeId "induces:BPSoB8-accessible"

-- | Threat @S.IS.BPSoB.8@ induces Accessible on each exit.
e_sISBPSoB8_induces_exitAccessible :: EdgeId
e_sISBPSoB8_induces_exitAccessible = EdgeId "induces:BPSoB8-exitAccessible"

-- Triggered-by (threatNode → controlStrategyNode)
-- | Control strategy @LockedDoor@ blocks threat @E.D.SPES.6@ — the domain's one negative causal edge.
e_eDSPES6_triggeredBy_lockedDoor :: EdgeId
e_eDSPES6_triggeredBy_lockedDoor = EdgeId "triggeredBy:SPES6-lockedDoor"

-- Has-control (controlStrategyNode → assetControlNode)
-- | Control strategy @LockedDoor@ is realised by the control @PhysicalLock@.
e_lockedDoor_hasControl_physLock :: EdgeId
e_lockedDoor_hasControl_physLock = EdgeId "hasControl:lockedDoor-physLock"

-- | Control strategy @SprinklerSystem@ is realised by the control @FireSprinkers@.
e_sprinklerSystem_hasControl_sprinklers :: EdgeId
e_sprinklerSystem_hasControl_sprinklers = EdgeId "hasControl:sprinklerSystem-sprinklers"

-- | Control strategy @FireEscape@ is realised by the control @EmergencyExit@.
e_fireEscape_hasControl_emergExit :: EdgeId
e_fireEscape_hasControl_emergExit = EdgeId "hasControl:fireEscape-emergExit"

-- | Control strategy @PolicedOutside@ is realised by the control @Policed@.
e_policedOutside_hasControl_policed :: EdgeId
e_policedOutside_hasControl_policed = EdgeId "hasControl:policedOutside-policed"

-- | Control strategy @PolicedInside@ is realised by the control @Policed@.
e_policedInside_hasControl_policed :: EdgeId
e_policedInside_hasControl_policed = EdgeId "hasControl:policedInside-policed"

-- Caused-by (threatNode → threatCauseNode)
-- | Threat @S.P.SBPS.3@ is caused by @OccupantTW@.
e_sPSBPS3_causedBy_occupantTW :: EdgeId
e_sPSBPS3_causedBy_occupantTW = EdgeId "causedBy:SBPS3-occupantTW"

-- | Threat @S.P.SBPS.3@ is caused by @Inaccessible@.
e_sPSBPS3_causedBy_inaccessible :: EdgeId
e_sPSBPS3_causedBy_inaccessible = EdgeId "causedBy:SBPS3-inaccessible"

-- | Threat @S.P.SBPS.3@ is caused by @LockedDoor@.
e_sPSBPS3_causedBy_lockedDoor :: EdgeId
e_sPSBPS3_causedBy_lockedDoor = EdgeId "causedBy:SBPS3-lockedDoor"

-- | Threat @S.F.S.1@ is caused by @OccupantTW@.
e_sFS1_causedBy_occupantTW :: EdgeId
e_sFS1_causedBy_occupantTW = EdgeId "causedBy:FS1-occupantTW"

-- | Threat @S.F.S.1@ is caused by @FireResistance@.
e_sFS1_causedBy_fireRes :: EdgeId
e_sFS1_causedBy_fireRes = EdgeId "causedBy:FS1-fireRes"

-- | Threat @S.F.S.1@ is caused by @SprinklerSystem@.
e_sFS1_causedBy_sprinklerSystem :: EdgeId
e_sFS1_causedBy_sprinklerSystem = EdgeId "causedBy:FS1-sprinklerSystem"

-- | Threat @S.F.SBS.0@ is caused by @Fire@.
e_sFSBS0_causedBy_fire :: EdgeId
e_sFSBS0_causedBy_fire = EdgeId "causedBy:FSBS0-fire"

-- | Threat @S.F.SBS.0@ is caused by @FireResistance inside@.
e_sFSBS0_causedBy_fireRes_inside :: EdgeId
e_sFSBS0_causedBy_fireRes_inside = EdgeId "causedBy:FSBS0-fireRes-inside"

-- | Threat @S.F.SBS.0@ is caused by @FireResistance Boundary@.
e_sFSBS0_causedBy_fireRes_boundary :: EdgeId
e_sFSBS0_causedBy_fireRes_boundary = EdgeId "causedBy:FSBS0-fireRes-boundary"

-- | Threat @E.D.BnS.0@ is caused by @Fire@.
e_eDbnS0_causedBy_fire :: EdgeId
e_eDbnS0_causedBy_fire = EdgeId "causedBy:BnS0-fire"

-- | Threat @E.D.SPES.6@ is caused by @Fire@.
e_eDSPES6_causedBy_insideFire :: EdgeId
e_eDSPES6_causedBy_insideFire = EdgeId "causedBy:SPES6-fire"

-- | Threat @E.D.SPES.6@ is caused by @FireEscape@.
e_eDSPES6_causedBy_fireEscape :: EdgeId
e_eDSPES6_causedBy_fireEscape = EdgeId "causedBy:SPES6-fireEscape"

-- | Threat @S.D.nBPS.0@ is caused by @Fire@.
e_sDnBPS0_causedBy_fire :: EdgeId
e_sDnBPS0_causedBy_fire = EdgeId "causedBy:nBPS0-fire"

-- | Threat @S.D.nBPS.0@ is caused by @PhysicalDanger@.
e_sDnBPS0_causedBy_physDanger :: EdgeId
e_sDnBPS0_causedBy_physDanger = EdgeId "causedBy:nBPS0-physDanger"

-- | Threat @B.IS.BnUS.8@ is caused by @FireEscape@.
e_bISBnUS8_causedBy_fireEscape :: EdgeId
e_bISBnUS8_causedBy_fireEscape = EdgeId "causedBy:BnUS8-fireEscape"

-- | Threat @S.IS.BPSoB.8@ is caused by @Inaccessible@.
e_sISBPSoB8_causedBy_inaccessible :: EdgeId
e_sISBPSoB8_causedBy_inaccessible = EdgeId "causedBy:BPSoB8-inaccessible"

-- | Threat @S.IS.BPSoB.8@ is caused by @FireEscape@.
e_sISBPSoB8_causedBy_fireEscape :: EdgeId
e_sISBPSoB8_causedBy_fireEscape = EdgeId "causedBy:BPSoB8-fireEscape"

-- Involves (threatNode → assetTypeNode)
-- | Threat @S.P.SBPS.3@ involves an asset in the role @inside@.
e_sPSBPS3_involves_inside :: EdgeId
e_sPSBPS3_involves_inside = EdgeId "involves:SBPS3-inside"

-- | Threat @S.P.SBPS.3@ involves an asset in the role @door@.
e_sPSBPS3_involves_door :: EdgeId
e_sPSBPS3_involves_door = EdgeId "involves:SBPS3-door"

-- | Threat @S.P.SBPS.3@ involves an asset in the role @outside@.
e_sPSBPS3_involves_outside :: EdgeId
e_sPSBPS3_involves_outside = EdgeId "involves:SBPS3-outside"

-- | Threat @S.F.S.1@ involves an asset in the role @space@.
e_sFS1_involves_space :: EdgeId
e_sFS1_involves_space = EdgeId "involves:FS1-space"

-- | Threat @S.F.SBS.0@ involves an asset in the role @outside@.
e_sFSBS0_involves_outside :: EdgeId
e_sFSBS0_involves_outside = EdgeId "involves:FSBS0-outside"

-- | Threat @S.F.SBS.0@ involves an asset in the role @boundary@.
e_sFSBS0_involves_boundary :: EdgeId
e_sFSBS0_involves_boundary = EdgeId "involves:FSBS0-boundary"

-- | Threat @S.F.SBS.0@ involves an asset in the role @inside@.
e_sFSBS0_involves_inside :: EdgeId
e_sFSBS0_involves_inside = EdgeId "involves:FSBS0-inside"

-- | Threat @E.D.BnS.0@ involves an asset in the role @boundary@.
e_eDbnS0_involves_boundary :: EdgeId
e_eDbnS0_involves_boundary = EdgeId "involves:BnS0-boundary"

-- | Threat @E.D.BnS.0@ involves an asset in the role @adjacent_space@.
e_eDbnS0_involves_space :: EdgeId
e_eDbnS0_involves_space = EdgeId "involves:BnS0-adjacent_space"

-- | Threat @E.D.SPES.6@ involves an asset in the role @inside@.
e_eDSPES6_involves_inside :: EdgeId
e_eDSPES6_involves_inside = EdgeId "involves:SPES6-inside"

-- | Threat @E.D.SPES.6@ involves an asset in the role @door@.
e_eDSPES6_involves_door :: EdgeId
e_eDSPES6_involves_door = EdgeId "involves:SPES6-door"

-- | Threat @E.D.SPES.6@ involves an asset in the role @outside@.
e_eDSPES6_involves_outside :: EdgeId
e_eDSPES6_involves_outside = EdgeId "involves:SPES6-outside"

-- | Threat @S.D.nBPS.0@ involves an asset in the role @space@.
e_sDnBPS0_involves_space :: EdgeId
e_sDnBPS0_involves_space = EdgeId "involves:nBPS0-space"

-- | Threat @S.D.nBPS.0@ involves an asset in the role @boundary@.
e_sDnBPS0_involves_boundary :: EdgeId
e_sDnBPS0_involves_boundary = EdgeId "involves:nBPS0-boundary"

-- | Threat @B.IS.BnUS.8@ involves an asset in the role @boundary@.
e_bISBnUS8_involves_boundary :: EdgeId
e_bISBnUS8_involves_boundary = EdgeId "involves:BnUS8-boundary"

-- | Threat @B.IS.BnUS.8@ involves an asset in the role @public_space@.
e_bISBnUS8_involves_publicSpace :: EdgeId
e_bISBnUS8_involves_publicSpace = EdgeId "involves:BnUS8-public_space"

-- | Threat @S.IS.BPSoB.8@ involves an asset in the role @private_space@.
e_sISBPSoB8_involves_space :: EdgeId
e_sISBPSoB8_involves_space = EdgeId "involves:BPSoB8-private_space"

-- | Threat @S.IS.BPSoB.8@ involves an asset in the role @door@.
e_sISBPSoB8_involves_boundary :: EdgeId
e_sISBPSoB8_involves_boundary = EdgeId "involves:BPSoB8-door"

-- | Threat @S.IS.BPSoB.8@ involves an asset in the role @exit@, folded.
e_sISBPSoB8_involves_exit :: EdgeId
e_sISBPSoB8_involves_exit = EdgeId "involves:BPSoB8-exit"

-- | Threat @S.E.pBPS.9@ involves an asset in the role @space@.
e_sEpBPS9_involves_space :: EdgeId
e_sEpBPS9_involves_space = EdgeId "involves:pBPS9-space"

-- Has-property for the criminality subsystem.  LawAbiding and Criminality are
-- properties of a Space; PoliceAccess and CriminalAccess of a Boundary.

-- | A @Space@ has the property @LawAbiding@.
e_space_lawAbiding :: EdgeId
e_space_lawAbiding = EdgeId "hasProp:space-lawAbiding"

-- | A @Space@ has the property @Criminality@.
e_space_criminality :: EdgeId
e_space_criminality = EdgeId "hasProp:space-criminality"

-- | A @Space@ has the control @Policed@.
e_space_policed :: EdgeId
e_space_policed = EdgeId "hasProp:space-policed"

-- | A @Boundary@ has the property @PoliceAccess@.
e_boundary_policeAccess :: EdgeId
e_boundary_policeAccess = EdgeId "hasProp:boundary-policeAccess"

-- | A @Boundary@ has the property @CriminalAccess@.
e_boundary_criminalAccess :: EdgeId
e_boundary_criminalAccess = EdgeId "hasProp:boundary-criminalAccess"

-- | Threat @B.C.SBS.8@ induces @CriminalAccess@ at the door.
e_bCSBS8_induces_criminalAccess :: EdgeId
e_bCSBS8_induces_criminalAccess = EdgeId "induces:BCSBS8-criminalAccess"

-- | Threat @S.C.SBSmE.3@ induces @Criminality@ in the inside space.
e_sCSBSmE3_induces_criminality :: EdgeId
e_sCSBSmE3_induces_criminality = EdgeId "induces:SBSmE3-criminality"

-- | Threat @B.C.SBS.8@ is caused by the door being @Accessible@.
e_bCSBS8_causedBy_accessible :: EdgeId
e_bCSBS8_causedBy_accessible = EdgeId "causedBy:BCSBS8-accessible"

-- | Threat @S.C.SBSmE.3@ is caused by @Criminality@ in the outside space.
e_sCSBSmE3_causedBy_criminality :: EdgeId
e_sCSBSmE3_causedBy_criminality = EdgeId "causedBy:SBSmE3-criminality"

-- | Threat @S.C.SBSmE.3@ is caused by the door being @Accessible@.
e_sCSBSmE3_causedBy_accessible :: EdgeId
e_sCSBSmE3_causedBy_accessible = EdgeId "causedBy:SBSmE3-accessible"

-- | Threat @S.C.SBSmE.3@ is caused by @CriminalAccess@ at __every__ Exit —
-- the folded role.
e_sCSBSmE3_causedBy_criminalAccess :: EdgeId
e_sCSBSmE3_causedBy_criminalAccess = EdgeId "causedBy:SBSmE3-criminalAccess"

-- | Threat @B.C.SBS.8@ is blocked by @PolicedOutside@.
e_bCSBS8_causedBy_policedOutside :: EdgeId
e_bCSBS8_causedBy_policedOutside = EdgeId "causedBy:BCSBS8-policedOutside"

-- | Threat @B.C.SBS.8@ is blocked by @PolicedInside@.
e_bCSBS8_causedBy_policedInside :: EdgeId
e_bCSBS8_causedBy_policedInside = EdgeId "causedBy:BCSBS8-policedInside"

-- | Threat @B.C.SBS.8@ involves an asset in the role @outside@.
e_bCSBS8_involves_outside :: EdgeId
e_bCSBS8_involves_outside = EdgeId "involves:BCSBS8-outside"

-- | Threat @B.C.SBS.8@ involves an asset in the role @door@.
e_bCSBS8_involves_door :: EdgeId
e_bCSBS8_involves_door = EdgeId "involves:BCSBS8-door"

-- | Threat @B.C.SBS.8@ involves an asset in the role @inside@.
e_bCSBS8_involves_inside :: EdgeId
e_bCSBS8_involves_inside = EdgeId "involves:BCSBS8-inside"

-- | Threat @S.C.SBSmE.3@ involves an asset in the role @outside@.
e_sCSBSmE3_involves_outside :: EdgeId
e_sCSBSmE3_involves_outside = EdgeId "involves:SBSmE3-outside"

-- | Threat @S.C.SBSmE.3@ involves an asset in the role @door@.
e_sCSBSmE3_involves_door :: EdgeId
e_sCSBSmE3_involves_door = EdgeId "involves:SBSmE3-door"

-- | Threat @S.C.SBSmE.3@ involves an asset in the role @inside@.
e_sCSBSmE3_involves_inside :: EdgeId
e_sCSBSmE3_involves_inside = EdgeId "involves:SBSmE3-inside"

-- | Threat @S.C.SBSmE.3@ involves an asset in the __non-unique__ role @exit@:
-- every Entrance of the inside space.
e_sCSBSmE3_involves_exit :: EdgeId
e_sCSBSmE3_involves_exit = EdgeId "involves:SBSmE3-exit"

-- =========================================================================
-- § 3.3  Domain graph construction
-- =========================================================================

-- All domain nodes with their schema kinds.
allDomainNodes :: [(NodeId, Nid 'Core)]
allDomainNodes =
  -- asset type nodes → assetTypeNode
  [ (spacesAssetNode,  assetTypeNode)
  , (spaceNode,        assetTypeNode)
  , (publicSpaceNode,  assetTypeNode)
  , (worldNode,        assetTypeNode)
  , (privateSpaceNode, assetTypeNode)
  , (boundaryNode,     assetTypeNode)
  , (entranceNode,     assetTypeNode)
  -- asset relation type nodes → assetRelationTypeNode
  , (withRelTypeNode,  assetRelationTypeNode)
  , (fromRelTypeNode,  assetRelationTypeNode)
  , (toRelTypeNode,    assetRelationTypeNode)
  -- TW attribute nodes → assetTWAttributeNode
  , (inaccessibleNode,   assetTWAttributeNode)
  , (physicalSafetyNode, assetTWAttributeNode)
  , (fireResistanceNode, assetTWAttributeNode)
  , (occupantTWNode,     assetTWAttributeNode)
  , (lawAbidingNode,     assetTWAttributeNode)
  , (policeAccessNode,   assetTWAttributeNode)
  -- asset behaviour nodes → assetBehaviourNode
  , (accessibleNode,           assetBehaviourNode)
  , (physicalDangerNode,       assetBehaviourNode)
  , (lossOfFireResistanceNode, assetBehaviourNode)
  , (physicalIntrusionNode,    assetBehaviourNode)
  , (fireNode,                 assetBehaviourNode)
  , (criminalityNode,           assetBehaviourNode)
  , (criminalAccessNode,        assetBehaviourNode)
  -- asset control nodes → assetControlNode
  , (physicalLockNode,  assetControlNode)
  , (emergencyExitNode, assetControlNode)
  , (fireSprinkersNode, assetControlNode)
  , (policedNode,       assetControlNode)
  -- threat nodes → threatNode
  , (sPSBPS3Node,   threatNode)
  , (sFS1Node,      threatNode)
  , (sFSBS0Node,    threatNode)
  , (eDbnS0Node,    threatNode)
  , (eDSPES6Node,   threatNode)
  , (sDnBPS0Node,   threatNode)
  , (bISBnUS8Node,  threatNode)
  , (sISBPSoB8Node, threatNode)
  , (sEpBPS9Node,   threatNode)
  , (bCSBS8Node,     threatNode)
  , (sCSBSmE3Node,   threatNode)
  -- control strategy nodes → controlStrategyNode
  , (lockedDoorCSNode,      controlStrategyNode)
  , (sprinklerSystemCSNode, controlStrategyNode)
  , (fireEscapeCSNode,      controlStrategyNode)
  , (policedOutsideCSNode,  controlStrategyNode)
  , (policedInsideCSNode,   controlStrategyNode)
  ]

-- All domain edges: (edgeId, srcDomainNode, tgtDomainNode, schemaEdgeKind).
-- The lax typing condition (srcType ≤ schemaEdge.src, tgtType ≤ schemaEdge.tgt)
-- is checked by isValidLaxHom inside mkDomainModel.
allDomainEdges :: [(EdgeId, NodeId, NodeId, Eid 'Core)]
allDomainEdges =
  -- asset relation src/tgt
  [ (e_with_src, withRelTypeNode, boundaryNode, assetRelationSrcEdge)
  , (e_with_tgt, withRelTypeNode, spaceNode,    assetRelationTrgEdge)
  -- `from` and `to` are kinds of `with`: an Entrance is `from` the
  -- space outside it and `to` the space inside.
  , (e_from_src, fromRelTypeNode, entranceNode, assetRelationSrcEdge)
  , (e_from_tgt, fromRelTypeNode, spaceNode,    assetRelationTrgEdge)
  , (e_to_src,   toRelTypeNode,   entranceNode, assetRelationSrcEdge)
  , (e_to_tgt,   toRelTypeNode,   spaceNode,    assetRelationTrgEdge)
  -- undermines
  , (e_accessible_undermines_inaccessible,  accessibleNode,           inaccessibleNode,   underminesEdge)
  , (e_physDanger_undermines_physSafety,    physicalDangerNode,       physicalSafetyNode, underminesEdge)
  , (e_lossFireRes_undermines_fireRes,      lossOfFireResistanceNode, fireResistanceNode, underminesEdge)
  , (e_physIntrusion_undermines_occupantTW, physicalIntrusionNode,    occupantTWNode,     underminesEdge)
  , (e_criminality_undermines_lawAbiding,   criminalityNode,          lawAbidingNode,     underminesEdge)
  , (e_criminalAccess_undermines_policeAccess, criminalAccessNode,    policeAccessNode,   underminesEdge)
  -- has-property from spacesAssetNode
  , (e_asset_inaccessible,       spacesAssetNode, inaccessibleNode,          hasPropertyEdge)
  , (e_asset_accessible,         spacesAssetNode, accessibleNode,            hasPropertyEdge)
  , (e_asset_physSafety,         spacesAssetNode, physicalSafetyNode,        hasPropertyEdge)
  , (e_asset_physDanger,         spacesAssetNode, physicalDangerNode,        hasPropertyEdge)
  , (e_asset_fireResistance,     spacesAssetNode, fireResistanceNode,        hasPropertyEdge)
  , (e_asset_lossFireResistance, spacesAssetNode, lossOfFireResistanceNode,  hasPropertyEdge)
  -- has-property from spaceNode
  , (e_space_occupantTW,    spaceNode, occupantTWNode,        hasPropertyEdge)
  , (e_space_physIntrusion, spaceNode, physicalIntrusionNode, hasPropertyEdge)
  , (e_space_fire,          spaceNode, fireNode,              hasPropertyEdge)
  , (e_space_lawAbiding,    spaceNode, lawAbidingNode,        hasPropertyEdge)
  , (e_space_criminality,   spaceNode, criminalityNode,       hasPropertyEdge)
  , (e_space_policed,       spaceNode, policedNode,           hasPropertyEdge)
  -- has-property from boundaryNode (the criminality subsystem)
  , (e_boundary_policeAccess,   boundaryNode, policeAccessNode,   hasPropertyEdge)
  , (e_boundary_criminalAccess, boundaryNode, criminalAccessNode, hasPropertyEdge)
  -- has-property from privateSpaceNode and entranceNode
  , (e_privateSpace_fireSprinklers, privateSpaceNode, fireSprinkersNode, hasPropertyEdge)
  , (e_entrance_physLock,           entranceNode,     physicalLockNode,  hasPropertyEdge)
  , (e_entrance_emergencyExit,      entranceNode,     emergencyExitNode, hasPropertyEdge)
  -- induces
  , (e_sPSBPS3_induces_physIntrusion, sPSBPS3Node,   physicalIntrusionNode, inducesEdge)
  , (e_sFS1_induces_fire,             sFS1Node,      fireNode,              inducesEdge)
  , (e_sFSBS0_induces_fire,           sFSBS0Node,    fireNode,              inducesEdge)
  , (e_eDbnS0_induces_physDanger,     eDbnS0Node,    physicalDangerNode,    inducesEdge)
  , (e_eDSPES6_induces_physDanger,    eDSPES6Node,   physicalDangerNode,    inducesEdge)
  , (e_sDnBPS0_induces_physDanger,    sDnBPS0Node,   physicalDangerNode,    inducesEdge)
  , (e_bISBnUS8_induces_accessible,   bISBnUS8Node,  accessibleNode,        inducesEdge)
  , (e_sISBPSoB8_induces_accessible,  sISBPSoB8Node, accessibleNode,        inducesEdge)
  , (e_sISBPSoB8_induces_exitAccessible, sISBPSoB8Node, accessibleNode,     inducesEdge)
  , (e_bCSBS8_induces_criminalAccess, bCSBS8Node,    criminalAccessNode,    inducesEdge)
  , (e_sCSBSmE3_induces_criminality,  sCSBSmE3Node,  criminalityNode,       inducesEdge)
  -- triggered-by
  , (e_eDSPES6_triggeredBy_lockedDoor, eDSPES6Node, lockedDoorCSNode, triggeredByEdge)
  -- has-control
  , (e_lockedDoor_hasControl_physLock,        lockedDoorCSNode,      physicalLockNode,  hasControlEdge)
  , (e_sprinklerSystem_hasControl_sprinklers, sprinklerSystemCSNode, fireSprinkersNode, hasControlEdge)
  , (e_fireEscape_hasControl_emergExit,       fireEscapeCSNode,      emergencyExitNode, hasControlEdge)
  , (e_policedOutside_hasControl_policed,     policedOutsideCSNode,  policedNode,       hasControlEdge)
  , (e_policedInside_hasControl_policed,      policedInsideCSNode,   policedNode,       hasControlEdge)
  -- caused-by: S.P.SBPS.3
  , (e_sPSBPS3_causedBy_occupantTW,   sPSBPS3Node, occupantTWNode,   causedByEdge)
  , (e_sPSBPS3_causedBy_inaccessible, sPSBPS3Node, inaccessibleNode, causedByEdge)
  , (e_sPSBPS3_causedBy_lockedDoor,   sPSBPS3Node, lockedDoorCSNode, causedByEdge)
  -- caused-by: S.F.S.1
  , (e_sFS1_causedBy_occupantTW,      sFS1Node, occupantTWNode,        causedByEdge)
  , (e_sFS1_causedBy_fireRes,         sFS1Node, fireResistanceNode,    causedByEdge)
  , (e_sFS1_causedBy_sprinklerSystem, sFS1Node, sprinklerSystemCSNode, causedByEdge)
  -- caused-by: S.F.SBS.0 (two distinct edges to fireResistanceNode: inside vs boundary)
  , (e_sFSBS0_causedBy_fire,             sFSBS0Node, fireNode,           causedByEdge)
  , (e_sFSBS0_causedBy_fireRes_inside,   sFSBS0Node, fireResistanceNode, causedByEdge)
  , (e_sFSBS0_causedBy_fireRes_boundary, sFSBS0Node, fireResistanceNode, causedByEdge)
  -- caused-by: E.D.BnS.0
  , (e_eDbnS0_causedBy_fire, eDbnS0Node, fireNode, causedByEdge)
  -- caused-by: E.D.SPES.6
  , (e_eDSPES6_causedBy_insideFire, eDSPES6Node, fireNode,         causedByEdge)
  , (e_eDSPES6_causedBy_fireEscape, eDSPES6Node, fireEscapeCSNode, causedByEdge)
  -- caused-by: S.D.nBPS.0
  , (e_sDnBPS0_causedBy_fire,       sDnBPS0Node, fireNode,           causedByEdge)
  , (e_sDnBPS0_causedBy_physDanger, sDnBPS0Node, physicalDangerNode, causedByEdge)
  -- caused-by: B.IS.BnUS.8
  , (e_bISBnUS8_causedBy_fireEscape, bISBnUS8Node, fireEscapeCSNode, causedByEdge)
  -- caused-by: S.IS.BPSoB.8
  , (e_sISBPSoB8_causedBy_inaccessible, sISBPSoB8Node, inaccessibleNode, causedByEdge)
  , (e_sISBPSoB8_causedBy_fireEscape,   sISBPSoB8Node, fireEscapeCSNode, causedByEdge)
  -- caused-by: B.C.SBS.8 and S.C.SBSmE.3
  , (e_bCSBS8_causedBy_accessible,        bCSBS8Node,   accessibleNode,     causedByEdge)
  , (e_sCSBSmE3_causedBy_criminality,     sCSBSmE3Node, criminalityNode,    causedByEdge)
  , (e_sCSBSmE3_causedBy_accessible,      sCSBSmE3Node, accessibleNode,     causedByEdge)
  , (e_sCSBSmE3_causedBy_criminalAccess,  sCSBSmE3Node, criminalAccessNode, causedByEdge)
  , (e_bCSBS8_causedBy_policedOutside,    bCSBS8Node,   policedOutsideCSNode, causedByEdge)
  , (e_bCSBS8_causedBy_policedInside,     bCSBS8Node,   policedInsideCSNode,  causedByEdge)
  -- involves: S.P.SBPS.3
  , (e_sPSBPS3_involves_inside,  sPSBPS3Node, privateSpaceNode, involvesEdge)
  , (e_sPSBPS3_involves_door,    sPSBPS3Node, boundaryNode,     involvesEdge)
  , (e_sPSBPS3_involves_outside, sPSBPS3Node, spaceNode,        involvesEdge)
  -- involves: S.F.S.1
  , (e_sFS1_involves_space, sFS1Node, spaceNode, involvesEdge)
  -- involves: S.F.SBS.0 (two distinct edges to spaceNode: outside vs inside)
  , (e_sFSBS0_involves_outside,  sFSBS0Node, spaceNode,    involvesEdge)
  , (e_sFSBS0_involves_boundary, sFSBS0Node, boundaryNode, involvesEdge)
  , (e_sFSBS0_involves_inside,   sFSBS0Node, spaceNode,    involvesEdge)
  -- involves: E.D.BnS.0
  , (e_eDbnS0_involves_boundary, eDbnS0Node, boundaryNode, involvesEdge)
  , (e_eDbnS0_involves_space,    eDbnS0Node, spaceNode,    involvesEdge)
  -- involves: E.D.SPES.6
  , (e_eDSPES6_involves_inside,  eDSPES6Node, privateSpaceNode, involvesEdge)
  , (e_eDSPES6_involves_door,    eDSPES6Node, entranceNode,     involvesEdge)
  , (e_eDSPES6_involves_outside, eDSPES6Node, spaceNode,        involvesEdge)
  -- involves: S.D.nBPS.0
  , (e_sDnBPS0_involves_space,    sDnBPS0Node, privateSpaceNode, involvesEdge)
  , (e_sDnBPS0_involves_boundary, sDnBPS0Node, boundaryNode,     involvesEdge)
  -- involves: B.IS.BnUS.8
  , (e_bISBnUS8_involves_boundary,    bISBnUS8Node, boundaryNode,    involvesEdge)
  , (e_bISBnUS8_involves_publicSpace, bISBnUS8Node, publicSpaceNode, involvesEdge)
  -- involves: S.IS.BPSoB.8
  , (e_sISBPSoB8_involves_space,    sISBPSoB8Node, privateSpaceNode, involvesEdge)
  , (e_sISBPSoB8_involves_boundary, sISBPSoB8Node, boundaryNode,     involvesEdge)
  , (e_sISBPSoB8_involves_exit,     sISBPSoB8Node, boundaryNode,     involvesEdge)
  -- involves: S.E.pBPS.9
  , (e_sEpBPS9_involves_space, sEpBPS9Node, privateSpaceNode, involvesEdge)
  -- involves: B.C.SBS.8 and S.C.SBSmE.3
  , (e_bCSBS8_involves_outside,   bCSBS8Node,   spaceNode,    involvesEdge)
  , (e_bCSBS8_involves_door,      bCSBS8Node,   boundaryNode, involvesEdge)
  , (e_bCSBS8_involves_inside,    bCSBS8Node,   spaceNode,    involvesEdge)
  , (e_sCSBSmE3_involves_outside, sCSBSmE3Node, spaceNode,    involvesEdge)
  , (e_sCSBSmE3_involves_door,    sCSBSmE3Node, boundaryNode, involvesEdge)
  , (e_sCSBSmE3_involves_inside,  sCSBSmE3Node, spaceNode,    involvesEdge)
  , (e_sCSBSmE3_involves_exit,    sCSBSmE3Node, entranceNode, involvesEdge)
  ]

-- | __The domain graph, in two genuinely separate halves.__ 'allDomainNodes'
-- and 'allDomainEdges' stay the single source of truth — each element already
-- carries its own core kind — and are partitioned by it, exactly the
-- partition "Spyderisk.Model.Core" states: two structural nodes/edges, the
-- rest causal, and 'hasPropertyEdge'\/'involvesEdge' as the two connectors.
-- The split is checked at construction, not merely stated: an element with
-- the wrong core kind for its half fails to type against
-- 'structuralCoreModel'\/'causalCoreModel', the same way any other
-- ill-typed element would.
isStructuralCoreEdge, isCausalCoreEdge, isConnectorEdge :: Eid 'Core -> Bool
isStructuralCoreEdge k = k `elem` [assetRelationSrcEdge, assetRelationTrgEdge]
isCausalCoreEdge     k = k `elem` [underminesEdge, inducesEdge, triggeredByEdge, hasControlEdge, causedByEdge]
isConnectorEdge       k = k `elem` [hasPropertyEdge, involvesEdge]

structuralDomainNodes, causalDomainNodes :: [(NodeId, NodeId)]
structuralDomainNodes = [ (n, unNid k) | (n, k) <- allDomainNodes, isStructuralNode k ]
causalDomainNodes     = [ (n, unNid k) | (n, k) <- allDomainNodes, isCausalNode k ]

structuralDomainEdges, causalDomainEdges, connectorDomainEdges
  :: [(EdgeId, NodeId, NodeId, Eid 'Core)]
structuralDomainEdges = [ x | x@(_, _, _, k) <- allDomainEdges, isStructuralCoreEdge k ]
causalDomainEdges     = [ x | x@(_, _, _, k) <- allDomainEdges, isCausalCoreEdge k ]
connectorDomainEdges  = [ x | x@(_, _, _, k) <- allDomainEdges, isConnectorEdge k ]

-- | Build one narrow typed graph from a filtered slice of
-- 'allDomainNodes'\/'allDomainEdges', typed against the given core half.
buildHalf
  :: IsTypedGraph t
  => [(NodeId, NodeId)] -> [(EdgeId, NodeId, NodeId, Eid 'Core)]
  -> Preorder NodeId -> Preorder EdgeId -> t -> Maybe (SimpleTypedGraph t)
buildHalf nodes edges order arrOrder tgt = do
  baseQ  <- foldM (\q (n, _)       -> addObject n q)    emptyQuiver nodes
  baseQ' <- foldM (\q (e, s, t, _) -> addArrow e s t q) baseQ       edges
  mkTypedGraph
    LaxQuiverHom
      { lhSrc    = PQuiver baseQ' order arrOrder
      , lhTrg    = PQuiver (tgBase tgt) (tgPreorder tgt) (tgArrPreorder tgt)
      , lhObjMap = fromList nodes
      , lhArrMap = fromList [ (e, unEid k) | (e, _, _, k) <- edges ]
      }
    tgt

-- | The domain's structural half alone: every asset type and asset relation,
-- typed over 'structuralCoreModel' and carrying the domain's own subtyping
-- ('spacesIsaPreorder'\/'spacesArrowIsaPreorder').
spacesStructuralDomainGraph :: StructuralDomainGraph
spacesStructuralDomainGraph = fromJust $
  buildHalf structuralDomainNodes structuralDomainEdges
    spacesIsaPreorder spacesArrowIsaPreorder structuralCoreModel

-- | No domain-level subtyping among the causal types here: both of
-- 'spacesIsaPreorder'\/'spacesArrowIsaPreorder' are entirely asset-type and
-- asset-relation pairs (checked by 'Test.Spyderisk.CoreSpec'-style
-- reconstruction).
spacesCausalDomainGraph :: CausalDomainGraph
spacesCausalDomainGraph = fromJust $
  buildHalf causalDomainNodes causalDomainEdges
    trivialPreorder trivialPreorder causalCoreModel

-- | The domain's own @hasProperty@\/@involves@ instances, as connectors: each
-- endpoint is on whichever side its own core kind puts it, exactly the
-- crossing "Spyderisk.Model.Core" makes at the schema level.
spacesDomainConnectors :: [Connector]
spacesDomainConnectors =
  [ Connector e (unEid k) (endOf s) (endOf t) | (e, s, t, k) <- connectorDomainEdges ]
  where
    structuralIds = Set.fromList (map fst structuralDomainNodes)
    endOf n | Set.member n structuralIds = FromFirst n
            | otherwise                  = FromSecond n

-- | The domain graph: every node and edge above, typed over
-- 'Spyderisk.Model.Core.anchoredCore' — 'spacesStructuralDomainGraph' and
-- 'spacesCausalDomainGraph' unioned by 'spacesDomainConnectors', which is
-- exactly what 'spacesDomain'\'s own construction computes; kept as its own
-- binding for the handful of other modules that still name it directly.
spacesDomainGraph :: DomainGraph
spacesDomainGraph = domainGraph spacesDomain

-- =========================================================================
-- § 3.2 (note)  ISA preorder (encodes subtype hierarchy; no isAEdge in graph)
-- =========================================================================

-- | __Relationship subtyping__: "from: a subtype of with, goes from
-- an Entrance to the space outside the Entrance; to: a subtype of with, goes
-- from an Entrance to the space inside".
--
-- Declared rather than induced: two arrows with the same endpoints would
-- otherwise become interchangeable, and this domain has such pairs
-- (@involves:outside@ and @involves:inside@ on @S.F.SBS.0@).  The refinement
-- law — a subtype arrow's endpoints are subtypes — holds here because
-- @from@ and @to@ are kinds of @with@ and an @Entrance@ is a kind of
-- @Boundary@; 'mkDomainModel' checks it.
spacesArrowIsaPreorder :: Preorder EdgeId
spacesArrowIsaPreorder = toPreorder $ unsafeDAG
  [ (e_from_src, e_with_src)
  , (e_from_tgt, e_with_tgt)
  , (e_to_src,   e_with_src)
  , (e_to_tgt,   e_with_tgt)
  ]

-- | The @IS-A@ order on domain nodes: the asset hierarchy, plus @from@ and
-- @to@ below @with@.
spacesIsaPreorder :: Preorder NodeId
spacesIsaPreorder = toPreorder $ unsafeDAG
  [ (spaceNode,        spacesAssetNode)
  , (publicSpaceNode,  spaceNode)
  , (worldNode,        publicSpaceNode)
  , (privateSpaceNode, spaceNode)
  , (boundaryNode,     spacesAssetNode)
  , (entranceNode,     boundaryNode)
  -- Relationship subtyping.  Needed by the arrow order's refinement
  -- law as much as by matching: `e_from_src <= e_with_src` is only coherent
  -- if `from <= with`.
  , (fromRelTypeNode,  withRelTypeNode)
  , (toRelTypeNode,    withRelTypeNode)
  ]

-- =========================================================================
-- § 3.4  Role and arity annotations
-- =========================================================================

-- | __Which roles the rules fold over.__
--
-- A folded role gathers every instance it matches onto one threat: "no way
-- out" gathers every boundary of a space, "dangerous movement" every space
-- adjacent to a boundary, "accessible boundary" every public space, "spread of
-- criminal control" every exit of the inside space, and "accessible private
-- space" every other boundary of the space.  Everything else distinguishes its
-- roles, which is the default, so this list is the whole of the domain's role
-- semantics.
spacesRoleAnnotation :: RoleAnnotation
spacesRoleAnnotation = Map.fromList
  [ (Eid e_sDnBPS0_involves_boundary,     NonUniqueRole)
  , (Eid e_eDbnS0_involves_space,         NonUniqueRole)
  , (Eid e_bISBnUS8_involves_publicSpace, NonUniqueRole)
  , (Eid e_sEpBPS9_involves_space,        UniqueRole)      -- a
                                                           -- PROHIBITED Exit role
  , (Eid e_sCSBSmE3_involves_exit,        NonUniqueRole)
  , (Eid e_sISBPSoB8_involves_exit,       NonUniqueRole)
  ]

-- | __The relationship multiplicities__, between the two /asset/ classes each
-- relation type joins.  Read @Arity srcCard trgCard@ as
-- \"sources per target, targets per source\".
--
-- 'Spyderisk.Model.Generate.generateCausalModel' reads these, through
-- 'Spyderisk.Model.Arity.relationArity', as the widest wiring a relation of
-- each type may have: a system relation class may narrow one and may not widen
-- it.  'Spyderisk.Likelihood.Input.Grounding.fanOut' turns the arity that results, plus
-- the two class populations, into the degree the derivation needs.
--
-- [@with@ — 'Spyderisk.Vocab.Cardinality.AnyAny']
--     A Space has many Boundaries and a Boundary is @with@ two Spaces, one on
--     each side.  Many at both ends, and members of a population are
--     equivalent, so it is the uniform any-to-any.  Two is not a cardinality
--     'Arity' can express, which is answered by the two subtypes below.
--
-- [@from@, @to@ — 'Spyderisk.Vocab.Cardinality.ManyToOne']
--     That answer.  An Entrance leads @from@ one Space and @to@ one other, so
--     each is directional and single-valued at the target end, while a Space
--     may be reached by many Entrances.  A Boundary constrained to two Spaces
--     is then a Boundary with one @from@ and one @to@, rather than an arity
--     no scale names.
spacesArityAnnotation :: ArityAnnotation
spacesArityAnnotation = NodeAnnotation { annValues = Map.fromList
  [ (withRelTypeNode,  AnyAny)
  , (fromRelTypeNode,  ManyToOne)
  , (toRelTypeNode,    ManyToOne)
  ] }

-- =========================================================================
-- § 3.5  Assembled domain model (causal rules added in Parts 4 & 5)
-- =========================================================================

-- | The assembled domain model, __with no rules__.  "Test.Spyderisk.Pipeline"
-- adds the asset-property and threat rules to it.
spacesDomain :: DomainModel
spacesDomain = fromJust $
  mkDomainModel spacesStructuralDomainGraph spacesCausalDomainGraph
                spacesDomainConnectors
                spacesArityAnnotation spacesRoleAnnotation [] []
