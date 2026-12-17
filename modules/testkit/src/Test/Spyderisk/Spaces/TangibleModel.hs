-- | __The instance model the pipeline tests run on.__
--
-- Six spaces, six boundaries, and twelve relation instances, typed over
-- "Test.Spyderisk.Spaces.Domain":
--
-- @
--   World --(B)-- Street --(E)-- Barn
--                    |
--                   (E)
--                    |
--                Vestibule --(E)-- Office --(E)-- StrongRoom
--                                     |
--                                    (E)  back door
--                                     |
--                                   World
-- @
--
-- @(B)@ is the one plain Boundary, @World-Street@; the other five are
-- Entrances.  Every Entrance carries a @from@ instance for the space outside
-- it and a @to@ instance for the space inside, while the Boundary carries two
-- @with@ instances — the arrangement "Test.Spyderisk.ArrowSubtypingSpec"
-- reads.
--
-- 'test2TangibleModel' is the minimal counterpart: a single private space.
module Test.Spyderisk.Spaces.TangibleModel
  ( -- * Node IDs
    nWorld, nStreet, nVestibule, nOffice, nStrongRoom, nBarn
  , nWorldStreet, nStreetBarn, nStreetVestibule, nVestibuleOffice
  , nOfficeStrongRoom, nOfficeWorld
  , nWSwithWorld, nWSwithStreet
  , nSBfromStreet, nSBtoBarn
  , nSVfromStreet, nSVtoVestibule
  , nVOfromVestibule, nVOtoOffice
  , nOSfromOffice, nOStoStrongRoom
  , nOWfromWorld, nOWtoOffice
    -- * Model edge IDs (for the arrow-subtyping tests)
  , eWSwithWorld_src, eWSwithWorld_tgt
  , eSBfromStreet_src, eSBfromStreet_tgt
  , eSBtoBarn_src, eSBtoBarn_tgt
    -- * Tangible model (test1)
  , test1TangibleModel
    -- * Minimal single-space model (test2)
  , n2Space
  , test2TangibleModel
  ) where

import Control.Monad (foldM)
import Data.Maybe (fromJust)

import Math.TypedGraph
import Math.Quiver (emptyQuiver, addObject, addArrow)
import Spyderisk.Model.Domain (domainGraph)
import Spyderisk.Model.System (TangibleModel, mkTangibleModel)
import Test.Spyderisk.Spaces.Domain

-- =========================================================================
-- § 8.1  Model node IDs
-- =========================================================================

-- Space nodes (6)

-- | The outermost space, typed to 'worldNode'.
nWorld :: NodeId
nWorld      = NodeId "test1:World"
-- | A 'publicSpaceNode'.
nStreet :: NodeId
nStreet     = NodeId "test1:Street"
-- | A 'privateSpaceNode': the entrance hall of the building.
nVestibule :: NodeId
nVestibule  = NodeId "test1:Vestibule"
-- | A 'privateSpaceNode', inside the Vestibule.
nOffice :: NodeId
nOffice     = NodeId "test1:Office"
-- | A 'privateSpaceNode', inside the Office.
nStrongRoom :: NodeId
nStrongRoom = NodeId "test1:StrongRoom"
-- | A 'privateSpaceNode', off the Street.
nBarn :: NodeId
nBarn       = NodeId "test1:Barn"

-- Boundary and entrance nodes (6): one Boundary and five Entrances.

-- | The only plain 'boundaryNode', between the World and the Street.
nWorldStreet :: NodeId
nWorldStreet      = NodeId "test1:World-Street"        -- (B) the only Boundary
-- | An 'entranceNode': the front door of the Barn.
nStreetBarn :: NodeId
nStreetBarn       = NodeId "test1:Street-Barn"         -- (E) front door of the Barn
-- | An 'entranceNode': the front door of the building.
nStreetVestibule :: NodeId
nStreetVestibule  = NodeId "test1:Street-Vestibule"    -- (E) front door of the building
-- | An 'entranceNode': Vestibule into Office.
nVestibuleOffice :: NodeId
nVestibuleOffice  = NodeId "test1:Vestibule-Office"    -- (E) Vestibule into Office
-- | An 'entranceNode': Office into StrongRoom.
nOfficeStrongRoom :: NodeId
nOfficeStrongRoom = NodeId "test1:Office-StrongRoom"   -- (E) Office into StrongRoom
-- | An 'entranceNode': the back door, out of the Office to the World.
nOfficeWorld :: NodeId
nOfficeWorld      = NodeId "test1:Office-World"        -- (E) back door / emergency exit

-- Relation instance nodes (8; all typed to withRelTypeNode)

-- | The World-Street boundary is @with@ the World.
nWSwithWorld :: NodeId
nWSwithWorld  = NodeId "test1:World-Street-with-World"
-- | The World-Street boundary is @with@ the Street.
nWSwithStreet :: NodeId
nWSwithStreet = NodeId "test1:World-Street-with-Street"

-- | The Barn's front door is @from@ the Street.
nSBfromStreet :: NodeId
nSBfromStreet = NodeId "test1:Street-Barn-from-Street"
-- | The Barn's front door is @to@ the Barn.
nSBtoBarn :: NodeId
nSBtoBarn     = NodeId "test1:Street-Barn-to-Barn"

-- | The building's front door is @from@ the Street.
nSVfromStreet :: NodeId
nSVfromStreet  = NodeId "test1:Street-Vestibule-from-Street"
-- | The building's front door is @to@ the Vestibule.
nSVtoVestibule :: NodeId
nSVtoVestibule = NodeId "test1:Street-Vestibule-to-Vestibule"

-- | The StrongRoom door is @from@ the Office.
nOSfromOffice :: NodeId
nOSfromOffice   = NodeId "test1:Office-StrongRoom-from-Office"
-- | The StrongRoom door is @to@ the StrongRoom.
nOStoStrongRoom :: NodeId
nOStoStrongRoom = NodeId "test1:Office-StrongRoom-to-StrongRoom"

-- | The Office door is @from@ the Vestibule.
nVOfromVestibule :: NodeId
nVOfromVestibule = NodeId "test1:Vestibule-Office-from-Vestibule"
-- | The Office door is @to@ the Office.
nVOtoOffice :: NodeId
nVOtoOffice      = NodeId "test1:Vestibule-Office-to-Office"

-- | The back door is @from@ the World.
nOWfromWorld :: NodeId
nOWfromWorld = NodeId "test1:Office-World-from-World"
-- | The back door is @to@ the Office.
nOWtoOffice :: NodeId
nOWtoOffice  = NodeId "test1:Office-World-to-Office"

-- Node typings: (modelNode, domainNode)
allModelNodes :: [(NodeId, NodeId)]
allModelNodes =
  [ (nWorld,      worldNode)
  , (nStreet,     publicSpaceNode)
  , (nVestibule,  privateSpaceNode)
  , (nOffice,     privateSpaceNode)
  , (nStrongRoom, privateSpaceNode)
  , (nBarn,       privateSpaceNode)
  , (nWorldStreet,      boundaryNode)
  , (nStreetBarn,       entranceNode)
  , (nStreetVestibule,  entranceNode)
  , (nVestibuleOffice,  entranceNode)
  , (nOfficeStrongRoom, entranceNode)
  , (nOfficeWorld,      entranceNode)
  , (nWSwithWorld,     withRelTypeNode)
  , (nWSwithStreet,    withRelTypeNode)
  -- The one plain Boundary is `with` both its Spaces; every Entrance is
  -- `from` the space outside it and `to` the space inside.
  , (nSBfromStreet,    fromRelTypeNode)
  , (nSBtoBarn,        toRelTypeNode)
  , (nSVfromStreet,    fromRelTypeNode)
  , (nSVtoVestibule,   toRelTypeNode)
  , (nOSfromOffice,    fromRelTypeNode)
  , (nOStoStrongRoom,  toRelTypeNode)
  , (nVOfromVestibule, fromRelTypeNode)
  , (nVOtoOffice,      toRelTypeNode)
  , (nOWfromWorld,     fromRelTypeNode)
  , (nOWtoOffice,      toRelTypeNode)
  ]

-- =========================================================================
-- § 8.2  Model edge IDs (24 edges; 2 per relation instance node)
-- =========================================================================

-- | The @src@ endpoint of 'nWSwithWorld' — from the relation instance to the
-- World-Street boundary.
eWSwithWorld_src :: EdgeId

-- | The @tgt@ endpoint of 'nWSwithWorld' — from the relation instance to the
-- World.
eWSwithWorld_tgt :: EdgeId

eWSwithStreet_src, eWSwithStreet_tgt :: EdgeId
-- | The @src@ endpoint of 'nSBfromStreet', typed to 'e_from_src' — a subtype
-- of 'e_with_src', which is what makes the arrow-subtyping tests bite.
eSBfromStreet_src :: EdgeId

-- | The @tgt@ endpoint of 'nSBfromStreet', typed to 'e_from_tgt'.
eSBfromStreet_tgt :: EdgeId

-- | The @src@ endpoint of 'nSBtoBarn', typed to 'e_to_src'.
eSBtoBarn_src :: EdgeId

-- | The @tgt@ endpoint of 'nSBtoBarn', typed to 'e_to_tgt'.
eSBtoBarn_tgt :: EdgeId

eSVfromStreet_src, eSVfromStreet_tgt :: EdgeId
eSVtoVestibule_src, eSVtoVestibule_tgt :: EdgeId
eOSfromOffice_src, eOSfromOffice_tgt :: EdgeId
eOStoStrongRoom_src, eOStoStrongRoom_tgt :: EdgeId
eVOfromVestibule_src, eVOfromVestibule_tgt :: EdgeId
eVOtoOffice_src,   eVOtoOffice_tgt   :: EdgeId
eOWfromWorld_src,  eOWfromWorld_tgt  :: EdgeId
eOWtoOffice_src,   eOWtoOffice_tgt   :: EdgeId

eWSwithWorld_src     = EdgeId "test1:WS-World-src"
eWSwithWorld_tgt     = EdgeId "test1:WS-World-tgt"
eWSwithStreet_src    = EdgeId "test1:WS-Street-src"
eWSwithStreet_tgt    = EdgeId "test1:WS-Street-tgt"
eSBfromStreet_src    = EdgeId "test1:SB-Street-src"
eSBfromStreet_tgt    = EdgeId "test1:SB-Street-tgt"
eSBtoBarn_src        = EdgeId "test1:SB-Barn-src"
eSBtoBarn_tgt        = EdgeId "test1:SB-Barn-tgt"
eSVfromStreet_src    = EdgeId "test1:SV-Street-src"
eSVfromStreet_tgt    = EdgeId "test1:SV-Street-tgt"
eSVtoVestibule_src   = EdgeId "test1:SV-Vestibule-src"
eSVtoVestibule_tgt   = EdgeId "test1:SV-Vestibule-tgt"
eOSfromOffice_src    = EdgeId "test1:OS-Office-src"
eOSfromOffice_tgt    = EdgeId "test1:OS-Office-tgt"
eOStoStrongRoom_src  = EdgeId "test1:OS-StrongRoom-src"
eOStoStrongRoom_tgt  = EdgeId "test1:OS-StrongRoom-tgt"
eVOfromVestibule_src = EdgeId "test1:VO-Vestibule-src"
eVOfromVestibule_tgt = EdgeId "test1:VO-Vestibule-tgt"
eVOtoOffice_src      = EdgeId "test1:VO-Office-src"
eVOtoOffice_tgt      = EdgeId "test1:VO-Office-tgt"
eOWfromWorld_src     = EdgeId "test1:OW-World-src"
eOWfromWorld_tgt     = EdgeId "test1:OW-World-tgt"
eOWtoOffice_src      = EdgeId "test1:OW-Office-src"
eOWtoOffice_tgt      = EdgeId "test1:OW-Office-tgt"

-- Edge typings: (edgeId, srcModelNode, tgtModelNode, domainEdgeType)
-- src edges: relation → boundary/entrance (lax: entranceNode ≤ boundaryNode)
-- tgt edges: relation → space (lax: publicSpaceNode/privateSpaceNode/worldNode ≤ spaceNode)
allModelEdges :: [(EdgeId, NodeId, NodeId, EdgeId)]
allModelEdges =
  [ (eWSwithWorld_src,     nWSwithWorld,     nWorldStreet,     e_with_src)
  , (eWSwithWorld_tgt,     nWSwithWorld,     nWorld,           e_with_tgt)
  , (eWSwithStreet_src,    nWSwithStreet,    nWorldStreet,     e_with_src)
  , (eWSwithStreet_tgt,    nWSwithStreet,    nStreet,          e_with_tgt)
  , (eSBfromStreet_src,    nSBfromStreet,    nStreetBarn,      e_from_src)
  , (eSBfromStreet_tgt,    nSBfromStreet,    nStreet,          e_from_tgt)
  , (eSBtoBarn_src,        nSBtoBarn,        nStreetBarn,      e_to_src)
  , (eSBtoBarn_tgt,        nSBtoBarn,        nBarn,            e_to_tgt)
  , (eSVfromStreet_src,    nSVfromStreet,    nStreetVestibule,  e_from_src)
  , (eSVfromStreet_tgt,    nSVfromStreet,    nStreet,           e_from_tgt)
  , (eSVtoVestibule_src,   nSVtoVestibule,   nStreetVestibule,  e_to_src)
  , (eSVtoVestibule_tgt,   nSVtoVestibule,   nVestibule,        e_to_tgt)
  , (eOSfromOffice_src,    nOSfromOffice,    nOfficeStrongRoom, e_from_src)
  , (eOSfromOffice_tgt,    nOSfromOffice,    nOffice,           e_from_tgt)
  , (eOStoStrongRoom_src,  nOStoStrongRoom,  nOfficeStrongRoom, e_to_src)
  , (eOStoStrongRoom_tgt,  nOStoStrongRoom,  nStrongRoom,       e_to_tgt)
  , (eVOfromVestibule_src, nVOfromVestibule, nVestibuleOffice, e_from_src)
  , (eVOfromVestibule_tgt, nVOfromVestibule, nVestibule,       e_from_tgt)
  , (eVOtoOffice_src,      nVOtoOffice,      nVestibuleOffice, e_to_src)
  , (eVOtoOffice_tgt,      nVOtoOffice,      nOffice,          e_to_tgt)
  , (eOWfromWorld_src,     nOWfromWorld,     nOfficeWorld,     e_from_src)
  , (eOWfromWorld_tgt,     nOWfromWorld,     nWorld,           e_from_tgt)
  , (eOWtoOffice_src,      nOWtoOffice,      nOfficeWorld,     e_to_src)
  , (eOWtoOffice_tgt,      nOWtoOffice,      nOffice,          e_to_tgt)
  ]

-- =========================================================================
-- § 8.3  Tangible model construction
-- =========================================================================

-- =========================================================================
-- § 9  Minimal single-space model (test2)
-- =========================================================================

-- | The single asset node in test2: one private space instance.
-- | The single private space of 'test2TangibleModel'.
n2Space :: NodeId
n2Space = NodeId "test2:Space"

-- | The test2 tangible model: 1 node, 0 edges.
-- A single private-space instance.  Small enough that the derived causal
-- model fits on one screen: only S.F.S.1 fires (the arson threat), giving a
-- 5-node Lifted Causal Network (3 exogenous + 1 threat + 1 Fire behaviour).
test2TangibleModel :: TangibleModel
test2TangibleModel = fromJust $ do
  modelQ <- addObject n2Space emptyQuiver
  let h = QuiverHom
            { qhSrc    = modelQ
            , qhTrg    = tgBase (domainGraph spacesDomain)
            , qhObjMap = fromList [(n2Space, privateSpaceNode)] :: PlainMap NodeId NodeId
            , qhArrMap = empty :: PlainMap EdgeId EdgeId
            }
  mkTangibleModel spacesDomain h

-- | The test1 tangible model: 24 nodes, 24 edges, all typed over the spaces
-- domain --- six spaces, one Boundary and five Entrances.
--
-- Construction note: 'mkQuiverHom' enforces strict endpoint equality, which
-- would reject edges where the model node's type is a strict subtype of the
-- domain edge's expected endpoint (e.g. entranceNode vs. boundaryNode for
-- e_with_src, or publicSpaceNode vs. spaceNode for e_with_tgt).
-- We bypass 'mkQuiverHom' and construct 'QuiverHom' directly; the lax
-- conditions are satisfied by 'spacesIsaPreorder' embedded in the domain graph,
-- and 'mkFiberedTypedGraph' wraps the result in a 'LaxQuiverHom' that carries
-- that preorder for use by the rule matcher.
test1TangibleModel :: TangibleModel
test1TangibleModel = fromJust $ do
  modelQ  <- foldM (\q (n, _)       -> addObject n q)     emptyQuiver allModelNodes
  modelQ' <- foldM (\q (e, s, t, _) -> addArrow  e s t q) modelQ      allModelEdges
  let nodeMap = fromList [(n, dn) | (n, dn)       <- allModelNodes] :: PlainMap NodeId NodeId
      edgeMap = fromList [(e, de) | (e, _, _, de) <- allModelEdges] :: PlainMap EdgeId EdgeId
      h = QuiverHom
            { qhSrc    = modelQ'
            , qhTrg    = tgBase (domainGraph spacesDomain)
            , qhObjMap = nodeMap
            , qhArrMap = edgeMap
            }
  mkTangibleModel spacesDomain h
