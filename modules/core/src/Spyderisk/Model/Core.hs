{-# LANGUAGE DataKinds #-}

-- | __The core model__: the fixed schema every Spyderisk model is ultimately
-- typed over, and the base of the typing hierarchy.
--
-- 'anchoredCore' is a graph of nine nodes and nine edges, typed over the
-- terminal graph.  A domain graph is typed over it ("Spyderisk.Model.Domain"),
-- and a system model over a domain ("Spyderisk.Model.System"), so an
-- element of any model has a core kind by composing the typing morphisms.
--
-- == The schema
--
-- @
--   AssetRelationType --src--> AssetType --hasProperty--> AssetProperty
--                     --trg-->
--
--   Threat --involves----> AssetType
--          --induces-----> AssetBehaviour
--          --triggeredBy-> ControlStrategy
--          --causedBy----> ThreatCause
--
--   ControlStrategy --hasControl--> AssetControl
--   AssetBehaviour  --undermines--> AssetTWAttribute
-- @
--
-- == Two abstract supertypes, and a diamond
--
-- 'threatCauseNode' and 'assetPropertyNode' exist only to be supertypes, so
-- that @causedBy@ and @hasProperty@ each have a single declared target:
--
-- @
--   threatCauseNode   >= assetBehaviour, assetTWAttribute, controlStrategy
--   assetPropertyNode >= assetBehaviour, assetTWAttribute, assetControl
-- @
--
-- 'assetBehaviourNode' and 'assetTWAttributeNode' are therefore below both,
-- which makes 'coreIsaDAG' a diamond rather than a tree.  Nothing here needs a
-- unique supertype, and 'Math.Preorder.Preorder' is a preorder, not a tree.
--
-- == Two sub-models, genuinely typed apart
--
-- 'anchoredCore' is built as a 'Math.TypedGraph.Union.union' of two smaller
-- schemas, 'structuralCoreModel' and 'causalCoreModel' — the structural part
-- (asset types and their relations) and the causal part (everything else) —
-- glued by exactly the two connecting edges, 'hasPropertyEdge' and
-- 'involvesEdge'. Each half is tagged with 'Math.TypedGraph.Tagged' at a
-- distinct 'Half', so 'StructuralCoreModel' and 'CausalCoreModel' are
-- genuinely different Haskell types, not merely different values of
-- 'CoreModel' — the distinction "Spyderisk.Model.Domain" needs to type a
-- domain's structural and causal declarations apart, and that
-- "Spyderisk.Model.System" needs one level further up, for
-- @TangibleModel@/@StructuralModel@ against @CausalModel@. Neither module
-- adds a tag of its own: one tag, here, propagates through every type built
-- on top of it.
--
-- == Sorts
--
-- Every identifier this module names is a node or edge of the core schema, so
-- all of them carry @'Spyderisk.Model.Sort.Core'@; see
-- "Spyderisk.Model.Sort" for why the tag exists and where it may be asserted.
-- 'anchoredCore' itself is built in the raw identifiers "Math.TypedGraph"
-- works in, which is the one place here the tag is dropped.
module Spyderisk.Model.Core
  ( -- * Core model type alias
    CoreModel
    -- * The fixed Spyderisk core model graph
  , anchoredCore
    -- * The two halves, genuinely typed apart, and the embeddings gluing them
  , Half(..)
  , StructuralCoreModel
  , CausalCoreModel
  , structuralCoreModel
  , causalCoreModel
  , embedStructuralCore
  , embedCausalCore
    -- * Core model node and edge ID constants
  , assetTypeNode, assetRelationTypeNode
  , threatNode, controlStrategyNode, assetControlNode
  , assetTWAttributeNode, assetBehaviourNode
    -- ** Abstract supertype nodes (ISA hierarchy)
  , threatCauseNode, assetPropertyNode
    -- * Core model edge IDs
  , assetRelationSrcEdge, assetRelationTrgEdge
  , underminesEdge, inducesEdge, triggeredByEdge, hasControlEdge
  , causedByEdge, hasPropertyEdge
  , involvesEdge
    -- * Core model ISA hierarchy
  , coreIsaDAG
  , coreIsaPreorder
  , rawIsaPreorder
    -- * Core model predicates
  , isStructuralNode, isCausalNode
  , isThreatCause, isAssetProperty
  ) where

import Data.Maybe (fromJust)

import Math.TypedGraph
import Math.TypedGraph.Union (Connector(..), ConnectorEnd(..), union)
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Math.Quiver (emptyQuiver, addObject, addArrow)
import Math.Preorder (DAG, Preorder, trivialPreorder, unsafeDAG, toPreorder, leq)

-- ---------------------------------------------------------------------------
-- Core model type

-- | A graph typed over the terminal graph: the base level of the typing hierarchy.
type CoreModel = SimpleTypedGraph ()

-- ---------------------------------------------------------------------------
-- Core model node IDs

-- | A kind of asset — the structural entities a system model instantiates.
assetTypeNode :: Nid 'Core
assetTypeNode         = Nid (NodeId "AssetTypeNode")

-- | A kind of relation between assets, with 'assetRelationSrcEdge' and
-- 'assetRelationTrgEdge' naming its endpoints.
assetRelationTypeNode :: Nid 'Core
assetRelationTypeNode = Nid (NodeId "AssetRelationTypeNode")

-- | A threat: the causal entity that consumes causes and produces effects.
threatNode :: Nid 'Core
threatNode            = Nid (NodeId "ThreatNode")

-- | A control strategy: a countermeasure, which blocks a threat via
-- 'triggeredByEdge' and is realised by controls via 'hasControlEdge'.
controlStrategyNode :: Nid 'Core
controlStrategyNode   = Nid (NodeId "ControlStrategyNode")

-- | A control: a countermeasure present on a particular asset.
assetControlNode :: Nid 'Core
assetControlNode      = Nid (NodeId "AssetControlNode")

-- | A trustworthiness attribute of an asset — the assumptions a model starts
-- from, and what 'underminesEdge' erodes.
assetTWAttributeNode :: Nid 'Core
assetTWAttributeNode  = Nid (NodeId "AssetTWAttributeNode")

-- | A behaviour of an asset: a consequence a threat causes.
assetBehaviourNode :: Nid 'Core
assetBehaviourNode    = Nid (NodeId "AssetBehaviourNode")

-- | Abstract supertype: direct supertypes of causedBy-target nodes.
-- @assetBehaviourNode@, @assetTWAttributeNode@, and @controlStrategyNode@
-- are all subtypes of @threatCauseNode@.
threatCauseNode :: Nid 'Core
threatCauseNode = Nid (NodeId "ThreatCauseNode")

-- | Abstract supertype: direct supertypes of hasProperty-target nodes.
-- @assetBehaviourNode@, @assetTWAttributeNode@, and @assetControlNode@
-- are all subtypes of @assetPropertyNode@.
assetPropertyNode :: Nid 'Core
assetPropertyNode = Nid (NodeId "AssetPropertyNode")

-- ---------------------------------------------------------------------------
-- Core model edge IDs

-- | The source endpoint of an asset relation type.
assetRelationSrcEdge :: Eid 'Core
assetRelationSrcEdge = Eid (EdgeId "AssetRelationSrcEdge")

-- | The target endpoint of an asset relation type.
assetRelationTrgEdge :: Eid 'Core
assetRelationTrgEdge = Eid (EdgeId "AssetRelationTrgEdge")

-- | A behaviour erodes a trustworthiness attribute.
--
-- Declared at the domain level between two /types/, and holding at the model
-- level between the instances of those types that belong to one asset ---
-- which is a quantification, and which
-- 'Spyderisk.Model.Generate.deriveUnderminesEdges' performs, recording each
-- instance of the relation as a model edge.  A relation and not a function:
-- nothing here makes an attribute's dual unique.
underminesEdge :: Eid 'Core
underminesEdge       = Eid (EdgeId "UnderminesEdge")

-- | A threat causes a behaviour.  Becomes a positive causal edge.
inducesEdge :: Eid 'Core
inducesEdge          = Eid (EdgeId "InducesEdge")

-- | A control strategy blocks a threat.  Becomes the one /negative/ causal
-- edge the model has.
triggeredByEdge :: Eid 'Core
triggeredByEdge      = Eid (EdgeId "TriggeredByEdge")

-- | A control strategy is realised by a control.
hasControlEdge :: Eid 'Core
hasControlEdge       = Eid (EdgeId "HasControlEdge")

-- | A threat is caused by a 'threatCauseNode'.  Reversed in translation: the
-- cause becomes the parent.
causedByEdge :: Eid 'Core
causedByEdge         = Eid (EdgeId "CausedByEdge")

-- | An asset type has a property.
hasPropertyEdge :: Eid 'Core
hasPropertyEdge      = Eid (EdgeId "HasPropertyEdge")

-- | A threat involves an asset in a named role.  Role uniqueness on these
-- edges is what "Spyderisk.Model.Generate" derives arities from.
involvesEdge :: Eid 'Core
involvesEdge         = Eid (EdgeId "InvolvesEdge")

-- ---------------------------------------------------------------------------
-- Core model ISA hierarchy

-- | The direct subtype declarations, in one place so that the tagged
-- 'coreIsaDAG' and the raw 'rawIsaPreorder' cannot drift apart.
coreIsaPairs :: [(Nid 'Core, Nid 'Core)]
coreIsaPairs =
  [ (assetBehaviourNode,   threatCauseNode)
  , (assetTWAttributeNode, threatCauseNode)
  , (controlStrategyNode,  threatCauseNode)
  , (assetBehaviourNode,   assetPropertyNode)
  , (assetTWAttributeNode, assetPropertyNode)
  , (assetControlNode,     assetPropertyNode)
  ]

-- | The ISA DAG for core model nodes.
-- Diamond inheritance: @assetBehaviourNode@ and @assetTWAttributeNode@
-- are subtypes of BOTH @threatCauseNode@ AND @assetPropertyNode@.
coreIsaDAG :: DAG (Nid 'Core)
coreIsaDAG = unsafeDAG coreIsaPairs

-- | 'coreIsaDAG' closed under reflexivity and transitivity: the order that
-- subtype-aware matching reads.
-- @tgPreorder anchoredCore == 'rawIsaPreorder'@, which is this with the tag
-- dropped.
coreIsaPreorder :: Preorder (Nid 'Core)
coreIsaPreorder = toPreorder coreIsaDAG

-- | 'coreIsaPreorder' in the raw identifiers, which is what a 'PQuiver' holds.
-- The one place this module drops the tag.
rawIsaPreorder :: Preorder NodeId
rawIsaPreorder =
  toPreorder (unsafeDAG [ (unNid a, unNid b) | (a, b) <- coreIsaPairs ])

-- ---------------------------------------------------------------------------
-- Core model graphs

-- | Lift a plain graph to a core model graph, embedding the given ISA preorder
-- into the source PQuiver of the typing morphism.
mkCoreModel :: Graph -> Preorder NodeId -> CoreModel
mkCoreModel g order = fromJust $
  mkTypedGraph
    (LaxQuiverHom
       (PQuiver g order trivialPreorder)
       (PQuiver terminalGraph trivialPreorder trivialPreorder)
       (qhObjMap (terminalMor g))
       (qhArrMap (terminalMor g)))
    ()

-- | __Which half of the core schema a graph belongs to__ — promoted, by
-- @DataKinds@, to tag 'StructuralCoreModel' and 'CausalCoreModel' apart. A
-- marker only: nothing here pattern-matches on it, it exists solely to make
-- the two types different.
data Half = StructuralHalf | CausalHalf

-- | The structural half, genuinely typed apart from 'CausalCoreModel' and
-- from 'CoreModel' itself — see the module header.
type StructuralCoreModel = Tagged 'StructuralHalf CoreModel

-- | The causal half.
type CausalCoreModel = Tagged 'CausalHalf CoreModel

-- | __Asset types and their relations, and nothing else.__ Two nodes, two
-- edges, no subtyping — the diamond of 'coreIsaPairs' is entirely on the
-- causal side.
structuralCoreModel :: StructuralCoreModel
structuralCoreModel = Tagged (mkCoreModel structuralBaseGraph trivialPreorder)
  where
    n = unNid
    e = unEid
    structuralBaseGraph = fromJust $
      pure emptyQuiver
        >>= addObject (n assetTypeNode)
        >>= addObject (n assetRelationTypeNode)
        >>= addArrow (e assetRelationSrcEdge) (n assetRelationTypeNode) (n assetTypeNode)
        >>= addArrow (e assetRelationTrgEdge) (n assetRelationTypeNode) (n assetTypeNode)

-- | __The causal entity types, and the edges between them.__ Seven nodes —
-- including the two abstract supertypes, since 'isThreatCause' and
-- 'isAssetProperty' are causal — and the five edges that touch no structural
-- node. Carries 'rawIsaPreorder': the whole ISA diamond lives here.
causalCoreModel :: CausalCoreModel
causalCoreModel = Tagged (mkCoreModel causalBaseGraph rawIsaPreorder)
  where
    n = unNid
    e = unEid
    causalBaseGraph = fromJust $
      pure emptyQuiver
        >>= addObject (n threatNode)
        >>= addObject (n controlStrategyNode)
        >>= addObject (n assetControlNode)
        >>= addObject (n assetTWAttributeNode)
        >>= addObject (n assetBehaviourNode)
        >>= addObject (n threatCauseNode)
        >>= addObject (n assetPropertyNode)
        >>= addArrow (e underminesEdge)  (n assetBehaviourNode)  (n assetTWAttributeNode)
        >>= addArrow (e inducesEdge)     (n threatNode)          (n assetBehaviourNode)
        >>= addArrow (e triggeredByEdge) (n threatNode)          (n controlStrategyNode)
        >>= addArrow (e hasControlEdge)  (n controlStrategyNode) (n assetControlNode)
        >>= addArrow (e causedByEdge)    (n threatNode)          (n threatCauseNode)

-- | The two connecting edges, exactly the ones no system-model reader may
-- add or drop without 'anchoredCore' failing to reconstruct.
coreConnectors :: [Connector]
coreConnectors =
  [ Connector (unEid hasPropertyEdge) (EdgeId "_")
      (FromFirst  (unNid assetTypeNode)) (FromSecond (unNid assetPropertyNode))
  , Connector (unEid involvesEdge) (EdgeId "_")
      (FromSecond (unNid threatNode))    (FromFirst  (unNid assetTypeNode))
  ]

-- | The union computed once: 'anchoredCore' and the two embeddings
-- 'embedStructuralCore'/'embedCausalCore' are all read from here, so the
-- three cannot silently drift apart from one call to another.
coreUnion :: (CoreModel, Hom, Hom)
coreUnion = fromJust $
  union (untag structuralCoreModel) (untag causalCoreModel) coreConnectors

-- | The fixed Spyderisk core model graph, typed over the terminal — built as
-- the 'union' of 'structuralCoreModel' and 'causalCoreModel', glued by
-- 'coreConnectors'. Carries 'rawIsaPreorder' as its source preorder, since
-- that is what 'causalCoreModel' contributes and the structural half
-- contributes nothing to it; @tgPreorder anchoredCore == rawIsaPreorder@
-- holds exactly as it did before this was a union.
anchoredCore :: CoreModel
anchoredCore = let (core, _, _) = coreUnion in core

-- | How 'structuralCoreModel'\'s own elements sit inside 'anchoredCore'\'s —
-- what 'Math.TypedGraph.Union.widen' needs to retype a domain's structural
-- declaration onto the full core schema. See "Spyderisk.Model.Domain".
embedStructuralCore :: Hom
embedStructuralCore = let (_, e, _) = coreUnion in e

-- | As 'embedStructuralCore', for 'causalCoreModel'.
embedCausalCore :: Hom
embedCausalCore = let (_, _, e) = coreUnion in e

-- ---------------------------------------------------------------------------
-- Core model predicates

-- | Is this core node part of the structural schema — an asset type or an
-- asset relation type?
isStructuralNode :: Nid 'Core -> Bool
isStructuralNode n = n `elem` [assetTypeNode, assetRelationTypeNode]

-- | Is this core node part of the causal schema?  The complement of
-- 'isStructuralNode', rather than @leq coreIsaPreorder n causalEntityNode@
-- against a real abstract supertype the way 'isThreatCause' and
-- 'isAssetProperty' are: the core schema is exactly nine nodes
-- ('anchoredCore'), 'isStructuralNode' names the two structural ones by
-- enumeration, and the causal side is everything else, so the complement is
-- already exact — a @causalEntityNode@ would need six new ISA edges
-- (including one from 'threatCauseNode' and 'assetPropertyNode', which are
-- themselves supertype roots) to say nothing the complement doesn't already
-- say, and no caller queries it via 'leq' rather than membership. Both
-- callers ("Spyderisk.Model.Domain") use it as a plain predicate.
isCausalNode :: Nid 'Core -> Bool
isCausalNode = not . isStructuralNode

-- | @isThreatCause n@ iff @n ≤ threatCauseNode@ in 'coreIsaPreorder'.
-- Covers @assetBehaviourNode@, @assetTWAttributeNode@, @controlStrategyNode@,
-- and the abstract supertype @threatCauseNode@ itself.
isThreatCause :: Nid 'Core -> Bool
isThreatCause n = leq coreIsaPreorder n threatCauseNode

-- | @isAssetProperty n@ iff @n ≤ assetPropertyNode@ in 'coreIsaPreorder'.
-- Covers @assetBehaviourNode@, @assetTWAttributeNode@, @assetControlNode@,
-- and the abstract supertype @assetPropertyNode@ itself.
isAssetProperty :: Nid 'Core -> Bool
isAssetProperty n = leq coreIsaPreorder n assetPropertyNode
