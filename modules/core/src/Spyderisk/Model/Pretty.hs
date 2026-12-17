{-# LANGUAGE OverloadedStrings #-}
-- | __Rendering models for a terminal.__  "Math.TypedGraph.Pretty" can render
-- any typed graph given renderers for its type annotations; this module builds
-- those renderers for the Spyderisk levels, so each element prints with the
-- domain type it was given rather than an opaque identifier.
--
-- 'renderPretty' turns a @Doc@ into a @String@ at the default width.
module Spyderisk.Model.Pretty
  ( -- * Primitive renderers
    ppNodeId
  , ppEdgeId
  , ppProb
    -- * Core model-level
  , ppCore
    -- * Domain model
  , ppDomainModel
    -- * Model graph / system model / causal model
  , ppModelGraph
  , ppCausalModel
    -- * Rules
  , ppModelRule
    -- * Lifted causal network pipeline layers
    -- * Rendering to String
  , renderPretty
  ) where

import Numeric (showFFloat)

import Prettyprinter
import Prettyprinter.Render.String (renderString)

import Math.TypedGraph (NodeId(..), EdgeId(..), FiberedTypedGraph, fibMap, lhObj, lhArr)
import Math.TypedGraph.Pretty (ppTypedGraph, ppRule)
import Spyderisk.Model.Sort (Nid(..), Eid(..))
import Spyderisk.Model.Core
import Spyderisk.Model.Domain
import Spyderisk.Model.System (SystemModel, CausalModel)

-- ---------------------------------------------------------------------------
-- Primitive renderers

-- | A node identifier, verbatim.
ppNodeId :: NodeId -> Doc ann
ppNodeId (NodeId s) = pretty s

-- | An edge identifier, verbatim.
ppEdgeId :: EdgeId -> Doc ann
ppEdgeId (EdgeId s) = pretty s

-- ---------------------------------------------------------------------------
-- Core model-level labels (type annotations for domain-typed graphs)

-- | The core kind of a node, as a bracketed label.  Takes the raw identifier
-- rather than a @Nid \'Core@ ('Spyderisk.Model.Sort.Nid') because it renders
-- whatever the graph holds:
-- 'ppCore' feeds it the terminal type, which is a core kind for no node.
ppCoreKind :: NodeId -> Doc ann
ppCoreKind n
  | n == unNid assetTypeNode         = "[AssetType]"
  | n == unNid assetRelationTypeNode = "[AssetRelation]"
  | n == unNid threatNode            = "[Threat]"
  | n == unNid controlStrategyNode   = "[ControlStrategy]"
  | n == unNid assetControlNode      = "[AssetControl]"
  | n == unNid assetTWAttributeNode  = "[TWAttribute]"
  | n == unNid assetBehaviourNode    = "[AssetBehaviour]"
  | n == unNid threatCauseNode       = "[ThreatCause]"
  | n == unNid assetPropertyNode     = "[AssetProperty]"
  | otherwise                  = brackets (ppNodeId n)

ppCoreEdgeKind :: EdgeId -> Doc ann
ppCoreEdgeKind e
  | e == unEid assetRelationSrcEdge = "[src]"
  | e == unEid assetRelationTrgEdge = "[tgt]"
  | e == unEid underminesEdge       = "[undermines]"
  | e == unEid inducesEdge          = "[induces]"
  | e == unEid triggeredByEdge      = "[triggeredBy]"
  | e == unEid hasControlEdge       = "[hasControl]"
  | e == unEid causedByEdge         = "[causedBy]"
  | e == unEid hasPropertyEdge      = "[hasProperty]"
  | e == unEid involvesEdge         = "[involves]"
  | otherwise                 = brackets (ppEdgeId e)

-- ---------------------------------------------------------------------------
-- Domain-level type labels (for model/system/causal graphs typed over domain)

-- | Build type-annotation renderers for graphs typed over a given domain model.
mkDomainTypeLabels :: DomainModel -> (NodeId -> Doc ann, EdgeId -> Doc ann)
mkDomainTypeLabels dm = (ppDomainNodeType, ppDomainEdgeType)
  where
    h = fibMap (domainGraph dm)
    ppDomainNodeType dn = ppNodeId dn <+> ppCoreKind (lhObj h dn)
    ppDomainEdgeType de = ppEdgeId de <+> ppCoreEdgeKind (lhArr h de)

-- ---------------------------------------------------------------------------
-- Public pretty-printers

-- | The fixed core model of "Spyderisk.Model.Core".
ppCore :: Doc ann
ppCore = ppTypedGraph ppNodeId ppCoreKind ppEdgeId ppCoreEdgeKind anchoredCore

-- | A domain graph, each element annotated with its core kind.
ppDomainModel :: DomainModel -> Doc ann
ppDomainModel dm =
  ppTypedGraph ppNodeId ppCoreKind ppEdgeId ppCoreEdgeKind (domainGraph dm)

-- | __A model, each element annotated with its domain type.__  Generalised
-- beyond 'SystemModel': 'ppTypedGraph' reads only the graph's own typing
-- morphism, so this renders a narrow
-- 'Spyderisk.Model.System.TangibleModel'\/'Spyderisk.Model.System.StructuralModel'\/'CausalModel'
-- exactly as it renders a full 'SystemModel'.
ppModelGraph :: DomainModel -> FiberedTypedGraph t -> Doc ann
ppModelGraph dm mg = ppTypedGraph ppNodeId ppNT ppEdgeId ppET mg
  where (ppNT, ppET) = mkDomainTypeLabels dm

-- | A causal model.  The same rendering as 'ppModelGraph'.
ppCausalModel :: DomainModel -> CausalModel -> Doc ann
ppCausalModel = ppModelGraph

-- | A generation rule, with both sides annotated by domain type.
ppModelRule :: DomainModel -> ModelRule -> Doc ann
ppModelRule dm rule = ppRule ppNodeId ppNT ppEdgeId ppET rule
  where (ppNT, ppET) = mkDomainTypeLabels dm

-- | A probability, to three decimal places.
ppProb :: Double -> Doc ann
ppProb p = pretty (showFFloat (Just 3) p "")

-- ---------------------------------------------------------------------------
-- Rendering

-- | Lay a document out at the default width and render it to a 'String'.
renderPretty :: Doc ann -> String
renderPretty = renderString . layoutPretty defaultLayoutOptions
