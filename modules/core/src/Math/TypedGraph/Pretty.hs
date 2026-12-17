{-# LANGUAGE OverloadedStrings #-}

-- | __Rendering typed graphs and rules.__  A typed graph is a morphism into a
-- type graph, so rendering one means rendering both the graph and, per
-- element, the type it is sent to; the caller supplies the renderer for type
-- annotations.
--
-- __Remark.__ "Spyderisk.Model.Pretty" builds those annotation renderers for
-- graphs typed over a domain model.
module Math.TypedGraph.Pretty
  ( ppTypedGraph
  , ppRule
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Prettyprinter

import Math.Preorder (toList)
import Math.TypedGraph
  ( FinMap
  , NodeId(..), EdgeId(..)
  , TypedGraph, fibMap
  , PQuiver(..), qObjects, qArrows
  , LaxQuiverHom(..), lhObj, lhArr
  )
import Math.TypedGraph.Rewrite (Rule, lhs, rhs)

-- | Pretty-print a typed graph with caller-supplied label renderers.
-- Each node is shown as @nodeId : typeAnnotation@; each edge as
-- @edgeId: src --> tgt [typeAnnotation]@.  The source ISA preorder is
-- appended if non-trivial.
ppTypedGraph
  :: FinMap m
  => (NodeId -> Doc ann)  -- ^ render the node's own ID
  -> (NodeId -> Doc ann)  -- ^ render the node's type (what it maps to)
  -> (EdgeId -> Doc ann)  -- ^ render the edge's own ID
  -> (EdgeId -> Doc ann)  -- ^ render the edge's type
  -> TypedGraph m t
  -> Doc ann
ppTypedGraph ppN ppNT ppE ppET tg = vsep (parts ++ isaSection)
  where
    h     = fibMap tg
    base  = pqBase (lhSrc h)
    nodes = Set.toList (qObjects base)
    edges = Map.toList (qArrows base)
    nodeSection
      | null nodes = "(none)"
      | otherwise  = vsep [ ppN n <+> ":" <+> ppNT (lhObj h n) | n <- nodes ]
    edgeSection
      | null edges = "(none)"
      | otherwise  = vsep
          [ ppE e <> ":" <+> ppN s <+> "-->" <+> ppN t
            <+> brackets (ppET (lhArr h e))
          | (e, (s, t)) <- edges
          ]
    parts =
      [ "Nodes" <+> parens (pretty (length nodes)) <> ":"
      , indent 2 nodeSection
      , "Edges" <+> parens (pretty (length edges)) <> ":"
      , indent 2 edgeSection
      ]
    isaSection = case toList (pqOrder (lhSrc h)) of
      [] -> []
      ps -> [ "ISA:"
            , indent 2 $ vsep [ ppN c <+> "<=" <+> ppN p | (c, p) <- ps ]
            ]

-- | Pretty-print a rewrite rule: LHS graph then RHS graph.
ppRule
  :: FinMap m
  => (NodeId -> Doc ann)
  -> (NodeId -> Doc ann)
  -> (EdgeId -> Doc ann)
  -> (EdgeId -> Doc ann)
  -> Rule m t
  -> Doc ann
ppRule ppN ppNT ppE ppET rule = vsep
  [ "LHS:"
  , indent 2 (ppTypedGraph ppN ppNT ppE ppET (lhs rule))
  , "RHS:"
  , indent 2 (ppTypedGraph ppN ppNT ppE ppET (rhs rule))
  ]
