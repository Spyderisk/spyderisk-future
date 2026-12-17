{-# LANGUAGE OverloadedStrings #-}

-- | __Rendering quivers.__  Object and arrow identities are opaque to this
-- module, so every entry point takes the label renderers as arguments.
--
-- "Math.PQuiver.Pretty" adds the preorders, and "Math.TypedGraph.Pretty"
-- adds the typing morphism.
module Math.Quiver.Pretty
  ( ppQuiver
  , ppQuiverHom
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Prettyprinter

import Math.FinMap (FinMap, apply)
import Math.Quiver.Internal (Quiver(qObjects, qArrows), QuiverHom(..))

-- | Pretty-print a quiver with caller-supplied label renderers.
ppQuiver :: (o -> Doc ann) -> (a -> Doc ann) -> Quiver o a -> Doc ann
ppQuiver ppO ppA q = vsep
  [ "Nodes" <+> parens (pretty (Set.size (qObjects q))) <> ":"
  , indent 2 nodeSection
  , "Edges" <+> parens (pretty (Map.size (qArrows q))) <> ":"
  , indent 2 edgeSection
  ]
  where
    nodes = Set.toList (qObjects q)
    edges = Map.toList (qArrows q)
    nodeSection
      | null nodes = "(none)"
      | otherwise  = vsep (map ppO nodes)
    edgeSection
      | null edges = "(none)"
      | otherwise  = vsep [ ppA e <> ":" <+> ppO s <+> "-->" <+> ppO t
                           | (e, (s, t)) <- edges ]

-- | Pretty-print a quiver homomorphism: source, target, and both maps.
ppQuiverHom
  :: (FinMap m, Ord o, Ord a)
  => (o -> Doc ann) -> (a -> Doc ann) -> QuiverHom m o a -> Doc ann
ppQuiverHom ppO ppA h = vsep
  [ "Source:"
  , indent 2 (ppQuiver ppO ppA (qhSrc h))
  , "Target:"
  , indent 2 (ppQuiver ppO ppA (qhTrg h))
  , "NodeMap:"
  , indent 2 $ vsep
      [ ppO n <+> "|->" <+> ppO n'
      | n <- Set.toList (qObjects (qhSrc h))
      , Just n' <- [apply n (qhObjMap h)]
      ]
  , "EdgeMap:"
  , indent 2 $ vsep
      [ ppA e <+> "|->" <+> ppA e'
      | e <- Map.keys (qArrows (qhSrc h))
      , Just e' <- [apply e (qhArrMap h)]
      ]
  ]
