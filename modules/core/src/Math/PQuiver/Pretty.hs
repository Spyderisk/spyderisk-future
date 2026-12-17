{-# LANGUAGE OverloadedStrings #-}

-- | __Rendering preordered quivers.__  As "Math.Quiver.Pretty", with the
-- @IS-A@ preorders printed alongside — and omitted entirely when they are
-- trivial, so that a subtype-free model reads exactly as an untyped one.
module Math.PQuiver.Pretty
  ( ppPreorder
  , ppPQuiver
  , ppLaxQuiverHom
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Prettyprinter

import Math.FinMap (FinMap, apply)
import Math.Preorder (Preorder, toList)
import Math.PQuiver (PQuiver(..), LaxQuiverHom(..))
import Math.Quiver.Internal (qObjects, qArrows)
import Math.Quiver.Pretty (ppQuiver)

-- | Pretty-print a preorder as strict @child <= parent@ pairs.
-- Returns 'mempty' for the trivial (equality) preorder.
ppPreorder :: (a -> Doc ann) -> Preorder a -> Doc ann
ppPreorder ppA order = case toList order of
  [] -> mempty
  ps -> vsep
    [ "ISA:"
    , indent 2 $ vsep [ ppA c <+> "<=" <+> ppA p | (c, p) <- ps ]
    ]

-- | Pretty-print a preordered quiver; the ISA section is omitted when trivial.
ppPQuiver :: (o -> Doc ann) -> (a -> Doc ann) -> PQuiver o a -> Doc ann
ppPQuiver ppO ppA (PQuiver base order _) = case toList order of
  [] -> ppQuiver ppO ppA base
  _  -> vsep [ppQuiver ppO ppA base, ppPreorder ppO order]

-- | Pretty-print a lax quiver homomorphism: source, target PQuivers and maps.
ppLaxQuiverHom
  :: (FinMap m, Ord o, Ord a)
  => (o -> Doc ann) -> (a -> Doc ann) -> LaxQuiverHom m o a -> Doc ann
ppLaxQuiverHom ppO ppA h = vsep
  [ "Source:"
  , indent 2 (ppPQuiver ppO ppA (lhSrc h))
  , "Target:"
  , indent 2 (ppPQuiver ppO ppA (lhTrg h))
  , "NodeMap:"
  , indent 2 $ vsep
      [ ppO n <+> "|->" <+> ppO n'
      | n <- Set.toList (qObjects (pqBase (lhSrc h)))
      , Just n' <- [apply n (lhObjMap h)]
      ]
  , "EdgeMap:"
  , indent 2 $ vsep
      [ ppA e <+> "|->" <+> ppA e'
      | e <- Map.keys (qArrows (pqBase (lhSrc h)))
      , Just e' <- [apply e (lhArrMap h)]
      ]
  ]
