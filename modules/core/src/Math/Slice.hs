-- | __The slice category \(C/T\)__, which is what \"typed over\" means.
--
-- An object of \(C/T\) is a morphism \(t : G \to T\) of \(C\) — a graph
-- together with an assignment of a type to each of its elements.  A morphism
-- from \(t_G\) to \(t_H\) is a morphism \(f : G \to H\) of \(C\) making
--
-- \[ t_H \circ f = t_G \]
--
-- commute; that triangle is checked by 'Math.Category.commutes' wherever one is
-- built.
--
-- Only the object half is represented here.  'SliceObj' is what
-- "Math.TypedGraph" is built on, and 'restrictSlice' is the one slice operation
-- it needs: cutting a typed graph down to the part of its type graph that a
-- sub-model names.  Morphisms of \(C/T\) are not reified — the code works with
-- the underlying morphism of \(C\) and checks the triangle where it matters.
--
-- __Remark.__ Every level of the model hierarchy is an object of some slice:
-- a domain graph is typed over the core model, a system model over its
-- domain.  See "Spyderisk.Model.Core" and "Spyderisk.Model.System".
module Math.Slice
  ( -- * Objects of a slice category
    SliceObj(..)
    -- * Slice operations
  , restrictSlice
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Quiver.Internal
  ( Quiver(qObjects, qArrows)
  , QuiverHom(..)
  , qhSrc
  , unsafeMkQuiver
  )
import Math.FinMap (FinMap(..))

-- | An object in the slice category @C/T@: a morphism @t : G -> T@ in @C@.
newtype SliceObj m = SliceObj { sliceMap :: m } deriving (Eq, Show)

-- | Restrict a slice object to elements whose type image lands in @sBase@.
-- Keeps a node/edge in the source iff its type lies in @sBase@.
-- Returns a plain forward-map slice; callers requiring fiber maps should
-- apply 'Math.TypedGraph.mkFiberedHom' to the result.
--
-- __Cost.__  \(O(n \log n)\) for \(n\) elements of the source: one
-- 'corestrict' pass over each of the two maps, each membership test costing
-- \(O(\log |T|)\).
restrictSlice
  :: (Ord ni, Ord ei, FinMap m)
  => Quiver ni ei
  -> SliceObj (QuiverHom m ni ei)
  -> SliceObj (QuiverHom m ni ei)
restrictSlice sBase (SliceObj h) = SliceObj (QuiverHom g' sBase nm em)
  where
    g  = qhSrc h
    nm = corestrict (`Set.member` qObjects sBase) (qhObjMap h)
    em = corestrict (`Map.member` qArrows  sBase) (qhArrMap h)
    g' = unsafeMkQuiver (Set.fromList (domain nm))
                        (Map.fromList [(e, qArrows g Map.! e) | e <- domain em])
