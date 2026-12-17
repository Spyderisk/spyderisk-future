{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE PolyKinds #-}
{-# LANGUAGE KindSignatures #-}

-- | __The concrete graphs everything else is built on.__  A 'TypedGraph' is a
-- graph together with a lax morphism into a type graph: an object of the slice
-- category of "Math.Slice", with the subtyping of "Math.PQuiver".
--
-- This module fixes the identifier types ('NodeId', 'EdgeId') and re-exports
-- the general machinery specialised to them, so that a caller needs one import
-- rather than five.
--
-- Typing composes: a graph typed over a type graph that is itself typed over
-- a further graph is, by composing the two morphisms, typed over that
-- further graph too.
--
-- == Choosing a representation
--
-- The @m@ parameter is the map representation of the typing morphism, and it
-- is a performance choice, not a semantic one:
--
-- @
--   SimpleTypedGraph    PlainMap    fiber queries O(n)
--   FiberedTypedGraph   FiberMap    fiber queries O(log n)
-- @
--
-- Matching asks for fibers — /which nodes have this type/ — once per pattern
-- node per attempt, so rewriting runs against 'FiberedTypedGraph';
-- 'toFiberedTypedGraph' converts, in \(O(|G|)\).
--
-- __Remark.__ The model hierarchy is built from this composition: a domain
-- graph is typed over the core model ("Spyderisk.Model.Core"), and a system
-- model is typed over the domain graph ("Spyderisk.Model.Domain",
-- "Spyderisk.Model.System").
module Math.TypedGraph
  ( -- * Graph ID types
    NodeId(..)
  , EdgeId(..)
    -- * Type aliases
  , Graph
  , Hom
  , InjHom
  , FiberedHom
    -- * Re-exports from Quiver (structural accessors)
  , Quiver
  , qObjects
  , qArrows
  , QuiverHom(..)   -- also exports qhSrc, qhTrg, qhObjMap, qhArrMap
  , qhObj, qhArr
  , mkInjQuiverHom
  , mkQuiver
  , mkQuiverHom
    -- * Re-exports from Math.FinMap
  , FinMap
      ( empty, extend, apply, preimage
      , compose
      , restrict, corestrict
      , size, domain, codomain
      -- Conversions between representations:
      , asPlain, fibered, asInjective
      )
  , PlainMap   -- opaque; use FinMap operations
  , FiberMap   -- opaque; use FinMap operations
  , InjMap     -- opaque; use FinMap operations
  , fromList, singleton, member
    -- * Re-exports from Math.PQuiver
  , LaxQuiverHom(..)  -- also exports lhSrc, lhTrg, lhObjMap, lhArrMap
  , PQuiver(..)       -- also exports pqBase, pqOrder
  , fromStrictHom, toStrictHom
  , lhObj, lhArr
    -- * Hom conversions (representation boundaries)
  , toPlainHom
  , mkFiberedHom
    -- * Extend a typing morphism with fresh elements
  , extendWithNode
  , extendWithEdge
    -- * Constraint synonym
  , GraphHom
    -- * Typed graph
  , TypedGraph(..)
  , SimpleTypedGraph
  , FiberedTypedGraph
  , IsTypedGraph(TypeOf, tgBase, tgTyping, tgTypeGraph, tgPreorder, tgArrPreorder)
  , Tagged(..)
  , terminalGraph
  , terminalMor
  , mkTypedGraph
  , mkFiberedTypedGraph
  , toFiberedTypedGraph
  , setSourcePreorder
  , setSourceArrowPreorder
    -- * Slice bridge
  , asSlice
  , fromSlice
    -- * Subgraph inclusion (proof token for cartesianLift)
  , SubgraphOf
  , getSubgraph
  , mkSubgraphOf
  , inducedSubgraphOf
  , subgraphTrans
    -- * Fibre operations
  , cartesianLift
  , inducedSubgraph
    -- * Typed node annotation
  , AnnotationDomain(..)
  , NodeAnnotation(..)
    -- * Validity
  , isValidHom
  , isTypePreserving
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Maybe (isJust, fromMaybe)

import Math.Quiver.Internal
  ( Quiver(qObjects, qArrows), QuiverHom(..)
  , qhObj, qhArr
  , addObject, addArrow
  , mkQuiver, unsafeMkQuiver, mkQuiverHom
  , mkInjQuiverHom
  , terminalQuiver
  )
import Math.FinMap
  ( FinMap(..)
  , PlainMap
  , FiberMap
  , InjMap
  , fromList, singleton, member
  )
import Math.Category (commutes)
import Math.Slice (SliceObj(..), restrictSlice)
import Math.PQuiver
  ( LaxQuiverHom(..)
  , PQuiver(..)
  , fromStrictHom, toStrictHom
  , lhObj, lhArr
  )
import Math.Preorder (Preorder, trivialPreorder, restrictPreorder)

-- ---------------------------------------------------------------------------
-- Uniform ID types

-- | A node identity.  Names are structural, not positional: 'Math.TypedGraph.Fresh.freshNodeFrom'
-- derives a new one by suffixing an existing one, so an identifier records
-- where the node came from.
newtype NodeId = NodeId String deriving (Eq, Ord, Show)

-- | An edge identity, on the same footing as 'NodeId'.
newtype EdgeId = EdgeId String deriving (Eq, Ord, Show)

-- | A graph: graph only.
type Graph = Quiver NodeId EdgeId

-- | A plain graph homomorphism (PlainMap-based forward lookup).
type Hom = QuiverHom PlainMap NodeId EdgeId

-- | An injective graph homomorphism (InjMap-based, with stored left inverse).
type InjHom = QuiverHom InjMap NodeId EdgeId

-- | A graph homomorphism with pre-computed fiber maps (O(log n) inverse queries).
type FiberedHom = QuiverHom FiberMap NodeId EdgeId

-- ---------------------------------------------------------------------------
-- Hom conversions (representation boundaries)

-- | Convert any hom to a plain 'Hom' by extracting the forward maps.
-- Use only at representation boundaries (e.g. equality checks via 'commutes').
toPlainHom :: FinMap m => QuiverHom m NodeId EdgeId -> Hom
toPlainHom h = QuiverHom (qhSrc h) (qhTrg h)
    (asPlain (qhObjMap h))
    (asPlain (qhArrMap h))

-- | Build a 'FiberedHom' from any hom, computing fiber maps.  O(|G|).
-- Identity on the map component when @m ~ FiberMap@.
mkFiberedHom :: FinMap m => QuiverHom m NodeId EdgeId -> FiberedHom
mkFiberedHom h = QuiverHom (qhSrc h) (qhTrg h)
    (fibered (qhObjMap h))
    (fibered (qhArrMap h))

-- ---------------------------------------------------------------------------
-- Extend a typing morphism with fresh elements

-- | Extend the source with a fresh node @n@ typed to @typeN@.
-- The caller is responsible for the uniqueness of @n@.
extendWithNode
  :: FinMap m
  => NodeId -> NodeId
  -> LaxQuiverHom m NodeId EdgeId -> LaxQuiverHom m NodeId EdgeId
extendWithNode n typeN h =
  let src  = lhSrc h
      src' = src { pqBase = fromMaybe (error "extendWithNode: duplicate node") $
                               addObject n (pqBase src) }
  in h { lhSrc = src', lhObjMap = extend n typeN (lhObjMap h) }

-- | Extend the source with a fresh edge @e@ (with endpoints @s@, @t@) typed to @typeE@.
-- The caller is responsible for the uniqueness of @e@, and @s@, @t@ must already be present.
extendWithEdge
  :: FinMap m
  => EdgeId -> NodeId -> NodeId -> EdgeId
  -> LaxQuiverHom m NodeId EdgeId -> LaxQuiverHom m NodeId EdgeId
extendWithEdge e s t typeE h =
  let src  = lhSrc h
      src' = src { pqBase = fromMaybe (error "extendWithEdge: duplicate edge or missing endpoint") $
                               addArrow e s t (pqBase src) }
  in h { lhSrc = src', lhArrMap = extend e typeE (lhArrMap h) }

-- ---------------------------------------------------------------------------
-- Constraint synonym

-- | Shorthand for the constraint that @m@ is a valid map type for the concrete
-- graph ID types.  All typed-graph operations require this.
type GraphHom m = FinMap m

-- ---------------------------------------------------------------------------
-- Typed graph

-- | A graph typed over a type graph @t@: a base graph with a lax typing
-- morphism to @t@, carrying the full structure of @t@.
--
-- The lax morphism 'fibMap' carries a source preorder (the graph's own ISA
-- hierarchy) and a target preorder (the type graph's ISA hierarchy), enabling
-- subtype-aware typing where @child ≤ parent@ in the target allows a node
-- mapped to @child@ to satisfy a pattern requiring @parent@.
--
-- The @m@ parameter determines how the typing morphism is stored:
-- use 'SimpleTypedGraph' (= 'TypedGraph' 'PlainMap') for a plain forward map, or
-- 'FiberedTypedGraph' (= 'TypedGraph' 'FiberMap') for O(log n) fiber
-- queries during rewriting.
data TypedGraph m t = TypedGraph
  { fibMap :: LaxQuiverHom m NodeId EdgeId   -- ^ the lax typing morphism (G,≤_G) → (T,≤_T)
  , fibTgt :: t                              -- ^ the full structure of the type graph T
  }

-- | A typed graph with a plain forward typing morphism.
type SimpleTypedGraph  t = TypedGraph PlainMap t

-- | A typed graph with pre-computed fiber maps (O(log n) fiber queries).
type FiberedTypedGraph t = TypedGraph FiberMap t

-- | The terminal graph: one node, one self-loop.
terminalGraph :: Graph
terminalGraph = terminalQuiver (NodeId "_") (EdgeId "_")

-- | The unique morphism from a graph into 'terminalGraph' — the universal
-- property of a terminal object, and the only one this codebase uses.
--
-- Uniqueness is immediate: 'terminalGraph' has one node and one arrow, so
-- there is exactly one map on each of the two carriers.  This is what makes
-- \"typed over the terminal graph\" mean \"untyped\", and it is how
-- 'Spyderisk.Model.Core.anchoredCore' is anchored.
--
-- \(O(n \log n)\) for \(n\) elements: one 'fromList' over each carrier.
terminalMor :: Graph -> Hom
terminalMor g = QuiverHom g terminalGraph
  (fromList [(n, NodeId "_") | n <- Set.toList (qObjects g)])
  (fromList [(e, EdgeId "_") | e <- Map.keys (qArrows g)])


-- | Uninhabited witness used to seal 'IsTypedGraph'. Not exported.
data Sealed = Sealed

-- | Things that can serve as the target of a typed graph.
--
-- Sealed: only two instances — @()@ (terminal) and @TypedGraph m t@
-- (recursive). External instances are impossible because '_seal' returns
-- the unexported 'Sealed' type.
class IsTypedGraph t where
  _seal       :: t -> Sealed
  type TypeOf t
  tgBase      :: t -> Graph
  tgTyping    :: t -> Hom
  tgTypeGraph :: t -> TypeOf t
  -- | The ISA preorder on the nodes of this graph, for use when another
  -- graph is typed over it.  Derived from the source PQuiver of 'fibMap'.
  tgPreorder  :: t -> Preorder NodeId
  -- | The type graph's arrow subtyping; see 'Math.PQuiver.PQuiver'.
  tgArrPreorder :: t -> Preorder EdgeId

instance IsTypedGraph () where
  _seal       _ = Sealed
  type TypeOf () = ()
  tgBase      () = terminalGraph
  tgTyping    () = QuiverHom terminalGraph terminalGraph
                    (singleton (NodeId "_") (NodeId "_"))
                    (singleton (EdgeId "_") (EdgeId "_"))
  tgTypeGraph () = ()
  tgPreorder  () = trivialPreorder
  tgArrPreorder () = trivialPreorder

instance (GraphHom m, IsTypedGraph t) => IsTypedGraph (TypedGraph m t) where
  _seal       _ = Sealed
  type TypeOf (TypedGraph m t) = t
  tgBase      = pqBase . lhSrc . fibMap
  tgTyping    = toPlainHom . toStrictHom . fibMap
  tgTypeGraph = fibTgt
  tgPreorder  = pqOrder . lhSrc . fibMap
  tgArrPreorder = pqArrOrder . lhSrc . fibMap

-- | __A typed graph, wearing a phantom label.__ @'Tagged' tag t@ has exactly
-- the structure of @t@ — every 'IsTypedGraph' method delegates straight
-- through — and is nonetheless a genuinely different /type/ whenever @tag@
-- differs, the same way "Spyderisk.Model.Sort"'s @Nid (s :: Sort)@ tags an
-- identifier without changing its representation.
--
-- __Why this needs to live here.__ 'IsTypedGraph' is sealed — @_seal@
-- returns the unexported 'Sealed', so no instance can be written outside
-- this module — because an uncontrolled instance could break the invariants
-- @tgBase@/@tgTyping@/@tgPreorder@ are trusted to satisfy. A tag changes
-- none of them: it borrows @t@'s instance entirely, so it cannot be where an
-- invariant breaks. This is the one place that can be shown, which is why
-- the wrapper is declared beside the seal rather than asked for from outside
-- it.
--
-- __What it is for.__ Two graphs that are, underneath, the same shape —
-- @'TypedGraph' 'PlainMap' ()@, say — need separate types when a caller must
-- not confuse one for the other: 'Math.TypedGraph.Union.union' builds one
-- from parts that should never again be mistaken for the whole. Tag each
-- part with a distinct promoted type and they stop being interchangeable,
-- without 'Math.TypedGraph.Union' or this module needing to know what the
-- tags mean.
newtype Tagged (tag :: k) t = Tagged { untag :: t }

instance IsTypedGraph t => IsTypedGraph (Tagged tag t) where
  _seal       _            = Sealed
  type TypeOf (Tagged tag t) = TypeOf t
  tgBase        (Tagged x) = tgBase x
  tgTyping      (Tagged x) = tgTyping x
  tgTypeGraph   (Tagged x) = tgTypeGraph x
  tgPreorder    (Tagged x) = tgPreorder x
  tgArrPreorder (Tagged x) = tgArrPreorder x

-- | Construct a typed graph, checking that the morphism's target base graph
-- matches the base of the type graph.
mkTypedGraph
  :: (GraphHom m, IsTypedGraph t)
  => LaxQuiverHom m NodeId EdgeId -> t -> Maybe (TypedGraph m t)
mkTypedGraph h tgt
  | pqBase (lhTrg h) == tgBase tgt = Just (TypedGraph h tgt)
  | otherwise                       = Nothing

-- | Convenience: build a 'FiberedTypedGraph' from a plain 'Hom'.
-- The source gets 'trivialPreorder'; the target gets @tgPreorder tgt@ so that
-- the type graph's ISA preorder is visible to subtype-aware matching.
mkFiberedTypedGraph :: IsTypedGraph t => Hom -> t -> Maybe (FiberedTypedGraph t)
mkFiberedTypedGraph h tgt = mkTypedGraph h' tgt
  where
    h' = LaxQuiverHom
           (PQuiver (qhSrc h) trivialPreorder trivialPreorder)
           (PQuiver (tgBase tgt) (tgPreorder tgt) (tgArrPreorder tgt))
           (fibered (qhObjMap h))
           (fibered (qhArrMap h))

-- | Convert any typed graph to a 'FiberedTypedGraph'.  O(|G|).
-- No-op on the map component when @m ~ FiberMap@.  Preorders are preserved.
toFiberedTypedGraph :: FinMap m => TypedGraph m t -> FiberedTypedGraph t
toFiberedTypedGraph (TypedGraph h tgt) = TypedGraph h' tgt
  where
    h' = LaxQuiverHom (lhSrc h) (lhTrg h)
                      (fibered (lhObjMap h)) (fibered (lhArrMap h))

-- | Replace the source preorder stored in a typed graph's typing morphism.
--
-- __Remark.__ Used by 'Spyderisk.Model.Domain.mkDomainModel' to embed the
-- computed ISA preorder after construction.
setSourcePreorder :: Preorder NodeId -> TypedGraph m t -> TypedGraph m t
setSourcePreorder order (TypedGraph h tgt) = TypedGraph h' tgt
  where
    src' = (lhSrc h) { pqOrder = order }
    h'   = h { lhSrc = src' }

-- | As 'setSourcePreorder', for the __arrow__ subtyping.
--
-- __Remark.__ Used by 'Spyderisk.Model.Domain.mkDomainModel' to embed the
-- domain's declared relationship subtyping (@from@ and @to@ are kinds of
-- @with@).
setSourceArrowPreorder :: Preorder EdgeId -> TypedGraph m t -> TypedGraph m t
setSourceArrowPreorder order (TypedGraph h tgt) = TypedGraph h' tgt
  where
    src' = (lhSrc h) { pqArrOrder = order }
    h'   = h { lhSrc = src' }

-- ---------------------------------------------------------------------------
-- Slice bridge

-- | Expose the underlying strict typing hom as a slice object.
-- Preorder information is dropped; use 'mkFiberedTypedGraph' when it matters.
asSlice :: TypedGraph m t -> SliceObj (QuiverHom m NodeId EdgeId)
asSlice = SliceObj . toStrictHom . fibMap

-- | Wrap a strict hom slice with a type annotation.
-- Source and target preorders default to trivial; use 'mkFiberedTypedGraph'
-- when the target preorder should reflect the type graph's ISA hierarchy.
fromSlice :: SliceObj (QuiverHom m NodeId EdgeId) -> t -> TypedGraph m t
fromSlice s tgt = TypedGraph (fromStrictHom (sliceMap s)) tgt

-- | Proof token that @s@ is a valid restriction target for a 'TypedGraph' m t@,
-- i.e. the base of @s@ is a subgraph of the base of @t@'s type graph.
-- Construct with 'mkSubgraphOf'; compose with 'subgraphTrans'.
newtype SubgraphOf t s = SubgraphOf
  { getSubgraph :: s   -- ^ The restriction target the token vouches for.
  }

-- | Verify the subgraph relationship and record it.
-- Checks that the base of @child@ is a subgraph of the base of @parent@'s
-- type graph (not @parent@'s own base), enabling cross-level restrictions.
mkSubgraphOf
  :: (IsTypedGraph s, GraphHom m, IsTypedGraph t)
  => TypedGraph m t -> s -> Maybe (SubgraphOf t s)
mkSubgraphOf parent child
  | isSubgraphOf (tgBase child) (tgBase (tgTypeGraph parent)) = Just (SubgraphOf child)
  | otherwise                                                  = Nothing

-- | If @s@ is a restriction target for @t@, and @t@ is a restriction target
-- for @u@, then @s@ is a restriction target for @u@.
subgraphTrans :: SubgraphOf t s -> SubgraphOf u t -> SubgraphOf u s
subgraphTrans (SubgraphOf s) _ = SubgraphOf s

-- | Build a 'SubgraphOf' proof by predicate restriction.
-- Safe by construction: 'inducedSubgraph' always returns a subgraph.
inducedSubgraphOf
  :: (GraphHom m, IsTypedGraph t)
  => TypedGraph m t -> (NodeId -> Bool) -> (EdgeId -> Bool)
  -> SubgraphOf (TypedGraph m t) (TypedGraph m t)
inducedSubgraphOf tg nodePred edgePred =
  SubgraphOf (inducedSubgraph nodePred edgePred tg)

isSubgraphOf :: Graph -> Graph -> Bool
isSubgraphOf sub super =
  Set.isSubsetOf (qObjects sub) (qObjects super) &&
  Map.isSubmapOf (qArrows sub) (qArrows super)

-- ---------------------------------------------------------------------------
-- Fibre operations

-- | Cartesian lift: restrict @tg@ to elements whose type lies in @s@.
-- The result carries @tgPreorder s@ as the target preorder, so that
-- subtype-aware matching relative to @s@ works correctly.
cartesianLift
  :: (GraphHom m, IsTypedGraph s)
  => SubgraphOf t s -> TypedGraph m t -> SubgraphOf t (FiberedTypedGraph s)
cartesianLift (SubgraphOf s) tg =
  SubgraphOf (TypedGraph laxH s)
  where
    restricted = restrictSlice (tgBase s) (asSlice tg)
    h          = sliceMap restricted
    laxH       = LaxQuiverHom
                   (PQuiver (qhSrc h) trivialPreorder trivialPreorder)
                   (PQuiver (tgBase s) (tgPreorder s) (tgArrPreorder s))
                   (fibered (qhObjMap h))
                   (fibered (qhArrMap h))


-- | Restrict a typed graph to elements satisfying the given predicates.
-- An edge is kept only if it passes @edgePred@ AND both its endpoints pass @nodePred@.
-- The source preorder is restricted to the surviving nodes via 'restrictPreorder'.
inducedSubgraph
  :: (GraphHom m, IsTypedGraph t)
  => (NodeId -> Bool)
  -> (EdgeId -> Bool)
  -> TypedGraph m t
  -> TypedGraph m t
inducedSubgraph nodePred edgePred tg =
  let h      = fibMap tg
      src    = lhSrc h
      g      = pqBase src
      nm     = restrict nodePred (lhObjMap h)
      nodes' = Set.fromList (domain nm)
      arrs'  = Map.filterWithKey
                 (\e (esrc, etgt) ->
                    edgePred e && Set.member esrc nodes' && Set.member etgt nodes')
                 (qArrows g)
      g'     = unsafeMkQuiver nodes' arrs'
      src'   = PQuiver g' (restrictPreorder nodes' (pqOrder src)) (pqArrOrder src)
      h'     = LaxQuiverHom src' (lhTrg h) nm
                 (restrict (`Map.member` arrs') (lhArrMap h))
  in TypedGraph h' (tgTypeGraph tg)

-- ---------------------------------------------------------------------------
-- Typed node annotation

-- | A domain of nodes an annotation may be attached to.  @d@ is a phantom tag
-- naming the domain; 'DomainCtx' is whatever deciding membership needs, and
-- 'isMemberOf' decides it.
--
-- Annotations sit /beside/ a graph rather than inside it, so that adding one
-- leaves the typed-graph machinery untouched.
--
-- __Remark.__ "Spyderisk.Model.Domain" is this class's user;
-- "Spyderisk.Likelihood.Input.Grounding" and "Spyderisk.Model.Arity" sit beside a graph
-- in the same style without going through it, because their keys are model
-- elements of every kind rather than one named domain.
class AnnotationDomain d where
  type DomainCtx d
  isMemberOf :: DomainCtx d -> NodeId -> Bool

-- | Values of type @a@ attached to nodes of domain @d@.  Nodes outside the
-- domain are absent rather than defaulted.
newtype NodeAnnotation d a = NodeAnnotation
  { annValues :: Map NodeId a
  }
  deriving (Show, Eq)

-- ---------------------------------------------------------------------------
-- Validity

-- | Does the morphism actually preserve endpoints?  \(O(|G| \log |G|)\):
-- 'mkQuiverHom' rechecks every arrow of the source.
isValidHom :: Hom -> Bool
isValidHom h = isJust (mkQuiverHom (qhSrc h) (qhTrg h) (qhObjMap h) (qhArrMap h))

-- | Check the triangle condition @t_G = t_H ∘ f@ for a type-preserving morphism.
isTypePreserving
  :: (GraphHom m1, GraphHom m2)
  => TypedGraph m1 t -> Hom -> TypedGraph m2 t -> Bool
isTypePreserving src f trg =
  commutes [f, toPlainHom (toStrictHom (fibMap trg))]
           [toPlainHom (toStrictHom (fibMap src))]

