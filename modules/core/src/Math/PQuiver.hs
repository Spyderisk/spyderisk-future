-- | __Subtyping__: quivers preordered on both nodes and arrows, and the lax
-- homomorphisms between them.
--
-- A 'PQuiver' is a 'Math.Quiver.Quiver' plus two 'Math.Preorder.Preorder's, one on nodes
-- and one on arrows.  A 'LaxQuiverHom' into it may land on a /subtype/ of the
-- declared endpoint instead of hitting it exactly.
--
-- The two preorders are independent data: the arrow order is not induced by
-- the node order, and is constrained only by the refinement law of
-- 'PQuiver'.
--
-- With trivial preorders on both, a lax homomorphism /is/ a strict one:
-- 'fromStrictHom' and 'toStrictHom' witness that, and 'trivialPQuiver' builds
-- the embedding.  So the subtype-free case costs nothing.
--
-- __Laws.__  The refinement law of 'PQuiver' (checked by 'refinesEndpoints'),
-- and monotonicity and lax endpoints for 'LaxQuiverHom' (checked by
-- 'isValidLaxHom' and enforced by 'mkLaxQuiverHom').  Exercised end to end in
-- "Test.Spyderisk.ArrowSubtypingSpec".
--
-- __Remark.__ Lax endpoints are what let a pattern written against @Space@
-- match an instance of @PrivateSpace@.  Independent arrow preorders are what
-- let a domain give one threat two roles between the same pair of types —
-- @involves:outside@ and @involves:inside@, both threat to @Space@ — since
-- the endpoints alone cannot tell those arrows apart.
module Math.PQuiver
  ( -- * Preordered quiver
    PQuiver(..)
  , refinesEndpoints
  , trivialPQuiver
    -- * Lax quiver homomorphism (Quiv/T for preordered T)
  , LaxQuiverHom(..)
  , lhObj
  , lhArr
  , mkLaxQuiverHom
  , isValidLaxHom
    -- * Conversions
  , fromStrictHom
  , toStrictHom
    -- * Cat instance (category of preordered quivers with lax morphisms)
    -- The instance is available by importing this module.
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Maybe (fromMaybe)

import Math.Category (Cat(..))
import Math.Preorder (Preorder, trivialPreorder, leq, descendants, toList)
import Math.Quiver.Internal
  ( Quiver(qObjects, qArrows)
  , QuiverHom(..)
  )
import Math.FinMap (FinMap(..), empty, extend, compose)

-- ---------------------------------------------------------------------------
-- Preordered quiver

-- | A quiver equipped with a preorder on its nodes __and one on its arrows__.
--
-- @leq (pqOrder q) child parent@ means @child@ IS-A @parent@, and
-- @leq (pqArrOrder q) e' e@ says the same of two arrows.  Lax morphisms into a
-- 'PQuiver' may send a source node to a subtype of the declared endpoint, and
-- likewise an arrow to a subtype arrow, rather than requiring exact matches.
--
-- == The refinement law
--
-- The arrow order must refine the object order:
--
-- @
--   e' ≤ e   ⟹   src(e') ≤ src(e)   and   trg(e') ≤ trg(e)
-- @
--
-- which is what makes \"an arrow subtype is usable wherever its supertype is\"
-- coherent: following @e'@ where @e@ was expected lands in a subtype of where
-- @e@ would have landed.  Checked by 'refinesEndpoints'.
data PQuiver o a = PQuiver
  { pqBase     :: Quiver o a
    -- ^ The underlying directed multigraph.
  , pqOrder    :: Preorder o
    -- ^ @IS-A@ on nodes: @leq pqOrder child parent@.
  , pqArrOrder :: Preorder a
    -- ^ @IS-A@ on arrows, constrained by the refinement law above.
  } deriving (Eq, Show)

-- | Lift a plain quiver to a PQuiver with the trivial (equality) preorders.
-- A 'LaxQuiverHom' from any source into a trivial PQuiver is exactly a strict
-- 'QuiverHom'.
trivialPQuiver :: Quiver o a -> PQuiver o a
trivialPQuiver q = PQuiver q trivialPreorder trivialPreorder

-- | Does the arrow order refine the object order?  See 'PQuiver'.
refinesEndpoints :: (Ord o, Ord a) => PQuiver o a -> Bool
refinesEndpoints (PQuiver base ord arrOrd) =
  and [ leq ord s' s && leq ord t' t
      | (e', e) <- toList arrOrd
      , Just (s', t') <- [Map.lookup e' (qArrows base)]
      , Just (s,  t)  <- [Map.lookup e  (qArrows base)] ]

-- ---------------------------------------------------------------------------
-- Lax quiver homomorphism

-- | A lax quiver homomorphism @f : (G, ≤_G) → (H, ≤_H)@.
--
-- Two conditions must hold (enforced by 'mkLaxQuiverHom'):
--
-- 1. /Monotone/: @x ≤_G y  ⟹  f_obj(x) ≤_H f_obj(y)@
--
-- 2. /Lax edge endpoints/: for every edge @e : s → t@ in @G@,
--    if @f_arr(e) : ts → tt@ in @H@, then
--    @f_obj(s) ≤_H ts@ and @f_obj(t) ≤_H tt@.
--
-- For a trivial source preorder (1) is vacuously true and (2) says the node
-- map is compatible with the edge map up to the target preorder — used for
-- typing morphisms into a type graph with an ISA hierarchy.
data LaxQuiverHom m o a = LaxQuiverHom
  { lhSrc    :: PQuiver o a
  , lhTrg    :: PQuiver o a
  , lhObjMap :: m o o
  , lhArrMap :: m a a
  }

instance (FinMap m, Ord o, Ord a) => Eq (LaxQuiverHom m o a) where
  h1 == h2 =
    lhSrc h1 == lhSrc h2 &&
    lhTrg h1 == lhTrg h2 &&
    all (\o -> lhObj h1 o == lhObj h2 o)
        (Set.toList (qObjects (pqBase (lhSrc h1)))) &&
    all (\a -> lhArr h1 a == lhArr h2 a)
        (Map.keys (qArrows (pqBase (lhSrc h1))))

-- | Apply the node map.
lhObj :: (FinMap m, Ord o) => LaxQuiverHom m o a -> o -> o
lhObj h n = fromMaybe (error "lhObj: node not in source") (apply n (lhObjMap h))

-- | Apply the arrow map.
lhArr :: (FinMap m, Ord a) => LaxQuiverHom m o a -> a -> a
lhArr h e = fromMaybe (error "lhArr: arrow not in source") (apply e (lhArrMap h))

-- | Safe smart constructor.  Returns 'Nothing' if any of the following fail:
-- (1) every source node maps to a node in @pqBase lhTrg@;
-- (2) every source arrow maps to an arrow in @pqBase lhTrg@;
-- (3) the lax edge-endpoint conditions hold;
-- (4) @lhObjMap@ is monotone: @x ≤_{src} y ⟹ f(x) ≤_{trg} f(y)@.
mkLaxQuiverHom
  :: (FinMap m, Ord o, Ord a)
  => PQuiver o a -> PQuiver o a -> m o o -> m a a
  -> Maybe (LaxQuiverHom m o a)
mkLaxQuiverHom src trg fo fa
  | not checkNodes = Nothing
  | not checkEdges = Nothing
  | not checkMono  = Nothing
  | otherwise      = Just (LaxQuiverHom src trg fo fa)
  where
    trgObjs   = qObjects (pqBase trg)
    trgArrows = qArrows  (pqBase trg)
    order     = pqOrder trg

    applyFO n = fromMaybe (error "mkLaxQuiverHom: unmapped node") (apply n fo)

    checkNodes = all (\n -> case apply n fo of
                              Just n' -> Set.member n' trgObjs
                              Nothing -> False)
                     (Set.toList (qObjects (pqBase src)))

    checkEdges = all checkEdge (Map.toList (qArrows (pqBase src)))

    checkEdge (e, (s, t)) = case (apply e fa, apply s fo, apply t fo) of
      (Just e', Just s', Just t') ->
        case Map.lookup e' trgArrows of
          Just (ts, tt) -> leq order s' ts && leq order t' tt
          Nothing       -> False
      _ -> False

    -- Monotonicity: for every (parent, descendant) pair in the source
    -- preorder, the images must preserve the order in the target.
    checkMono =
      all (\(p, ds) ->
            let fp = applyFO p
            in all (\d -> leq order (applyFO d) fp) (Set.toList ds))
          (Map.toList (Map.mapWithKey (\p _ -> descendants (pqOrder src) p)
                        (Map.fromSet (const ()) (qObjects (pqBase src)))))

-- | Predicate version of 'mkLaxQuiverHom'.
isValidLaxHom :: (FinMap m, Ord o, Ord a) => LaxQuiverHom m o a -> Bool
isValidLaxHom h =
  case mkLaxQuiverHom (lhSrc h) (lhTrg h) (lhObjMap h) (lhArrMap h) of
    Just _  -> True
    Nothing -> False

-- ---------------------------------------------------------------------------
-- Conversions

-- | Embed a strict 'QuiverHom' as a lax hom with trivial preorders on both
-- source and target.  Safe: trivial orders make all conditions vacuous or
-- reduce to the strict hom conditions.
fromStrictHom :: QuiverHom m o a -> LaxQuiverHom m o a
fromStrictHom h = LaxQuiverHom
  (trivialPQuiver (qhSrc h))
  (trivialPQuiver (qhTrg h))
  (qhObjMap h)
  (qhArrMap h)

-- | Extract the underlying strict 'QuiverHom', dropping both preorders.
toStrictHom :: LaxQuiverHom m o a -> QuiverHom m o a
toStrictHom h = QuiverHom
  (pqBase (lhSrc h))
  (pqBase (lhTrg h))
  (lhObjMap h)
  (lhArrMap h)

-- ---------------------------------------------------------------------------
-- Cat instance: the category of preordered quivers with lax morphisms

-- | Objects: 'PQuiver o a'.  Morphisms: 'LaxQuiverHom m o a'.
-- Identity: the identity quiver hom, which is monotone (trivially) and
-- satisfies lax edge conditions by reflexivity.
-- Composition: as shown, monotonicity of @g@ propagates the lax condition of
-- @f@ through @g@'s lax condition, giving a valid composite lax hom.
instance (FinMap m, Ord o, Ord a) => Cat (PQuiver o a) (LaxQuiverHom m o a) where
  catId pq = LaxQuiverHom pq pq
    (foldl (\acc n -> extend n n acc) empty (Set.toList (qObjects (pqBase pq))))
    (foldl (\acc e -> extend e e acc) empty (Map.keys  (qArrows  (pqBase pq))))
  catSrc = lhSrc
  catTrg = lhTrg
  catComp f g
    | lhTrg f == lhSrc g = LaxQuiverHom
        { lhSrc    = lhSrc f
        , lhTrg    = lhTrg g
        , lhObjMap = compose (lhObjMap f) (lhObjMap g)
        , lhArrMap = compose (lhArrMap f) (lhArrMap g)
        }
    | otherwise = error "LaxQuiverHom catComp: non-composable"
