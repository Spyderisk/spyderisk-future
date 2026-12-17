-- | __Quivers and their homomorphisms__, with the representation exposed.
--
-- A /quiver/ is a directed multigraph: a set of objects and a set of arrows,
-- each arrow carrying its own identity alongside its endpoints, so two arrows
-- may share a source and a target and stay distinct.  That is the structure
-- every graph in this codebase is built from — see "Math.TypedGraph".
--
-- "Math.Quiver" is the public face of this module and re-exports it with
-- the 'Quiver' constructor sealed.  Import this one only where the unchecked
-- 'unsafeMkQuiver' is genuinely needed; the checked 'mkQuiver' is otherwise
-- the same thing.
--
-- == What is here
--
-- @
--   Quiver, QuiverHom     the objects and morphisms of Quiv
--   the 'Cat' instance    Quiv as a category
--   abstractPushout       the pushout that drives rewriting
-- @
module Math.Quiver.Internal
  ( -- * Quiver (directed multigraph)
    Quiver(qObjects, qArrows)
  , quiverSrc
  , quiverTrg
    -- * Construction
  , emptyQuiver
  , addObject
  , addArrow
  , outArrows
  , inArrows
  , mkQuiver
  , unsafeMkQuiver
    -- * Terminal quiver
  , terminalQuiver
    -- * Quiver homomorphism (parameterised by map type)
  , QuiverHom(..)
  , qhObj
  , qhArr
  , mkQuiverHom
  , addObjMapping
  , addArrMapping
    -- * Injective homomorphism
  , mkInjQuiverHom
    -- * Abstract pushout
  , abstractPushout
    -- * Cat instance: the category of quivers with fixed ID types
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Maybe (fromMaybe)

import Math.Category (Cat(..))
import Math.FinMap
  ( FinMap(..)
  , InjMap
  )

-- ---------------------------------------------------------------------------
-- Quiver

-- | A quiver: the category-theoretic name for a directed multigraph.
--
-- __Invariant.__  Every endpoint in 'qArrows' is a member of 'qObjects'.
-- 'mkQuiver' and 'addArrow' establish it; 'unsafeMkQuiver' assumes it.
data Quiver o a = Quiver
  { qObjects :: Set o
    -- ^ The objects, by identity.
  , qArrows  :: Map a (o, o)
    -- ^ Each arrow's identity mapped to its @(source, target)@ pair.
  } deriving (Show, Eq)

-- | The source of an arrow, or 'Nothing' if the quiver has no such arrow.
-- \(O(\log a)\).
quiverSrc :: Ord a => a -> Quiver o a -> Maybe o
quiverSrc a = fmap fst . Map.lookup a . qArrows

-- | The target of an arrow, or 'Nothing' if the quiver has no such arrow.
-- \(O(\log a)\).
quiverTrg :: Ord a => a -> Quiver o a -> Maybe o
quiverTrg a = fmap snd . Map.lookup a . qArrows

-- ---------------------------------------------------------------------------
-- Construction

-- | The empty quiver with no objects or arrows.
emptyQuiver :: Quiver o a
emptyQuiver = Quiver Set.empty Map.empty

-- | Add an object. Returns @Nothing@ if the ID is already present.
addObject :: Ord o => o -> Quiver o a -> Maybe (Quiver o a)
addObject o q
  | Set.member o (qObjects q) = Nothing
  | otherwise = Just q { qObjects = Set.insert o (qObjects q) }

-- | Add a directed arrow. Returns @Nothing@ if the arrow ID is already
-- present or either endpoint is absent.
addArrow :: (Ord o, Ord a) => a -> o -> o -> Quiver o a -> Maybe (Quiver o a)
addArrow a s t q
  | Map.member a (qArrows q)        = Nothing
  | not (Set.member s (qObjects q)) = Nothing
  | not (Set.member t (qObjects q)) = Nothing
  | otherwise = Just q { qArrows = Map.insert a (s, t) (qArrows q) }

-- | All outgoing arrow IDs from an object.
outArrows :: (Eq o, Ord a) => o -> Quiver o a -> [a]
outArrows o q = [ a | (a, (s, _)) <- Map.toList (qArrows q), s == o ]

-- | All incoming arrow IDs to an object.
inArrows :: (Eq o, Ord a) => o -> Quiver o a -> [a]
inArrows o q = [ a | (a, (_, t)) <- Map.toList (qArrows q), t == o ]

-- | Safe smart constructor: verifies that every arrow endpoint is a declared object.
mkQuiver :: (Ord o, Ord a) => Set o -> Map a (o, o) -> Maybe (Quiver o a)
mkQuiver objects arrows
  | all valid (Map.elems arrows) = Just (Quiver objects arrows)
  | otherwise                    = Nothing
  where valid (s, t) = Set.member s objects && Set.member t objects

-- | Bypass the endpoint check when validity is guaranteed by the call-site structure.
-- Only use when the invariant (all arrow endpoints in the object set) is
-- statically evident from the surrounding code.
unsafeMkQuiver :: Set o -> Map a (o, o) -> Quiver o a
unsafeMkQuiver = Quiver

-- ---------------------------------------------------------------------------
-- Terminal quiver

-- | The terminal quiver: one object with a single self-loop.
-- Every quiver admits a unique homomorphism into it.
terminalQuiver :: (Ord o, Ord a) => o -> a -> Quiver o a
terminalQuiver o a = Quiver (Set.singleton o) (Map.singleton a (o, o))

-- ---------------------------------------------------------------------------
-- Quiver homomorphism

-- | A quiver homomorphism between same-typed quivers, parameterised by the map
-- type @m@.  Use @m ~ PlainMap@ for a plain forward-only hom, @m ~ FiberMap@
-- for O(log n) fiber queries, or @m ~ InjMap@ for an injective hom with a
-- stored left inverse.
--
-- Invariant (enforced by 'mkQuiverHom'): for every arrow @arr@ in @qhSrc@,
-- the images of its endpoints under @qhObj@ equal the endpoints of @qhArr arr@
-- in @qhTrg@.  External code must use 'mkQuiverHom'; this module exposes the
-- raw constructor for internal use where correctness is guaranteed by
-- construction.
data QuiverHom m o a = QuiverHom
  { qhSrc    :: Quiver o a
    -- ^ The domain quiver.
  , qhTrg    :: Quiver o a
    -- ^ The codomain quiver.
  , qhObjMap :: m o o
    -- ^ Object assignment, total on @qObjects qhSrc@.  Apply with 'qhObj'.
  , qhArrMap :: m a a
    -- ^ Arrow assignment, total on @qArrows qhSrc@.  Apply with 'qhArr'.
  }

-- | Apply the node map (partial on nodes outside the source; errors on miss).
qhObj :: (FinMap m, Ord o) => QuiverHom m o a -> o -> o
qhObj h n = fromMaybe (error "qhObj: node not in source") (apply n (qhObjMap h))

-- | Apply the arrow map (partial on arrows outside the source; errors on miss).
qhArr :: (FinMap m, Ord a) => QuiverHom m o a -> a -> a
qhArr h e = fromMaybe (error "qhArr: edge not in source") (apply e (qhArrMap h))

-- | Pointwise equality on the finite domain of the source quiver.
instance (FinMap m, Ord o, Ord a) => Eq (QuiverHom m o a) where
  h1 == h2 =
    qhSrc h1 == qhSrc h2 &&
    qhTrg h1 == qhTrg h2 &&
    all (\o -> qhObj h1 o == qhObj h2 o) (Set.toList (qObjects (qhSrc h1))) &&
    all (\a -> qhArr h1 a == qhArr h2 a) (Map.keys  (qArrows  (qhSrc h1)))

-- | Safe smart constructor for a hom with any map representation.
-- Checks that every source node/arrow is mapped, that images land in the
-- target, and that the homomorphism condition (commuting with source/target)
-- holds.  Returns 'Nothing' on any violation.
mkQuiverHom
  :: (FinMap m, Ord o, Ord a)
  => Quiver o a -> Quiver o a -> m o o -> m a a
  -> Maybe (QuiverHom m o a)
mkQuiverHom src trg fo fa = do
  let trgObjs   = qObjects trg
      trgArrows = qArrows  trg
      lookupN n = apply n fo
      lookupE e = apply e fa
  -- Every source node must map to a target node.
  mapM_ (\n -> case lookupN n of
                 Just n' | Set.member n' trgObjs -> Just ()
                 _                               -> Nothing)
        (Set.toList (qObjects src))
  -- Every source arrow must map to a target arrow whose endpoints match.
  mapM_ (\(arr, (s, t)) -> do
            arr' <- lookupE arr
            (s', t') <- Map.lookup arr' trgArrows
            s'' <- lookupN s
            t'' <- lookupN t
            if s'' == s' && t'' == t' then Just () else Nothing)
        (Map.toList (qArrows src))
  return (QuiverHom src trg fo fa)

-- ---------------------------------------------------------------------------
-- Injective homomorphism

-- | Attempt to promote any hom to an injective one.
-- Checks that both node and arrow maps are injective; returns 'Nothing' if not.
-- The quiver hom axiom is already guaranteed by the input.
mkInjQuiverHom
  :: (FinMap m, Ord o, Ord a)
  => QuiverHom m o a
  -> Maybe (QuiverHom InjMap o a)
mkInjQuiverHom h = do
  nm <- asInjective (qhObjMap h)
  em <- asInjective (qhArrMap h)
  return (QuiverHom (qhSrc h) (qhTrg h) nm em)

-- | Extend a valid hom by mapping one additional source node to a target node.
-- Fails if @n@ is already in the source, or @n'@ is absent from the target.
addObjMapping
  :: (FinMap m, Ord o, Ord a)
  => o -> o -> QuiverHom m o a -> Maybe (QuiverHom m o a)
addObjMapping n n' qh = do
  src' <- addObject n (qhSrc qh)
  if Set.member n' (qObjects (qhTrg qh))
    then Just (QuiverHom src' (qhTrg qh) (extend n n' (qhObjMap qh)) (qhArrMap qh))
    else Nothing

-- | Extend a valid hom by mapping one additional source arrow to a target arrow.
-- The endpoints @s@ and @t@ must already have node mappings.
-- Fails if @arr@ is already present; @s@ or @t@ are unmapped; @arr'@ is absent
-- from the target; or the images of @s@ and @t@ do not match the endpoints of @arr'@.
addArrMapping
  :: (FinMap m, Ord o, Ord a)
  => a -> o -> o -> a -> QuiverHom m o a -> Maybe (QuiverHom m o a)
addArrMapping arr s t arr' qh = do
  src'     <- addArrow arr s t (qhSrc qh)
  (s', t') <- Map.lookup arr' (qArrows (qhTrg qh))
  s''      <- apply s (qhObjMap qh)
  t''      <- apply t (qhObjMap qh)
  if s'' == s' && t'' == t'
    then Just (QuiverHom src' (qhTrg qh) (qhObjMap qh) (extend arr arr' (qhArrMap qh)))
    else Nothing


-- ---------------------------------------------------------------------------
-- Abstract pushout

-- | Abstract pushout of @f : A → B@ (injective rule embedding) and
-- @g : A → C@ (match, any map representation).
-- Returns the pushout quiver @P@ with @Either@-tagged IDs, and the two
-- injections from @B@ into @P@.  The injection from @C@ is always @Left@.
--
-- @Left c@ in @P@ represents a host element (from @C@); @Right b@ represents
-- a new element introduced by the rule (in @B@ but not in the image of @f@).
-- Elements in the image of @f@ are merged with their @C@-counterpart.
abstractPushout
  :: (FinMap m, Ord o, Ord a)
  => QuiverHom InjMap o a   -- ^ f : A → B  (injective rule embedding)
  -> QuiverHom m     o a    -- ^ g : A → C  (match)
  -> ( Quiver (Either o o) (Either a a)
     , o -> Either o o
     , a -> Either a a
     )
abstractPushout injF g = (poGraph, injBN, injBE)
  where
    injBN b = case preimage b (qhObjMap injF) of
      [a] -> Left (qhObj g a)
      _   -> Right b
    injBE e = case preimage e (qhArrMap injF) of
      [a] -> Left (qhArr g a)
      _   -> Right e

    poNodes = Set.fromList $
      map Left (Set.toList (qObjects (qhTrg g))) ++
      [ Right b | b <- Set.toList (qObjects (qhTrg injF))
                , null (preimage b (qhObjMap injF)) ]

    poArrows = Map.fromList $
      [ (Left  e, (Left s,   Left t  )) | (e, (s, t)) <- Map.toList (qArrows (qhTrg g)) ] ++
      [ (Right e, (injBN s,  injBN t )) | (e, (s, t)) <- Map.toList (qArrows (qhTrg injF))
                                        , null (preimage e (qhArrMap injF)) ]

    poGraph = Quiver poNodes poArrows

-- ---------------------------------------------------------------------------
-- Cat instance

instance (FinMap m, Ord o, Ord a) => Cat (Quiver o a) (QuiverHom m o a) where
  catId q = QuiverHom q q
    (foldl (\acc n -> extend n n acc) empty (Set.toList (qObjects q)))
    (foldl (\acc e -> extend e e acc) empty (Map.keys  (qArrows  q)))
  catSrc = qhSrc
  catTrg = qhTrg
  catComp f g
    | qhTrg f == qhSrc g = QuiverHom
        { qhSrc    = qhSrc f
        , qhTrg    = qhTrg g
        , qhObjMap = compose (qhObjMap f) (qhObjMap g)
        , qhArrMap = compose (qhArrMap f) (qhArrMap g)
        }
    | otherwise = error "QuiverHom catComp: non-composable"
