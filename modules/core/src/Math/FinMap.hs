-- | __Finite maps that may carry their inverse.__  One interface, 'FinMap',
-- and three representations behind it, differing only in what a preimage
-- query costs; which one to use is a decision made per use site, not a
-- change of type.
--
-- @
--   PlainMap   forward only                 preimage O(n)
--   FiberMap   forward plus preimage lists  preimage O(log n)
--   InjMap     forward plus a left inverse  preimage O(log n), at most one
-- @
--
-- The class is __sealed__: '_sealFM' returns a type this module does not
-- export, so no further instance can be written elsewhere.
--
-- __Remark.__ Homomorphisms ("Math.Quiver.Internal") are built over
-- 'FinMap', and match enumeration asks for preimages constantly — which is
-- why the representation is worth choosing rather than fixing.
module Math.FinMap
  ( -- * Sealed typeclass
    FinMap
      ( empty
      , extend
      , apply
      , preimage
      , compose
      , restrict
      , corestrict
      , size
      , domain
      , codomain
      -- * Conversions between representations (different performance trade-offs)
      , asPlain
      , fibered
      , asInjective
      )
    -- * Opaque map types (accessible only via 'FinMap')
  , PlainMap   -- type only; use 'empty'\/'extend'\/'fromList'\/'singleton' to construct
  , FiberMap   -- type only
  , InjMap     -- type only
    -- * Derived utilities (built from 'empty' and 'extend')
  , fromList
  , singleton
  , member
  ) where

import Control.Exception (assert)
import Data.Kind (Type)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Maybe (isJust)

-- ---------------------------------------------------------------------------
-- Sealed typeclass

data SealedFM = SealedFM

-- | A finite map that may also store inverse information.
--
-- Three instances are provided (and no others are possible because '_sealFM'
-- returns the unexported 'SealedFM' type):
--
--   * 'PlainMap' — opaque wrapper around 'Data.Map.Strict.Map'; plain forward
--                  map with O(n) inverse queries.
--   * 'FiberMap'  — stores fiber (preimage lists); O(log n) inverse queries.
--   * 'InjMap'    — injective map storing a unique left inverse; O(log n).
--
-- 'compose' is diagrammatic composition: @(m1 \`compose\` m2) k = m2(m1(k))@.
--
-- Precondition for 'compose': every value in @m1@ must be a key of @m2@.
-- This is the categorical condition that the codomain of @m1@ equals the
-- domain of @m2@.  It is guaranteed by the quiver-hom invariant at every
-- call site; violating it is a programming error that will throw a runtime
-- exception (via '(Map.!)')—not a silently incorrect result.  Making compose
-- total by restricting the domain would produce a morphism on a smaller source
-- than the caller expects, breaking the category law
-- @catSrc (catComp f g) == catSrc f@.
class FinMap (m :: Type -> Type -> Type) where
  _sealFM     :: m k v -> SealedFM
  empty       :: m k v
  -- | Add a key-value pair.  The name @extend@ (not @insert@) signals that the
  -- key must be fresh: calling with a duplicate key silently corrupts internal
  -- invariants (e.g. stale fibers in 'FiberMap', broken left-inverse in
  -- 'InjMap').  Checked by 'assert' in debug builds; no cost in optimised builds.
  -- Precondition: @k@ is not already in the domain.
  extend      :: (Ord k, Ord v) => k -> v -> m k v -> m k v
  apply       :: Ord k => k -> m k v -> Maybe v
  -- | All keys whose image equals @v@.
  preimage    :: Ord v => v -> m k v -> [k]
  -- | Diagrammatic composition.  See module note for the precondition.
  compose     :: (Ord k, Ord v, Ord w) => m k v -> m v w -> m k w
  -- | Keep only entries whose key satisfies the predicate.
  restrict    :: Ord k => (k -> Bool) -> m k v -> m k v
  -- | Keep only entries whose value satisfies the predicate.
  corestrict  :: Ord v => (v -> Bool) -> m k v -> m k v
  -- | Number of entries.  O(1).
  size        :: m k v -> Int
  -- | Keys in ascending order.  O(n).
  domain      :: m k v -> [k]
  domain = Map.keys . getPlain . asPlain
  -- | Distinct values in ascending order.  O(n log n) for 'PlainMap';
  -- O(n) for 'FiberMap' and 'InjMap'.
  codomain    :: Ord v => m k v -> [v]
  codomain = Set.toAscList . Set.fromList . Map.elems . getPlain . asPlain

  -- -------------------------------------------------------------------
  -- Conversions between representations (different performance trade-offs)

  -- | Convert to 'PlainMap', discarding inverse structures.  O(1).
  -- Use only at representation boundaries; prefer 'apply', 'preimage',
  -- 'domain', 'codomain' for all other access.
  asPlain     :: m k v -> PlainMap k v
  -- | Convert to 'FiberMap', computing all fibers.  O(|m|).
  -- Identity when @m ~ FiberMap@.
  fibered     :: (Ord k, Ord v) => m k v -> FiberMap k v
  -- | Attempt conversion to 'InjMap', checking injectivity.  O(|m|).
  -- Always succeeds (identity) when @m ~ InjMap@.
  asInjective :: (Ord k, Ord v) => m k v -> Maybe (InjMap k v)
  asInjective = imFromMap . getPlain . asPlain

-- ---------------------------------------------------------------------------
-- PlainMap

-- | An opaque finite map backed by 'Data.Map.Strict.Map'.
-- Interact with it only through the 'FinMap' typeclass.
newtype PlainMap k v = PlainMap { getPlain :: Map k v }
  deriving (Eq, Ord, Show)

instance FinMap PlainMap where
  _sealFM   _               = SealedFM
  empty                     = PlainMap Map.empty
  extend k v (PlainMap m)   = assert (not (Map.member k m)) $ PlainMap (Map.insert k v m)
  apply k (PlainMap m)      = Map.lookup k m
  preimage v (PlainMap m)   = [k | (k, v') <- Map.toList m, v' == v]
  compose (PlainMap m1) (PlainMap m2) = PlainMap (Map.map (m2 Map.!) m1)
  asPlain                   = id
  restrict p (PlainMap m)   = PlainMap (Map.filterWithKey (\k _ -> p k) m)
  corestrict p (PlainMap m) = PlainMap (Map.filter p m)
  fibered (PlainMap m)      = fmFromMap m
  asInjective (PlainMap m)  = imFromMap m
  size (PlainMap m)         = Map.size m
  domain (PlainMap m)       = Map.keys m
  codomain (PlainMap m)     = Set.toAscList (Set.fromList (Map.elems m))

-- ---------------------------------------------------------------------------
-- FiberMap

-- | A map that stores its full fiber decomposition alongside the forward map.
-- Invariant: @fmFibers m = Map.fromListWith (++) [(v,[k]) | (k,v) <- Map.toList (fmForward m)]@
data FiberMap k v = FiberMap
  { fmForward :: !(Map k v)
  , fmFibers  :: !(Map v [k])
  } deriving (Eq, Show)

instance FinMap FiberMap where
  _sealFM _ = SealedFM

  empty = FiberMap Map.empty Map.empty

  extend k v (FiberMap fwd fib) = assert (not (Map.member k fwd)) $ FiberMap
    { fmForward = Map.insert k v fwd
    , fmFibers  = Map.insertWith (++) v [k] fib
    }

  apply k = Map.lookup k . fmForward

  preimage v = Map.findWithDefault [] v . fmFibers

  compose (FiberMap f1 _) (FiberMap f2 _) = FiberMap
    { fmForward = fwd'
    , fmFibers  = Map.fromListWith (++) [(w, [k]) | (k, w) <- Map.toList fwd']
    }
    where
      fwd' = Map.map (f2 Map.!) f1

  asPlain = PlainMap . fmForward

  restrict p (FiberMap fwd fib) = FiberMap
    { fmForward = Map.filterWithKey (\k _ -> p k) fwd
    , fmFibers  = Map.mapMaybe pruneList fib
    }
    where pruneList ks = case filter p ks of { [] -> Nothing; ks' -> Just ks' }

  corestrict p (FiberMap fwd fib) = FiberMap
    { fmForward = Map.filter p fwd
    , fmFibers  = Map.filterWithKey (\v _ -> p v) fib
    }

  fibered = id

  asInjective (FiberMap fwd _) = imFromMap fwd

  size = Map.size . fmForward

  domain = Map.keys . fmForward

  codomain = Map.keys . fmFibers

-- | Build a 'FiberMap' from an existing 'Map', computing all fibers in O(|m|).
fmFromMap :: (Ord k, Ord v) => Map k v -> FiberMap k v
fmFromMap m = FiberMap m (Map.fromListWith (++) [(v, [k]) | (k, v) <- Map.toList m])

-- ---------------------------------------------------------------------------
-- InjMap

-- | An injective map bundled with its partial left inverse.
-- Invariant: @imInverse m = Map.fromList [(v,k) | (k,v) <- Map.toList (imForward m)]@
--
-- 'extend' assumes the caller guarantees injectivity (fresh key, fresh value).
-- Use 'asInjective' when injectivity must be verified.
data InjMap k v = InjMap
  { imForward :: !(Map k v)
  , imInverse :: !(Map v k)
  } deriving (Eq, Show)

-- | Build an 'InjMap' from an existing 'Map', checking injectivity.
-- Returns 'Nothing' if any two distinct keys share a value.
imFromMap :: (Ord k, Ord v) => Map k v -> Maybe (InjMap k v)
imFromMap m =
  let inv = Map.fromList [(v, k) | (k, v) <- Map.toList m]
  in if Map.size inv == Map.size m then Just (InjMap m inv) else Nothing

instance FinMap InjMap where
  _sealFM _ = SealedFM

  empty = InjMap Map.empty Map.empty

  -- Caller guarantees: k fresh (not in domain), v fresh (not in codomain).
  -- Both conditions are checked by 'assert' in debug builds.
  extend k v (InjMap fwd inv) =
    assert (not (Map.member k fwd)) $
    assert (not (Map.member v inv)) $
    InjMap (Map.insert k v fwd) (Map.insert v k inv)

  apply k = Map.lookup k . imForward

  preimage v = maybe [] (:[]) . Map.lookup v . imInverse

  asPlain = PlainMap . imForward

  -- The inverse is rebuilt rather than derived from the forward map because
  -- the composite is only injective on @m1@'s image.  @imInverse m2@ is keyed
  -- by @w@ and holds the @v@ it came from; looking that @v@ up in
  -- @imInverse m1@ walks back one more step to the @k@, and 'Map.mapMaybe'
  -- drops exactly the @w@ whose @v@ is outside @m1@'s image — the elements
  -- the composite does not reach.
  compose m1 m2 = InjMap
    { imForward = Map.map (imForward m2 Map.!) (imForward m1)
    , imInverse = Map.mapMaybe (\v -> Map.lookup v (imInverse m1)) (imInverse m2)
    }

  restrict p (InjMap fwd inv) = InjMap
    { imForward = Map.filterWithKey (\k _ -> p k) fwd
    , imInverse = Map.filter p inv
    }

  corestrict p (InjMap fwd inv) = InjMap
    { imForward = Map.filter p fwd
    , imInverse = Map.filterWithKey (\v _ -> p v) inv
    }

  fibered (InjMap fwd _) = fmFromMap fwd

  asInjective = Just

  size = Map.size . imForward

  domain = Map.keys . imForward

  codomain = Map.keys . imInverse

-- ---------------------------------------------------------------------------
-- Derived utilities

-- | Build a map from a list of key-value pairs.
-- All keys must be distinct.  For 'InjMap', all values must also be distinct.
fromList :: (FinMap m, Ord k, Ord v) => [(k, v)] -> m k v
fromList = foldl (\acc (k, v) -> extend k v acc) empty

-- | A map with a single entry.
singleton :: (FinMap m, Ord k, Ord v) => k -> v -> m k v
singleton k v = extend k v empty

-- | Test whether a key is present.
member :: (FinMap m, Ord k) => k -> m k v -> Bool
member k = isJust . apply k
