{-# LANGUAGE FunctionalDependencies #-}

-- | __A category, as a typeclass.__  Objects @o@, morphisms @m@, and the four
-- operations that make them one.
--
-- The instances live with the structures they are about:
--
-- @
--   "Math.Quiver"    Quiv, the category of quivers
--   "Math.PQuiver"   preordered quivers with lax homomorphisms
-- @
--
-- == Composition is diagrammatic
--
-- @catComp f g@ is /f first, then g/:
--
-- @
--   catSrc (catComp f g) = catSrc f
--   catTrg (catComp f g) = catTrg g
-- @
--
-- Composition is __partial__: @catComp f g@ requires @catTrg f == catSrc g@,
-- and violating that is a programming error that throws.  'tryCompose' is the
-- total form, for call sites that cannot guarantee composability.
--
-- __Remark.__ 'commutes' is how a typing triangle is checked in
-- "Math.TypedGraph" and "Math.TypedGraph.Rewrite": stating that check over a
-- category rather than as an ad-hoc equality is what makes it the assertion
-- \(t_H \circ f = t_G\) of the slice category ("Math.Slice") rather than a
-- coincidence of two maps.
module Math.Category
  ( -- * Category as a typeclass
    Cat(..)
    -- * Composition and commuting diagrams
  , tryCompose
  , tryComposeSeq
  , commutes
  ) where

-- | A category: objects @o@, morphisms @m@.
--
-- The functional dependency @m -> o@ makes the object type determined by the
-- morphism type, which is what lets GHC resolve 'catComp', whose signature
-- does not mention @o@.  The @Eq o@ superclass is what 'tryCompose' needs to
-- compare endpoints.
--
-- __Laws.__  Not enforced — the class has no way to — and __not mechanically
-- checked__; no test module exercises them.
--
-- [identity endpoints]
--     @catSrc (catId o) = o@ and @catTrg (catId o) = o@
--
-- [left unit]
--     @catComp (catId (catSrc f)) f = f@
--
-- [right unit]
--     @catComp f (catId (catTrg f)) = f@
--
-- [associativity]
--     @catComp (catComp f g) h = catComp f (catComp g h)@
class Eq o => Cat o m | m -> o where
  catId  :: o -> m
  catSrc :: m -> o
  catTrg :: m -> o
  -- | Partial composition, in diagrammatic order: @catComp f g@ is /f first/.
  -- Precondition: @catTrg f == catSrc g@.  Violating it is a programming
  -- error that throws.  Use 'tryCompose' where the call site cannot guarantee
  -- composability.
  catComp :: m -> m -> m

-- | Safe composition: @Nothing@ iff @catTrg f \/= catSrc g@.
tryCompose :: Cat o m => m -> m -> Maybe m
tryCompose f g
  | catTrg f == catSrc g = Just (catComp f g)
  | otherwise            = Nothing

-- | Compose a list of morphisms in diagrammatic order.  @Nothing@ if the list
-- is empty or any adjacent pair is non-composable.  \(O(n)\) compositions.
tryComposeSeq :: Cat o m => [m] -> Maybe m
tryComposeSeq []       = Nothing
tryComposeSeq [f]      = Just f
tryComposeSeq (f : fs) = tryCompose f =<< tryComposeSeq fs

-- | Do two paths with the same endpoints compose to the same morphism?
--
-- @False@ if either sequence fails to compose, so a caller cannot mistake
-- \"does not compose\" for \"composes differently\".
commutes :: (Cat o m, Eq m) => [m] -> [m] -> Bool
commutes p q = case (tryComposeSeq p, tryComposeSeq q) of
  (Just m1, Just m2) -> m1 == m2
  _                  -> False
