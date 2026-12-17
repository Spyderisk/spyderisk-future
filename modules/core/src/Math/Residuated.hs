-- | __An ordered commutative monoid with a residual.__  How much a thing
-- stands for, when \"how much\" need not be a number.
--
-- Two very different answers are in use — an exact count, and a rank on an
-- ordinal scale — and they are the /same structure twice/:
--
-- @
--                unit          times                 quotient
--   count        1             (*)                   n \/ m
--   ordinal      the bottom    index +, saturating   index -, floored
-- @
--
-- That is why \"many times many is very many\" is index addition, and why
-- dividing on an ordinal scale is index subtraction: they are the monoid
-- operation and its residual on a chain.
--
-- == The residual
--
-- 'quotient' is the residual of 'times' — the largest \(c\) with
-- \(c \otimes b \leq a\) — with __one deviation__: it is floored at 'unit'
-- rather than at the bottom of the order, so that a consumer asking \"how many
-- of these does one of those see?\" gets at least one.  So this is a
-- residuated commutative monoid (Ward \& Dilworth, /Residuated lattices/,
-- Trans. AMS 45, 1939, <https://doi.org/10.2307/1990008>) above the unit, and
-- clamped below it.
--
-- == Exactness
--
-- A count scale is cancellative; an ordinal one __saturates__.  Once two
-- quantities both sit at the top of the scale, @a `times` b == c@ can hold when
-- the underlying counts differ — so an equality between saturated quantities is
-- not evidence.  'saturated' reports when a quantity is at the top, so that a
-- caller deriving a fact from such an equality can record that it assumed it.
--
-- Laws checked in "Test.Infer.PopClassSpec".
module Math.Residuated
  ( ResiduatedMonoid(..)
  ) where

-- | An ordered commutative monoid whose multiplication has a residual.
--
-- __Laws.__
--
-- [monoid]        @('times', 'unit')@ commutative and associative, with
--                 @'times' 'unit' a == a@
-- [monotone]      @'times'@ is monotone in both arguments
-- [residual]      @'quotient' a b@ is the greatest \(c \geq\) 'unit' with
--                 @c \`times\` b <= a@, when one exists
-- [floor]         @'quotient' a b >= 'unit'@ always
-- [saturation]    @'saturated' a@ implies @'times' a b == a@ for every @b@
class (Eq p, Ord p) => ResiduatedMonoid p where
  -- | The unit of 'times', and the floor of 'quotient'.
  unit :: p

  -- | Compose two quantities: @n@ things each standing for @m@.
  --
  -- Commutativity is load-bearing rather than decorative — a caller may form
  -- this product along a /spanning tree/ of a pattern, and an order-dependent
  -- product would leave the answer undefined.
  times :: p -> p -> p

  -- | The partial inverse of 'times', floored at 'unit'.
  --
  -- On a count scale this is division; on an ordinal one it is index
  -- subtraction.
  quotient :: p -> p -> p

  -- | Is this quantity at the top of its scale, where 'times' stops being
  -- exact?  'False' for a cancellative scale, which is the default.
  saturated :: p -> Bool
  saturated _ = False

-- | Exact counts.  Cancellative, so nothing here is ever an approximation.
instance ResiduatedMonoid Int where
  unit  = 1
  times = (*)
  quotient np nc = max 1 (np `div` max 1 nc)

-- | Counts that need not be whole — a two-moment carrier holds a quantity as a
-- 'Double' so that a share can be fractional rather than floored.
instance ResiduatedMonoid Double where
  unit  = 1
  times = (*)
  quotient np nc = if nc <= 0 then np else np / nc
