{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FunctionalDependencies #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
-- | __The ordinal scale itself__: the two ordinal scales the implementations of
-- this namespace are built on, and the population arithmetic over them.
--
-- Deliberately free of any algebra.  'Olik' and 'Opop' are five points apiece
-- and nothing more; what an implementation does with them is its own.  The
-- semiring reading @(max, min)@ and the gate semantics live in
-- "Spyderisk.Likelihood.Impl.Value.SemiOrdinal"; the population functions 'lN'
-- and 'lS' are here because they are properties of the scale, not of any one
-- carrier over it.
--
-- __Read only by implementations.__  Nothing in "Spyderisk.Model" or
-- "Spyderisk.Infer" names 'Olik' or 'Opop': a causal model states no
-- likelihood level, and a solver is written over "Spyderisk.Likelihood.API"
-- alone.
module Spyderisk.Likelihood.Impl.Value.Ordinal
  ( Olik(..)
  , Opop(..)
  , Invertible(..)
  , lOr, lAnd, lZero, lOne
  , lN, lS
    -- * Input methods: what a modeller states, onto this scale
  , opopOf
  , olikOfProbability
    -- * How a population spreads
  , Spread(..)
  , DeMorganLik(..)
  , JavaLik(..)
  , javaHighestTW
  ) where

import Spyderisk.Vocab.Population (ResiduatedMonoid(..))

-- | The likelihood scale (impossible … certain).
data Olik = LNegligible | LLow | LMedium | LHigh | LVeryHigh
  deriving (Eq, Ord, Enum, Bounded, Show)

-- | The population scale (a singleton … very many).
data Opop = PSingleton | PFew | PSome | PMany | PVeryMany
  deriving (Eq, Ord, Enum, Bounded, Show)

-- | A type with an order-reversing involution — the ordinal analogue of
-- \(1 - p\).
class Invertible v where
  invert :: v -> v

instance Invertible Olik where
  invert l = toEnum (fromEnum (maxBound :: Olik) - fromEnum l)

-- | Semiring on 'Olik': @⊕ = max@, @⊗ = min@.
lOr, lAnd :: Olik -> Olik -> Olik
lOr  = max
lAnd = min

-- | The additive unit of the 'lOr' \/ 'lAnd' semiring: the least likelihood.
lZero :: Olik
lZero = minBound

-- | The multiplicative unit: the greatest likelihood.
lOne :: Olik
lOne  = maxBound

clampLik :: Int -> Olik
clampLik = toEnum . max 0 . min (fromEnum (maxBound :: Olik))

-- | \"All of @k@ fire\" — V1's @L_N@.
lN :: Olik -> Opop -> Olik
lN p k = clampLik (fromEnum p - fromEnum k)

-- | \"At least one of @k@ fires\" — V1's @L_S@, the de Morgan dual of 'lN'.
lS :: Olik -> Opop -> Olik
lS p k = invert (lN (invert p) k)

-- | __The ordinal scale is the logarithm of the counting one.__
--
-- @PSingleton@ is index 0 and means one instance, so composing populations is
-- index /addition/ and dividing them is index /subtraction/ — which is the
-- ordinal scale's whole reason for existing.
--
-- The scale is finite, so 'times' saturates at 'PVeryMany' and equalities
-- between saturated quantities are not evidence; 'saturated' says where.
instance ResiduatedMonoid Opop where
  unit = PSingleton
  times  a b = clampPop (fromEnum a + fromEnum b)
  quotient a b = clampPop (fromEnum a - fromEnum b)
  saturated  = (== maxBound)

-- | __What the ordinal scale means in counts__ — the one place that decision
-- is made.
--
-- A model with real counts read through an ordinal carrier has to say which
-- level a count sits at, and the answer is a modelling choice about the scale,
-- not about the model.  It lives here so that two callers cannot make it
-- differently — which is exactly what happened before: one test bucketed
-- @n >= 10@ as 'PMany' while another put @n <= 16@ at 'PSome', so the same
-- model got different populations depending on which file ran it.
--
-- __Each level is a factor of four__, because the scale is logarithmic: that is
-- what makes 'times' (index addition) approximately right, since two 'PFew's
-- compose to a 'PSome'.  A linear bucketing would not have that property.
--
-- @
--   1        PSingleton
--   2-4      PFew
--   5-16     PSome
--   17-64    PMany
--   65+      PVeryMany
-- @
opopOf :: Int -> Opop
opopOf n | n <= 1    = PSingleton
         | n <= 4    = PFew
         | n <= 16   = PSome
         | n <= 64   = PMany
         | otherwise = PVeryMany

-- | __This family's likelihood input method__: a probability read onto the
-- scale.
--
-- For a modeller who states probabilities and wants the model run on the
-- ordinal scale.  A modeller who states levels has nothing to convert and
-- should not come through here — 'Olik' is the stated type for the ordinal
-- implementations, and rounding a probability to it loses the fact that a
-- level was what was meant.
--
-- The bands are the ones the deployed system reads:
--
-- @
--   < 0.10   LNegligible      < 0.65   LMedium      >= 0.90  LVeryHigh
--   < 0.35   LLow             < 0.90   LHigh
-- @
olikOfProbability :: Double -> Olik
olikOfProbability p
  | p < 0.1   = LNegligible
  | p < 0.35  = LLow
  | p < 0.65  = LMedium
  | p < 0.9   = LHigh
  | otherwise = LVeryHigh

clampPop :: Int -> Opop
clampPop i = toEnum (max 0 (min (fromEnum (maxBound :: Opop)) i))

-- ---------------------------------------------------------------------------
-- How a population spreads

-- | The two population functions any spread model supplies.
--
-- Given that a population of size @p@ has average likelihood @v@, how likely
-- is it that /at least one/ member fires, and that /all/ of them do?  Those
-- two numbers are the whole of the population semantics, and there is more
-- than one defensible answer over the same underlying scale — so the choice
-- is carried by the /value type/, not by an argument: a value that answers
-- these two questions one way and a value that answers them another way are
-- different types, even where both wrap 'Olik'.  'DeMorganLik' and 'JavaLik'
-- are the two the library ships.
--
-- The Java system stores the same thing as trustworthiness rather than
-- likelihood (@tw = 4 − lik@), and as a lookup table rather than arithmetic:
-- @lookupLowestTWLevel@ is the least trustworthy member, so our @anyOf@, and
-- @lookupHighestTWLevel@ is the most trustworthy, so our @allOf@.
class Spread v p | v -> p where
  -- | \"At least one of @k@ fires\", given a per-member likelihood.
  anyOf :: v -> p -> v
  -- | \"All @k@ of them fire\".
  allOf :: v -> p -> v

-- | 'Olik' under the scale's own arithmetic: index shift in both directions.
--
-- @allOf@ is exactly @invert . anyOf . invert@, so a negated edge over a
-- population behaves the same whichever way it is written.  That duality is
-- the reason to prefer this one, and it is what 'JavaLik' does not have.
newtype DeMorganLik = DeMorganLik { unDeMorganLik :: Olik }
  deriving (Eq, Ord, Show, Enum, Bounded)

instance Invertible DeMorganLik where
  invert (DeMorganLik p) = DeMorganLik (invert p)

instance Spread DeMorganLik Opop where
  anyOf (DeMorganLik p) k = DeMorganLik (lS p k)
  allOf (DeMorganLik p) k = DeMorganLik (lN p k)

-- | 'Olik' under the deployed system's tables.  @anyOf@ coincides with
-- 'DeMorganLik' on all 25 cells; @allOf@ does not, and the difference is
-- recorded in @golden\/*@ and @spread\/*@.
newtype JavaLik = JavaLik { unJavaLik :: Olik }
  deriving (Eq, Ord, Show, Enum, Bounded)

instance Invertible JavaLik where
  invert (JavaLik p) = JavaLik (invert p)

instance Spread JavaLik Opop where
  anyOf (JavaLik p) k = JavaLik (lS p k)
  allOf (JavaLik p) k =
    JavaLik (toEnum (top - javaHighestTW !! (top - fromEnum p) !! fromEnum k))
    where top = fromEnum (maxBound :: Olik)

-- | @lookupHighestTWLevel@'s @lut5x5x5@, transcribed from
-- @JenaQuerierDB.java@.  Rows are average trustworthiness, columns are the
-- population level; the entry is the /most trustworthy member/.
--
-- Read as likelihood it says: with more than one member, \"all of them fire\"
-- becomes impossible almost at once.  The single graded cell at @(0, 1)@ is
-- the only place it is not either the identity or the extreme, which suggests
-- a table chosen by hand rather than derived.
javaHighestTW :: [[Int]]
javaHighestTW =
  [ [ 0, 2, 4, 4, 4 ]
  , [ 1, 4, 4, 4, 4 ]
  , [ 2, 4, 4, 4, 4 ]
  , [ 3, 4, 4, 4, 4 ]
  , [ 4, 4, 4, 4, 4 ]
  ]
