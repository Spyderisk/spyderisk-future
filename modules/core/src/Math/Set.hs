-- | __A finite set__, wrapping "Data.Set".
--
-- A thin newtype rather than a re-export, naming exactly the operations a
-- 'Math.ValuationAlgebra.Domain' needs and no more. Everything here is a
-- /set/ operation: none of it depends on the order the elements happen to be
-- stored in, and the one function that produces an order ('toAscList') says
-- so in its name.
--
-- The 'Foldable' instance covers the rest — @elem@, @null@, @length@,
-- @maximum@, @foldr@ — so a caller that only reads a set generically needs
-- nothing from this module.
--
-- __The domain-level names are in "Math.ValuationAlgebra"__: @domUnion@,
-- @domMeet@, @domElems@ and their neighbours are these operations under the
-- vocabulary the solvers use. This module is the general construction; that
-- one is what a valuation algebra is stated over.
module Math.Set
  ( Set
    -- * Building
  , empty
  , singleton
  , fromList
    -- * Combining
  , union
  , unions
  , intersection
  , difference
  , isSubsetOf
    -- * Choosing an element
  , lookupMin
  , minimumOn
    -- * Deriving another structure
  , toMap
  , pairs
  , chunksOf
    -- * The ordered view, where position genuinely matters
  , toAscList
    -- * Handing the set to a library stated over "Data.Set"
  , toDataSet
  ) where

import Data.List (tails)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as S

-- | A finite set of @a@; 'Foldable' visits it in ascending order under @a@'s
-- 'Ord'.
newtype Set a = Set (S.Set a)
  deriving (Eq, Ord, Show)

instance Foldable Set where
  foldr f z (Set s) = foldr f z s
  length (Set s)    = S.size s
  null (Set s)      = S.null s

-- ---------------------------------------------------------------------------
-- Building

empty :: Set a
empty = Set S.empty

singleton :: a -> Set a
singleton = Set . S.singleton

-- | \(O(n \log n)\); linear if the input is already sorted.
fromList :: Ord a => [a] -> Set a
fromList = Set . S.fromList

-- ---------------------------------------------------------------------------
-- Combining

-- | \(O\bigl(m \log\bigl(\frac{n}{m}+1\bigr)\bigr)\), \(m \leq n\) the two
-- sizes.
union :: Ord a => Set a -> Set a -> Set a
union (Set a) (Set b) = Set (S.union a b)

-- | The union of many sets at once. \(O(\sum_i n_i \log n)\) for a result of
-- size \(n\), against the \(O(\sum_i n_i \log \sum_i n_i)\) of flattening
-- them all into one list and re-sorting it.
unions :: Ord a => [Set a] -> Set a
unions ss = Set (S.unions [ s | Set s <- ss ])

-- | \(O\bigl(m \log\bigl(\frac{n}{m}+1\bigr)\bigr)\), \(m \leq n\).
intersection :: Ord a => Set a -> Set a -> Set a
intersection (Set a) (Set b) = Set (S.intersection a b)

-- | \(O\bigl(m \log\bigl(\frac{n}{m}+1\bigr)\bigr)\), \(m \leq n\).
difference :: Ord a => Set a -> Set a -> Set a
difference (Set a) (Set b) = Set (S.difference a b)

-- | \(O\bigl(m \log\bigl(\frac{n}{m}+1\bigr)\bigr)\), \(m \leq n\) the two
-- sizes. Is the first set a subset of the second?
isSubsetOf :: Ord a => Set a -> Set a -> Bool
isSubsetOf (Set a) (Set b) = S.isSubsetOf a b

-- ---------------------------------------------------------------------------
-- Choosing an element

-- | The least element, or 'Nothing' if the set is empty. \(O(\log n)\).
--
-- What a caller wanting \"any element, deterministically\" should use: the
-- least one is a canonical choice, where the head of a list is only the
-- choice the representation happened to make.
lookupMin :: Set a -> Maybe a
lookupMin (Set s) = S.lookupMin s

-- | The element minimising @f@, or 'Nothing' if the set is empty. \(O(n)\),
-- one pass, against the \(O(n \log n)\) of sorting on @f@ and taking the
-- head.
--
-- Ties go to the least element under the set's own order, so the answer does
-- not depend on how @f@ breaks them.
minimumOn :: Ord b => (a -> b) -> Set a -> Maybe a
minimumOn f = foldl step Nothing . toAscList
  where
    step Nothing  x = Just x
    step (Just b) x = Just (if f x < f b then x else b)

-- ---------------------------------------------------------------------------
-- Deriving another structure

-- | Index the set by a function: one entry per element. \(O(n)\), the shape
-- being reused rather than rebuilt.
toMap :: (a -> b) -> Set a -> Map a b
toMap f (Set s) = Map.fromSet f s

-- | Every unordered pair, as @(x, y)@ with @x < y@. \(O(n^2)\), which is the
-- size of the answer.
pairs :: Set a -> [(a, a)]
pairs s = [ (x, y) | (x : ys) <- tails (toAscList s), y <- ys ]

-- | Split into consecutive blocks of at most @n@ elements, under the set's
-- own order. \(O(n)\).
--
-- The blocks partition the set, so nothing is lost or duplicated. A set is
-- unordered, so /which/ elements share a block is decided by the canonical
-- ascending order and by nothing about how the set was built — which is what
-- makes this a function of the set rather than of a list that happened to
-- represent it.
chunksOf :: Ord a => Int -> Set a -> [Set a]
chunksOf n = map fromList . go . toAscList
  where
    k = max 1 n
    go [] = []
    go xs = take k xs : go (drop k xs)

-- ---------------------------------------------------------------------------
-- The ordered view

-- | The elements in ascending order. \(O(n)\).
--
-- __The one place a set becomes a sequence.__ Use it where a position is
-- genuinely meant — indexing a matrix, laying out a table's cells — or as a
-- @do@\/comprehension generator, where it means iteration and the order is
-- immaterial. Everything else on this page is a better answer.
toAscList :: Set a -> [a]
toAscList (Set s) = S.toAscList s

-- ---------------------------------------------------------------------------
-- Interoperating

-- | The underlying "Data.Set". \(O(1)\) — the wrapper is removed and nothing
-- is rebuilt.
--
-- For the libraries whose signatures name @Data.Set@ rather than a
-- 'Foldable': @Data.Map@'s 'Data.Map.restrictKeys' and
-- 'Data.Map.withoutKeys' are the ones this exists for.
--
-- __This gives nothing away.__ The newtype is here to control which
-- operations a domain admits, not to protect an invariant — every
-- @Data.Set@ is a valid 'Set' and conversely — so handing the inner set out
-- cannot produce a value the operations above would refuse. Going the other
-- way is 'fromList' on its elements, and no caller needs it.
toDataSet :: Set a -> S.Set a
toDataSet (Set s) = s
