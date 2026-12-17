-- | __The probability semiring__ \(( \mathbb{R}_{\geq 0}, +, \times )\), and
-- the counting it comes with.
--
-- Over "Math.LocalComputation.Carrier.Table" this is the exact instance, so every
-- solver computes exact marginals on it, at \(\prod (N_v + 1)\) entries per
-- factor.  It is the reference every summary carrier is measured against.
--
-- __It is not idempotent__, and that is the whole difference from an ordinal
-- semiring: no 'Math.Semiring.Idempotent' instance, so no
-- 'Math.Lattice' instance, so no fixpoint solver
-- ("Math.LocalComputation.Algorithm.Kleene").  A cyclic model over this
-- semiring must be resolved by unrolling
-- ("Spyderisk.Infer.Solver.Unroll") instead, and that is a consequence of the
-- algebra rather than a choice.
--
-- Laws checked in "Test.Infer.SemiringSpec".
module Math.Semiring.Prob
  ( P(..)
    -- * Counting
  , chooseI
  , choose
  , ratio
  , binom
  ) where

import Math.Semiring

-- | A non-negative weight.  Not a probability: intermediates need not have
-- unit mass.
newtype P = P { unP :: Double }
  deriving (Eq, Show)

instance Semiring P where
  zero = P 0
  one  = P 1
  P a <+> P b = P (a + b)
  P a <.> P b = P (a * b)

-- | __The only divisible semiring here__, and the whole reason
-- "Math.LocalComputation.Algorithm.Hugin" exists.
--
-- @0/0 = 0@ is the Lauritzen--Spiegelhalter convention rather than an
-- arbitrary total-ising choice: a separator of zero mass sits under a clique
-- of zero mass, so the quotient is only ever asked for where both are zero,
-- and answering 'zero' there keeps the propagated potential the zero it
-- already was.
instance DivisibleSemiring P where
  sdiv (P a) (P b) = P (if b == 0 then 0 else a / b)

-- ---------------------------------------------------------------------------
-- Counting

-- | Exact binomial coefficient.
chooseI :: Int -> Int -> Integer
chooseI n r
  | r < 0 || r > n || n < 0 = 0
  | otherwise = product [ toInteger (n - i) | i <- [0 .. r - 1] ]
                  `div` product [ toInteger i | i <- [1 .. r] ]

-- | \\(\\binom{n}{r}\\) as a 'Double'.  Computed exactly in 'Integer' and
-- converted once, so the result is correct to the last bit representable
-- rather than accumulating error across a product of ratios.
choose :: Int -> Int -> Double
choose n r = fromIntegral (chooseI n r)

-- | An exact rational, converted once.
ratio :: Integer -> Integer -> Double
ratio _ 0 = 0
ratio a b = fromRational (toRational a / toRational b)

-- | The binomial weight @C(n,k) p^k (1-p)^(n-k)@.

binom :: Int -> Int -> Double -> Double
binom n k p
  | k < 0 || k > n = 0
  | otherwise      = choose n k * p ^^ k * (1 - p) ^^ (n - k)
