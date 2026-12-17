-- | __The Boolean semiring__ \(( \{0,1\}, \vee, \wedge )\) — which turns a
-- junction tree into a __constraint solver__.
--
-- Nothing in "Math.ValuationAlgebra" or "Math.LocalComputation.Algorithm.JunctionTree" mentions
-- beliefs, probability, or uncertainty of any kind.  They are stated over
-- combination and marginalisation, and those are the operations of a
-- /valuation algebra/, of which probability is one instance among many.  This
-- module is the demonstration: change the semiring and the identical algorithm
-- solves a different problem.
--
-- @
--   semiring                    combine   marginalise   the problem
--   (ℝ≥0, +, ×)                 product   sum           marginal probability
--   ({0,1}, ∨, ∧)               and       exists        constraint satisfaction
--   (ℕ∪{∞}, min, +)             add       minimum       ranking \/ least cost
--   ([0,1], max, ×)             product   maximum       most probable explanation
-- @
--
-- Under the Boolean reading a factor is a __constraint__: the set of
-- assignments it permits.  'Math.ValuationAlgebra.combine' is intersection,
-- 'Math.ValuationAlgebra.marginalise' is existential quantification, and a marginal
-- answers /is there a satisfying assignment with this variable here?/
--
-- Laws checked in "Test.Infer.SemiringSpec".
module Math.Semiring.Bool
  ( B(..)
  ) where

import Math.Semiring

-- | Satisfiable or not.
newtype B = B { unB :: Bool }
  deriving (Eq, Show)

instance Semiring B where
  zero = B False
  one  = B True
  B a <+> B b = B (a || b)   -- exists
  B a <.> B b = B (a && b)   -- and

-- | @∨@ is idempotent, so the Boolean instance gets a fixpoint solver too:
-- a constraint network with cycles is resolved by least fixpoint exactly as a
-- possibilistic one is.
instance Idempotent B

-- | @∧@ is idempotent too, and @a ∧ (a ∨ b) = a@: the Boolean semiring is the
-- two-element distributive lattice, so the idempotent architecture
-- ("Math.LocalComputation.Algorithm.Idempotent") runs over it.
instance Absorptive B
