-- | __Idempotent combination: the other optional extra, and division's
-- opposite.__
--
-- 'Math.ValuationAlgebra.ValuationAlgebra' is @⊗@ and @↓@, and every algorithm
-- in "Math.LocalComputation.Algorithm" but two is written against exactly
-- that.  This is the marker that unlocks the second of them.
--
-- @
--   'Math.LocalComputation.Divisible.DivisibleValuation'  ⊗ can be undone   HUGIN
--   'IdempotentCombination'                               ⊗ absorbs        the idempotent architecture
--   'Math.Lattice.IdempotentValuation'                    ⊕ is idempotent  Kleene
-- @
--
-- __The first two are complementary and no carrier has both.__  A carrier that
-- accumulates has something to divide back out; one whose combination absorbs
-- has nothing to, because the repetition left no trace.  So the two markers cut
-- the carriers in half — @Tab P@ divides and does not absorb, the ordinal
-- carriers absorb and do not divide — and each unlocks the architecture the
-- other refuses.  @idempotent\/THE-TWO-MARKERS-PARTITION-THE-CARRIERS@ pins
-- that.
--
-- __Not the same class as 'Math.Lattice.IdempotentValuation'__, which is about
-- @⊕@.  Every carrier here that has one has the other, but they are different
-- statements about different operations and each algorithm asks for the one it
-- uses: Kleene ascends a join, so it wants @⊕@ idempotent; the architecture
-- below re-combines a marginal, so it wants @⊗@ absorptive.
module Math.LocalComputation.Idempotence
  ( IdempotentCombination
  ) where

import Math.ValuationAlgebra

-- | A valuation algebra whose combination __absorbs__: nothing is gained by
-- combining a valuation with a marginal of itself.
--
-- A marker class: no operations, two laws.
--
-- __Laws.__
--
-- [I1 idempotent]
--     @'combine' f f = f@.
--
-- [I2 absorption]
--     @'combine' f ('marginalise' x f) = f@ whenever
--     @x \`domSubset\` 'vDomain' f@.  __This is the one an algorithm uses__, and
--     it is what makes a separator safe to send back into the clique it came
--     from: the clique already contains it.
--
-- Checked in "Test.Infer.IdempotentSpec".
--
-- __I2 is not a consequence of I1 in general__, and is derived here rather than
-- assumed: for a semiring-valued carrier it is the semiring's absorption law
-- (@a 'Math.Semiring.<.>' (a 'Math.Semiring.<+>' b) = a@,
-- 'Math.Semiring.Absorptive') taken cell by cell, since @'marginalise'@ is a
-- @'Math.Semiring.<+>'@-fold and @'combine'@ a
-- @'Math.Semiring.<.>'@ one.  A carrier that is not built from a semiring must
-- discharge I2 in its own terms.
class ValuationAlgebra v => IdempotentCombination v
