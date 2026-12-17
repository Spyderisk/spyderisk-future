-- | __Division: the one operation a valuation algebra does not come with.__
--
-- 'Math.ValuationAlgebra.ValuationAlgebra' is @⊗@ and @↓@, and every algorithm
-- in "Math.LocalComputation.Algorithm" but one is written against exactly
-- that.  This is the optional extra that unlocks the exception.
--
-- @
--   'Math.Lattice.IdempotentValuation'  ⊕ is idempotent   unlocks Kleene
--   'DivisibleValuation'                ⊗ can be undone   unlocks HUGIN
-- @
--
-- The two are __opposite requirements on the same operation's neighbourhood__,
-- and no carrier here has both: an idempotent scale collapses a repeated
-- factor (@a ⊗ a = a@) and so has nothing to divide out, while a carrier that
-- accumulates has something to divide out and no fixpoint to ascend to.  See
-- 'Math.Semiring.DivisibleSemiring' for the scalar-level statement and for why
-- @P@ is the only instance.
--
-- == What it is for
--
-- Exactly one thing: the HUGIN, or Lauritzen--Spiegelhalter, junction-tree
-- architecture ("Math.LocalComputation.Algorithm.Hugin").  There a clique's
-- potential is updated in place and the /old/ separator is divided back out,
-- where Shenoy--Shafer instead recomputes a product over every neighbour but
-- one.  The two compute the same marginals; they differ in what they store and
-- in what they ask of the carrier.
--
-- __A carrier need not have this__, and most here cannot.  Nothing is lost by
-- lacking it: "Math.LocalComputation.Algorithm.JunctionTree" answers the same
-- question over any 'Math.ValuationAlgebra.ValuationAlgebra' whatever.
module Math.LocalComputation.Divisible
  ( DivisibleValuation(..)
  ) where

import Math.ValuationAlgebra

-- | A valuation algebra whose combination can be undone.
--
-- __Laws.__
--
-- [D1 inverse]
--     @'vDivide' ('combine' f g) g = f@ whenever
--     @'vDomain' g \`domSubset\` 'vDomain' f@ and @g@ is nowhere the semiring's
--     zero.  This is the law HUGIN's correctness rests on and the only one it
--     uses.
--
-- [D2 domain]
--     @'vDomain' ('vDivide' f g) = 'vDomain' f \`domUnion\` 'vDomain' g@ —
--     the same domain rule 'combine' obeys, so a quotient is a valuation like
--     any other.
--
-- [D3 zero]
--     Division by a zero cell gives a zero cell, rather than failing.  The
--     Lauritzen--Spiegelhalter convention, lifted pointwise from
--     'Math.Semiring.sdiv'.
--
-- Checked in "Test.Infer.HuginSpec".
--
-- __D1 is conditional and that is not a weakness.__  A valuation carrying a
-- zero has genuinely lost what was multiplied into it, so no total division
-- could invert it; what D1 asks is that division be an inverse wherever an
-- inverse exists, and D3 fixes the answer where none does.
class ValuationAlgebra v => DivisibleValuation v where
  -- | @f ⊘ g@ — the @g@ removed from @f@, pointwise on the union of the two
  -- domains.
  vDivide :: v -> v -> v
