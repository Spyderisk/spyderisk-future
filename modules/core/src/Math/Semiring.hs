{-# LANGUAGE AllowAmbiguousTypes #-}

-- | __A commutative semiring__, and the idempotence that unlocks a fixpoint.
--
-- This is what a valuation carrier is built over: given a semiring @s@, two
-- carriers come for free —
--
-- @
--   "Math.LocalComputation.Carrier.Table"     Φ_x = S^(Ω_x)          exact, exponential
--   "Math.LocalComputation.Carrier.Factored"  Φ_x = ∏_v (Ω_v → S)    independent, linear
-- @
--
-- __Distributivity is locality.__  For a semiring-valued valuation, the
-- combination\/marginalisation axiom V5 of "Math.ValuationAlgebra" holds iff
-- @'<.>'@ distributes over @'<+>'@: marginalising is a sum, and distributivity
-- is the licence to pull a factor out of it.  Checked in
-- "Test.Infer.SemiringSpec" and "Test.Infer.ValuationSpec".
--
-- A semiring is one way to /obtain/ a valuation algebra; it is not the only
-- one, since the general interface asks only for the elimination forms of
-- "Math.ValuationAlgebra" and "Math.Lattice", not for a semiring underneath
-- them.
--
-- __Remark.__ No algorithm in this library requires a semiring —
-- "Math.LocalComputation.Algorithm.JunctionTree",
-- "Math.LocalComputation.Algorithm.Eliminate", and
-- "Math.LocalComputation.Algorithm.Kleene" are written against
-- "Math.ValuationAlgebra" and "Math.Lattice" alone.  In Spyderisk this class
-- appears in two places: the two carriers above, which need @'<+>'@ and
-- @'<.>'@ to implement marginalisation and combination; and
-- "Spyderisk.Infer.Solver.Enumerate", which folds rows without building a
-- carrier at all, and "Spyderisk.Infer.Solver.Solve".  The interface a
-- specification is written against is 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.LikelihoodCalculationModelSemantics'.
module Math.Semiring
  ( Semiring(..)
  , ssum
  , sproduct
  , Idempotent
  , Absorptive
  , DivisibleSemiring(..)
  , sLte
  ) where

-- | A commutative semiring @(s, '<+>', '<.>', 'zero', 'one')@.
--
-- __Laws.__
--
-- [additive]     @'<+>'@ commutative, associative, with unit 'zero'
-- [multiplicative] @'<.>'@ commutative, associative, with unit 'one'
-- [distributive] @a '<.>' (b '<+>' c) = (a '<.>' b) '<+>' (a '<.>' c)@
-- [annihilation] @'zero' '<.>' a = 'zero'@
--
-- @'<+>'@ is what marginalisation folds with; @'<.>'@ is what combination
-- folds with.  Laws checked in "Test.Infer.SemiringSpec".
--
-- __Remark.__ The instances in this project, of which four of the six are
-- the Boolean semiring — for those a factor is a /relation/, @'<+>'@ is
-- existential quantification, and the modelling content lives in the
-- /state/ ('Spyderisk.Likelihood.Impl.Carrier.MState') rather than in the weight:
--
-- @
--   P      (ℝ≥0, +, ×)       probability     "Math.Semiring.Prob"
--   B      ({0,1}, ∨, ∧)     reachability    "Math.Semiring.Bool"
--   Lvl s  ({0,1}, ∨, ∧)     admissibility   "Spyderisk.Likelihood.Impl.Value.LevelFrame"
--   Ms     ({0,1}, ∨, ∧)     admissibility   "Spyderisk.Likelihood.Impl.Value.Multiset"
--   Cn     ({0,1}, ∨, ∧)     admissibility   "Spyderisk.Likelihood.Impl.Value.Conc"
--   Poss   (Olik, max, min)  possibility     "Spyderisk.Likelihood.Impl.Value.SemiOrdinal"
-- @
--
-- @P@ is the only instance whose @'<.>'@ is not conjunction, and
-- correspondingly the only one whose 'Spyderisk.Likelihood.Impl.Carrier.gateRow' is
-- not an indicator.  @Poss@ is the only one that puts the likelihood scale
-- itself in @s@, and the only one that violates the unit-mass law;
-- 'Spyderisk.Likelihood.Impl.Value.LevelFrame.Lvl' carries the level as a state
-- instead.
class Semiring s where
  zero, one    :: s
  (<+>), (<.>) :: s -> s -> s

infixl 6 <+>
infixl 7 <.>

-- | @'<+>'@ folded over a list; 'zero' when empty.  \(O(n)\).
ssum :: Semiring s => [s] -> s
ssum = foldr (<+>) zero

-- | @'<.>'@ folded over a list; 'one' when empty.  \(O(n)\).
sproduct :: Semiring s => [s] -> s
sproduct = foldr (<.>) one

-- | A semiring whose addition is __idempotent__: @a '<+>' a = a@.
--
-- A marker class: no operations, one law.  An idempotent @'<+>'@ makes the
-- semiring's natural order (see 'sLte') a /distributive lattice/ with @'<+>'@
-- as join and 'zero' as bottom, which is what a fixpoint solver needs — see
-- "Math.Lattice".
--
-- Which instances have it, and what follows:
--
-- @
--   B, Lvl s, Ms, Cn  ({0,1}, ∨, ∧)  idempotent   cycles resolve, order-independent
--   Poss              (Olik, max, min) idempotent   likewise
--   P                 (ℝ≥0, +, ×)      NOT          a cycle drives the mass to ∞
-- @
--
-- __A second idempotence, not implied by this class.__  Every instance here
-- but @P@ also satisfies @a '<.>' a = a@, making them distributive lattices
-- rather than join-semilattices; for the four Boolean ones this is @a ∧ a =
-- a@.  It is what lets a repeated cause be counted twice with no effect.  An
-- algorithm needing it says so — 'Absorptive' is where it says it.
class Semiring s => Idempotent s

-- | A semiring that is a __distributive lattice__: @'<.>'@ is meet, @'<+>'@ is
-- join, and the two absorb.
--
-- A marker class, no operations.  It is the second idempotence 'Idempotent'
-- mentions and does not imply, stated with the consequence that makes it
-- useful:
--
-- __Laws.__
--
-- [idempotent @'<.>'@]  @a '<.>' a = a@
-- [absorption]          @a '<.>' (a '<+>' b) = a@
--
-- The second follows from the first with distributivity and is the one an
-- algorithm actually calls on: it says a value already contains anything it
-- was summed into, so combining a marginal of a thing back into that thing
-- changes nothing.  That is the whole hypothesis of the idempotent
-- junction-tree architecture, and 'Math.LocalComputation.Idempotence' is where
-- it is lifted to valuations.
--
-- == Which instances have it, and what follows
--
-- @
--   B, Lvl s, Ms, Cn  ({0,1}, ∨, ∧)    ABSORPTIVE   the idempotent architecture
--   Poss              (Olik, max, min) ABSORPTIVE   likewise
--   P                 (ℝ≥0, +, ×)      no           0.5 × (0.5 + 0.2) ≠ 0.5
-- @
--
-- __The complement of 'DivisibleSemiring', and exactly so.__  A carrier here
-- has one or the other and never both, because @a '<.>' a = a@ is precisely
-- the statement that a repeated factor left nothing behind to divide out.  So
-- the two classes cut the carriers in half and each unlocks the architecture
-- the other refuses; see @idempotent\/THE-TWO-MARKERS-PARTITION-THE-CARRIERS@.
--
-- Laws checked in "Test.Infer.IdempotentSpec".
class Idempotent s => Absorptive s

-- | A semiring whose multiplication can be __undone__: division, where
-- 'Idempotent' is the marker that says it cannot be.
--
-- __Laws.__
--
-- [inverse]  @'sdiv' (a '<.>' b) b = a@   for every @b@ other than 'zero'
-- [zero]     @'sdiv' 'zero' 'zero' = 'zero'@
--
-- Equivalently: the non-'zero' elements form a group under @'<.>'@.  The
-- restriction is not squeamishness — annihilation says @'zero' '<.>' a =
-- 'zero'@ for every @a@, so 'zero' destroys its argument and no function can
-- recover it.  The second law is the /Lauritzen--Spiegelhalter convention/,
-- @0/0 = 0@: it is the choice that makes division total, and it is the right
-- choice because the only place a zero divisor arises is a separator that
-- carries no mass, whose clique carries none either.
--
-- == Which instances have it, and what follows
--
-- @
--   P                 (ℝ≥0, +, ×)      DIVISIBLE      HUGIN is available
--   B, Lvl s, Ms, Cn  ({0,1}, ∨, ∧)    no             ∧ is min on {0,1}
--   Poss              (Olik, max, min) no             @semiring\/MIN-HAS-NO-INVERSE@
-- @
--
-- __@P@ is the only one__, and it is no coincidence that it is also the only
-- one that is not 'Idempotent': an idempotent @'<.>'@ has @a '<.>' a = a@, so
-- multiplication collapses information rather than accumulating it, and there
-- is nothing to divide back out.  The two classes are close to complementary
-- here, and that is the structural reason
-- "Math.LocalComputation.Algorithm.JunctionTree" is written in the
-- Shenoy--Shafer architecture: it is the one that runs over every carrier.
-- "Math.LocalComputation.Algorithm.Hugin" is the same answer by division, and
-- is available to @P@ alone.
--
-- Laws checked in "Test.Infer.HuginSpec".
class Semiring s => DivisibleSemiring s where
  -- | @a \`sdiv\` b@ — the @b@ removed from @a@.
  sdiv :: s -> s -> s

-- | The natural order: @a ≤ b@ iff @a '<+>' b = b@.
--
-- __Defined for every semiring, a partial order only for an 'Idempotent'
-- one.__  Reflexivity is @a '<+>' a = a@, which is idempotence itself, so
-- without the marker this is merely a relation — on @(ℝ≥0, +, ×)@ it fails
-- even to be reflexive, @0.5 + 0.5 ≠ 0.5@.  The constraint is 'Semiring'
-- rather than 'Idempotent' because the /computation/ never needed the law:
-- what needs it is the claim that the result orders anything, and that claim
-- is 'Idempotent' 's to make.
--
-- Requires 'Eq' at the call site; 'Idempotent' does not, so a carrier with no
-- decidable equality can be idempotent.
sLte :: (Semiring s, Eq s) => s -> s -> Bool
sLte a b = a <+> b == b
