{-# LANGUAGE ConstraintKinds #-}

-- | The fixpoint ascent, and the constraint a cyclic solver runs under.
--
-- "Math.ValuationAlgebra" is enough for an /acyclic/ model: combine and
-- marginalise, in an order the graph permits.  A cycle has no such order, and
-- the answer here is a least fixpoint, which needs a genuine join and a
-- monotone step.
--
-- __The order comes from the semiring, and so needs no separate structure.__
-- Every semiring has a natural preorder, @a ≤ b@ iff @a <+> c = b@ for some
-- @c@; when @<+>@ is idempotent this collapses to @a <+> b = b@ and is a
-- partial order with @<+>@ as join and 'Math.Semiring.zero' as bottom.  That
-- is why 'Lattice' is a __superclass__ of
-- 'Math.ValuationAlgebra.SemiringValuationAlgebra' rather than an opt-in
-- beside it, and why the operations are always available while the laws are
-- 'IdempotentValuation' 's to claim.
--
-- __This module is below "Math.ValuationAlgebra" and imports nothing.__  It
-- has to be: the superclass points this way, so the algebra imports the order
-- and not the reverse.  Which is also why
-- 'Math.ValuationAlgebra.OrderedValuationAlgebra' — the conjunction a cyclic
-- solver runs under — is stated there rather than here.  Nothing in this
-- module knows what a factor is.
--
-- __Idempotence is not enforced by the types__, only by the marker.  A carrier
-- may omit 'IdempotentValuation' and still compute a join: @(ℝ≥0, +, ×)@ has a
-- natural order and Kleene iteration on it converges upward, driving a loop's
-- likelihood to 1.  Idempotence is what makes the
-- least fixpoint the model's intended semantics rather than an artefact of
-- iterating, so an algorithm that depends on that asks for the marker and gets
-- refused at @Tab P@.
module Math.Lattice
  ( Lattice(..)
  , IdempotentValuation
  , lascend
  ) where

-- | __⊔ and ⊑ within one fibre.__  The order a fixpoint solver ascends.
--
-- Valuations are fibred over domains, \(\Phi = \bigsqcup_d \Phi_d\), and these
-- two operations stay inside a fibre where the algebra's move between them:
--
-- @
--   combine      : Φ_d × Φ_e → Φ_{d∪e}     BETWEEN fibres, upward
--   marginalise  : Φ_d → Φ_x   (x ⊆ d)     BETWEEN fibres, downward
--   ---------------------------------------------------------------
--   vJoin, vLte  : within ONE fibre
-- @
--
-- __The operations always exist; the laws do not.__  Every fibrewise sum
-- induces the relation \(f \le g \iff f \oplus g = g\), so a
-- 'Math.ValuationAlgebra.SemiringValuationAlgebra' can always answer 'vJoin'
-- and 'vLte' — which is why this is a __superclass__ of it, and why 'vJoin' is
-- never a separate computation from 'Math.ValuationAlgebra.vPlus' (law C5).
-- Whether the answer /orders/ anything is
-- a different question, and the one 'IdempotentValuation' settles: reflexivity
-- of \(\le\) is @f ⊕ f = f@, which is idempotence itself.  On @Tab P@ the
-- operations are total and the laws below all fail, @0.5 + 0.5 ≠ 0.5@.
--
-- So the laws are stated at 'IdempotentValuation' and not here, and a solver
-- that needs them asks for that class.  Checked in "Test.Infer.LatticeSpec".
--
-- __No superclass.__  A __pure value lattice__ is a legal instance — levels
-- under @max@ and @≤@, with no factors, no domains and no marginalisation.
-- That is the shape of 'Spyderisk.Likelihood.Impl.Value.Triple', which satisfies a
-- valuation algebra only vacuously and is a 'Lattice' outright.
--
-- __There is no least element here.__  A bottom consumes no valuation, so it
-- must be handed the shape of the fibre to build in, which is a
-- 'Math.LocalComputation.Frame.Frame' and so a carrier's.  The table-shaped
-- carriers export their own
-- ('Math.LocalComputation.Carrier.Table.tabBottom',
-- 'Math.LocalComputation.Carrier.Factored.facBottom');
-- 'Math.Lattice.lascend' and "Math.LocalComputation.Algorithm.Kleene" take the
-- floor of an ascent as a parameter.
class Lattice v where
  -- | @⊔@, the fibrewise join.  For a
  -- 'Math.ValuationAlgebra.SemiringValuationAlgebra' this /is/
  -- 'Math.ValuationAlgebra.vPlus' (law C5) — note it is not
  -- 'Math.ValuationAlgebra.combine', which lifts @'Math.Semiring.<.>'@ rather
  -- than @'Math.Semiring.<+>'@.
  --
  -- Requires @vDomain f == vDomain g@; undefined on unequal domains.
  vJoin :: v -> v -> v

  -- | @⊑@.  Requires @vDomain f == vDomain g@.
  vLte :: v -> v -> Bool

-- | __The marker: the induced order really is one.__  No operations, one law.
--
-- @
--   [idempotent ⊔]  vJoin f f == f
-- @
--
-- The carrier-level 'Math.Semiring.Idempotent', and it is the hypothesis under
-- which a fixpoint solver is available.  Given it, 'vJoin' is a genuine join —
-- commutative, associative and idempotent — and 'vLte' the partial order
-- @vJoin f g == g@; without it both are merely total functions, and
-- 'Math.Lattice.lascend' ascends to whatever iterating happens to reach rather
-- than to the least fixpoint.  On @(ℝ≥0, +, ×)@ that difference is visible:
-- Kleene converges upward there, driving a loop's likelihood to 1.
--
-- __Why a marker and not an instance constraint.__  'vJoin' and
-- 'Math.ValuationAlgebra.vPlus' are the same computation, so gating the
-- /instance/ on idempotence would withhold an operation the carrier can
-- perform in order to withhold a law it cannot satisfy.  The law is what an
-- algorithm needs, so the law is what it asks for.
--
-- __Laws.__  Checked in "Test.Infer.LatticeSpec"; the identity tying it to the
-- semiring is @lattice\/THE-JOIN-IS-THE-SUM@.
class Lattice v => IdempotentValuation v

-- | Kleene ascent: iterate @f@ from @x@ until it stops rising, or give up.
--
-- Returns @Left@ with the last iterate if the budget runs out, so a caller
-- cannot mistake a truncated run for a converged one.  On a finite lattice
-- (which the ordinal scale is) convergence is guaranteed and the budget catches
-- only a non-monotone step.
--
-- The step is @x ⊔ f x@, so the sequence ascends whether or not @f@ is
-- inflationary; monotonicity of @f@ is required and unchecked.
--
-- __Needs 'IdempotentValuation' and no valuation algebra__: the step is a
-- parameter, so nothing here knows what a factor is — but "ascends" and
-- "stops rising" are claims about an order, so the marker and not merely
-- 'Lattice' is what makes them true.
lascend :: IdempotentValuation v => Int -> (v -> v) -> v -> Either v v
lascend budget f = go budget
  where
    go 0 x = Left x
    go n x
      | vLte x' x = Right x
      | otherwise = go (n - 1) x'
      where x' = vJoin x (f x)
