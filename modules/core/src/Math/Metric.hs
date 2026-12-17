-- | __A metric__, in which an approximate law is stated.
--
-- A carrier that approximates satisfies V1--V5 \"within \(\varepsilon\)\",
-- which needs a distance obeying the __triangle inequality__; see 'dist'.
--
-- A class of its own: a metric says nothing about domains, combination or
-- marginalisation.
module Math.Metric
  ( MetricSpace(..)
  , withinEps
  ) where

-- | A distance on @a@.
--
-- __Laws.__  Checked for every instance in "Test.Infer.SemiringValuationSpec".
--
-- [M1 identity of indiscernibles]
--     @'dist' a b == 0@ if and only if @a == b@
--
-- [M2 symmetry]
--     @'dist' a b == 'dist' b a@
--
-- [M3 triangle]
--     @'dist' a c <= 'dist' a b + 'dist' b c@
--
-- [M4 fibres]
--     For a valuation carrier, @'Math.ValuationAlgebra.vDomain' a \/=
--     'Math.ValuationAlgebra.vDomain' b@ implies @'dist' a b = @ infinity.
--     Comparing valuations on different domains is meaningless, and an
--     /extended/ metric — one allowed to return infinity — is the standard way
--     to say so without breaking M3.
--
-- __Non-negativity is a consequence, not a law__:
-- \(0 = d(a,a) \le d(a,b) + d(b,a) = 2 d(a,b)\) by M3 and M2.
--
-- __M3 is what makes an approximate law compose.__  Under it, @k@ operations
-- each accurate to \(\varepsilon\) compose to \(k\varepsilon\).
class MetricSpace a where
  dist :: a -> a -> Double

-- | @a@ and @b@ agree to within @eps@.  The form every lax law is stated in.
--
-- @'withinEps' 0@ is equality whenever M1 holds, so under
-- 'Math.ValuationAlgebra.Exact' — the discrete metric at
-- @'Math.ValuationAlgebra.vEps' = 0@ — every lax law reads as its strict form.
withinEps :: MetricSpace a => Double -> a -> a -> Bool
withinEps eps a b = dist a b <= eps
