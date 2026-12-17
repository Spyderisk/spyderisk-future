{-# LANGUAGE PatternSynonyms #-}
-- | The semiring laws, and the 'Idempotent' marker's one law.
--
-- Checked exhaustively where the carrier is finite ('Poss', 'B') and on a
-- sampled grid where it is not ('P').  The distributive law is singled out
-- because it is not decoration: V5 --- the licence to compute locally at all
-- --- holds for a semiring-valued carrier exactly when @'<.>'@ distributes
-- over @'<+>'@.  A semiring that failed it would still typecheck and would
-- still run, and every answer would depend on the elimination order.
module Test.Infer.SemiringSpec (tests) where

import Math.Semiring
import Spyderisk.Vocab.Population (share)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik, Opop(..), invert, lN, lS)
import Spyderisk.Likelihood.API.Gate (pattern OneToOne, pattern ManyToOne)
import Spyderisk.Likelihood.Impl.Value.SemiBool (B(..))
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss(..))
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Test.Harness

possAll :: [Poss]
possAll = map Poss [minBound .. maxBound]

boolAll :: [B]
boolAll = [B False, B True]

probGrid :: [P]
probGrid = map P [0, 0.25, 0.5, 1, 2.5]

-- | The five laws, over any list of sample values, with a supplied equality.
semiringLaws :: (Semiring s, Show s) => String -> (s -> s -> Bool) -> [s] -> IO ()
semiringLaws lbl eq xs = do
  let chk m a b = assertBool (lbl ++ "/" ++ m ++ ": " ++ show a ++ " vs " ++ show b)
                             (eq a b)
  sequence_ [ chk "add-comm"  (a <+> b) (b <+> a) | a <- xs, b <- xs ]
  sequence_ [ chk "mul-comm"  (a <.> b) (b <.> a) | a <- xs, b <- xs ]
  sequence_ [ chk "add-assoc" ((a <+> b) <+> c) (a <+> (b <+> c))
            | a <- xs, b <- xs, c <- xs ]
  sequence_ [ chk "mul-assoc" ((a <.> b) <.> c) (a <.> (b <.> c))
            | a <- xs, b <- xs, c <- xs ]
  sequence_ [ chk "add-unit"  (zero <+> a) a | a <- xs ]
  sequence_ [ chk "mul-unit"  (one  <.> a) a | a <- xs ]
  sequence_ [ chk "annihil"   (zero <.> a) zero | a <- xs ]
  sequence_ [ chk "distrib"   (a <.> (b <+> c)) ((a <.> b) <+> (a <.> c))
            | a <- xs, b <- xs, c <- xs ]

near :: P -> P -> Bool
near (P a) (P b) = abs (a - b) <= 1e-9

-- | The 'Math.Semiring.Semiring' laws, and the one law of
-- the 'Math.Semiring.Idempotent' marker.
--
-- Checks all four semiring laws for @P@, @Poss@ and @B@; that @Poss@ and @B@
-- are idempotent in both operations while @P@ is idempotent in neither; that
-- 'Math.Semiring.sLte' is the scale order; and the ordinal
-- properties @lS@ and @lN@ obey — involution, De Morgan duality, and
-- monotonicity in the population.
tests :: [Test]
tests =
  [ ("semiring/prob-laws", semiringLaws "P" near probGrid)

  , ("semiring/poss-laws", semiringLaws "Poss" (==) possAll)

  , ("semiring/bool-laws", semiringLaws "B" (==) boolAll)

  , ("semiring/poss-is-idempotent", do
      -- The Idempotent law, exhaustively.  This one line of algebra is what
      -- gives the ordinal instance a Lattice and hence cycles.
      sequence_ [ assertEqual "a + a" a (a <+> a) | a <- possAll ]
      -- and the stronger multiplicative idempotence, which is why a repeated
      -- cause is never over-counted
      sequence_ [ assertEqual "a . a" a (a <.> a) | a <- possAll ])

  , ("semiring/bool-is-idempotent", do
      sequence_ [ assertEqual "a + a" a (a <+> a) | a <- boolAll ]
      sequence_ [ assertEqual "a . a" a (a <.> a) | a <- boolAll ])

  , ("semiring/prob-is-NOT-idempotent", do
      -- Recorded as a fact, not an omission: it is the reason SemiProb has no
      -- Lattice instance and so no fixpoint solver.
      assertBool "0.5 + 0.5 /= 0.5" (not (near (P 0.5 <+> P 0.5) (P 0.5)))
      assertBool "0.5 * 0.5 /= 0.5" (not (near (P 0.5 <.> P 0.5) (P 0.5))))

  , ("semiring/natural-order-is-the-scale-order", do
      -- sLte, derived from (<+>) alone, must agree with the ordinal scale's own
      -- ordering.  If it did not, every fixpoint would ascend the wrong way.
      sequence_ [ assertEqual ("sLte " ++ show a ++ " " ++ show b)
                              (unPoss a <= unPoss b) (sLte a b)
                | a <- possAll, b <- possAll ])

  , ("semiring/bool-natural-order", do
      assertBool "False <= True"  (sLte (B False) (B True))
      assertBool "not True <= False" (not (sLte (B True) (B False))))

  , ("ordinal/invert-is-an-involution", do
      sequence_ [ assertEqual "invert twice" l (invert (invert l))
                | l <- [minBound .. maxBound :: Olik] ])

  , ("ordinal/lN-and-lS-are-de-morgan-duals", do
      sequence_ [ assertEqual "lS = invert . lN . invert"
                              (lS p k) (invert (lN (invert p) k))
                | p <- [minBound .. maxBound], k <- [minBound .. maxBound] ])

  , ("ordinal/lN-and-lS-are-monotone-in-the-population", do
      -- More instances make "all fire" less possible and "at least one fires"
      -- more possible.  This monotonicity is what a fixpoint solver relies on.
      sequence_ [ assertBool "lN falls" (lN p k >= lN p k')
                | p <- [minBound .. maxBound]
                , k <- [minBound .. maxBound], k' <- [k .. maxBound] ]
      sequence_ [ assertBool "lS rises" (lS p k <= lS p k')
                | p <- [minBound .. maxBound]
                , k <- [minBound .. maxBound], k' <- [k .. maxBound] ])

  , ("semiring/MIN-HAS-NO-INVERSE", do
      -- Not a design decision: a counterexample.  min collapses every argument
      -- at or above the other onto the same result, so knowing @min a b@ and
      -- @a@ does not determine @b@, and no function can.
      --
      -- This is why "Math.LocalComputation.Algorithm.JunctionTree" is written in the
      -- Shenoy-Shafer architecture rather than HUGIN: that one divides a bag by
      -- its separator, and the ordinal carriers could not supply the division.
      -- The choice is load-bearing rather than incidental, and this is the
      -- reason it is.
      let a = Poss minBound
          b = Poss (toEnum 1 :: Olik)
          c = Poss (toEnum 2 :: Olik)
      assertEqual "min loses the argument" (a <.> b) (a <.> c)
      assertBool  "yet the arguments differ" (b /= c)
      -- And the same idempotence is what buys cycles: a <.> a == a.
      assertEqual "multiplicatively idempotent too" a (a <.> a))

  , ("ordinal/effective-N-divides-for-many-to-one", do
      -- Index subtraction is division on a log scale, which is the ordinal
      -- scale's whole reason for existing.
      -- PVeryMany (index 4) over PFew (index 1) leaves index 3, PMany.
      assertEqual "many parents / few children" PMany
                  (share ManyToOne PVeryMany PFew)
      assertEqual "and over PSome, index 2" PSome
                  (share ManyToOne PVeryMany PSome)
      assertEqual "clamped at the bottom" PSingleton
                  (share ManyToOne PFew PVeryMany)
      assertEqual "one-to-one ignores both" PSingleton
                  (share OneToOne PVeryMany PVeryMany))
  ]
