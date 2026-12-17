{-# LANGUAGE DataKinds #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The lattice laws, and the one property a fixpoint solver actually
-- consumes: __monotonicity of combination__.
--
-- Without it, Kleene iteration converges to /a/ fixpoint rather than the
-- /least/ one, and which one depends on the iteration order — which is the
-- order-dependence the whole architecture exists to remove.  It is checked
-- here exhaustively over the ordinal scale, which is small enough to enumerate.
--
-- Monotonicity is a law of 'Math.Lattice.OrderedValuationAlgebra',
-- not of 'Lattice': it relates two independent structures, and 'Level' below
-- is the standing evidence that they are independent.
--
-- == Where the laws live
--
-- 'Lattice' supplies @⊔@ and @⊑@ and states no law: they are the fibrewise
-- sum and its induced relation, available to every
-- 'SemiringValuationAlgebra' (laws C4 and C5).  That they /order/ anything is
-- 'IdempotentValuation' 's claim, and it is the claim checked here.  @Tab P@
-- is the standing counterexample: a 'Lattice' whose join is not idempotent,
-- and the reason the two classes are separate.
module Test.Infer.LatticeSpec (tests, Level(..)) where

import Math.Graph (NodeId(..))

import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.Impl.Carrier.Factored (Fac, Width(..), facBottom)
import Math.Lattice
import Math.Semiring.Prob (P(..))
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss(..))
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Test.Harness

x, y :: ClassId
[x, y] = map NodeId [1, 2]

allOlik :: [Olik]
allOlik = [minBound .. maxBound]

-- | Every valuation on the unit domain @[x]@: 25 of them.
allOn :: ClassId -> [Tab Poss]
allOn c = [ boolTab [c] (\at -> Poss (if at c then t else f))
          | t <- allOlik, f <- allOlik ]

-- | A handful on the pair domain, enough for the monotonicity check without
-- 625 combinations.
someOnPair :: [Tab Poss]
someOnPair =
  [ boolTab [x, y] (\at -> Poss (g (at x) (at y)))
  | g <- [ \a b -> if a && b then LVeryHigh else LNegligible
         , \a b -> if a == b then LHigh else LLow
         , \a _ -> if a then LMedium else LHigh
         , \_ b -> if b then LLow else LVeryHigh ] ]

-- | Every valuation on @[x]@ over the __probability__ semiring, at four
-- weights.  16 of them, which is enough: what they witness is a single
-- inequality.
allOnP :: ClassId -> [Tab P]
allOnP c = [ boolTab [c] (\at -> P (if at c then t else f))
           | t <- ws, f <- ws ]
  where ws = [0, 0.25, 0.5, 1]

-- | A lattice on __plain levels__: no domains, no combination, no
-- marginalisation.
--
-- This exists to be compiled.  'Lattice' has no superclass, so a value type
-- with no valuation-algebra structure whatever is a legal instance — and that
-- is the shape of the Java Spyderisk's algorithm, which carries one level per
-- class and never forms a factor.  Restoring the superclass would make this
-- module fail to build, which is the point of it.
--
-- A value lattice has one fibre, and no frame to build a bottom over — which
-- costs nothing, because 'Lattice' has no least element.
newtype Level = Level Olik deriving (Eq, Show)

instance Lattice Level where
  vJoin (Level a) (Level b) = Level (max a b)
  vLte  (Level a) (Level b) = a <= b

-- | @max@ is idempotent, so the order is real and 'lascend' may ascend it.
instance IdempotentValuation Level

-- | The laws of 'Math.Lattice.Lattice', the one a fixpoint solver actually
-- consumes, and the carriers' least elements.
--
-- Checks: join is a commutative, idempotent, associative semilattice; the order
-- agrees with the join; __combination is monotone__; that ascent terminates on
-- a finite scale; that a carrier's bottom is least and has the right domain;
-- and that a lattice needs no valuation algebra ('Level').
--
-- The bottom checks are of
-- 'Math.LocalComputation.Carrier.Table.tabBottom' and
-- 'Math.LocalComputation.Carrier.Factored.facBottom', not of a class member:
-- a least element is a /construction/ at a frame, so it belongs to the carriers
-- that have frames and not to 'Math.Lattice.Lattice'.
tests :: [Test]
tests =
  [ ("lattice/bottom-is-least", do
      sequence_ [ assertBool ("bottom <= " ++ show f) (vLte (tabBottom [(x, 2)]) f)
                | f <- allOn x ])

  , ("lattice/bottom-has-the-right-domain", do
      assertEqual "dom" (domain [x, y]) (vDomain (tabBottom [(y, 2), (x, 2)] :: Tab Poss))
      assertEqual "dom" (domain [x, y])
                  (vDomain (facBottom (Width 2) [(y, 2), (x, 2)] :: Fac Poss)))

  , ("lattice/join-is-a-semilattice", do
      let fs = allOn x
      sequence_ [ assertEqual "comm"  (vJoin a b) (vJoin b a) | a <- fs, b <- fs ]
      sequence_ [ assertEqual "idem"  a (vJoin a a)           | a <- fs ]
      sequence_ [ assertEqual "assoc" (vJoin (vJoin a b) c) (vJoin a (vJoin b c))
                | a <- fs, b <- fs, c <- take 5 fs ])

  , ("lattice/order-agrees-with-join", do
      let fs = allOn x
      sequence_ [ assertEqual ("lte vs join for " ++ show a ++ " " ++ show b)
                              (vJoin a b == b) (vLte a b)
                | a <- fs, b <- fs ])

  , ("lattice/THE-JOIN-IS-THE-SUM", do
      -- C5.  'vJoin' is not a second operation beside 'vPlus'; it is that
      -- operation, and this is why 'Lattice' can be a superclass of
      -- 'SemiringValuationAlgebra' rather than an opt-in beside it.
      --
      -- Checked on BOTH carriers, and the second is the point: C5 holds at
      -- @Tab P@, where the join laws all fail.  The identity is unconditional;
      -- only its consequences need 'IdempotentValuation'.
      sequence_ [ assertEqual ("join vs sum for " ++ show a ++ " " ++ show b)
                              (vPlus a b) (vJoin a b)
                | a <- allOn x, b <- allOn x ]
      sequence_ [ assertEqual "join vs sum over P" (vPlus a b) (vJoin a b)
                | a <- allOnP x, b <- allOnP x ])

  , ("lattice/THE-ORDER-IS-THE-INDUCED-ONE", do
      -- C4.  @⊑@ is the fibrewise sum's natural relation, on the nose.
      -- Stated over @Tab P@ too, where it is a relation and not an order:
      -- the equation holds regardless, which is exactly the distinction
      -- 'IdempotentValuation' draws.
      sequence_ [ assertEqual ("lte vs sum for " ++ show a ++ " " ++ show b)
                              (vPlus a b == b) (vLte a b)
                | a <- allOn x, b <- allOn x ]
      sequence_ [ assertEqual "lte vs sum over P" (vPlus a b == b) (vLte a b)
                | a <- allOnP x, b <- allOnP x ])

  , ("lattice/A-NON-IDEMPOTENT-CARRIER-IS-STILL-A-LATTICE", do
      -- Why the marker exists.  @Tab P@ has @⊔@ and @⊑@ — the code above
      -- called them — and its join is not idempotent, so 'vLte' is not even
      -- reflexive.  Withholding the /instance/ would have withheld a
      -- computation the carrier can perform; withholding the /marker/
      -- withholds only the law, which is what a fixpoint solver asks for.
      --
      -- @kleeneFlat \@(Tab P)@ therefore does not compile.  That is the
      -- assertion; what follows shows the instance it would have used is not
      -- vacuous, and that its laws genuinely fail.
      let half = boolTab [x] (\at -> P (if at x then 0.5 else 0.5)) :: Tab P
      assertBool "join is not idempotent"  (vJoin half half /= half)
      assertBool "order is not reflexive"  (not (vLte half half))
      -- and the ordinal carrier, side by side, where both hold.
      let poss = boolTab [x] (\at -> Poss (if at x then LMedium else LLow))
                   :: Tab Poss
      assertEqual "join is idempotent"     poss (vJoin poss poss)
      assertBool  "order is reflexive"     (vLte poss poss))

  , ("lattice/combine-is-monotone", do
      -- THE law a fixpoint solver consumes.  f <= g  ==>  f (x) h <= g (x) h.
      let fs = allOn x
      sequence_ [ assertBool ("monotone: " ++ show f ++ " <= " ++ show g)
                             (vLte (marginalise (domSingleton x) (combine f h))
                                   (marginalise (domSingleton x) (combine g h)))
                | f <- fs, g <- fs, vLte f g, h <- someOnPair ])

  , ("lattice/ascent-terminates-on-a-finite-scale", do
      -- The ordinal scale has five levels, so any monotone step stabilises.
      -- Checked by taking the step that joins in a fixed constant.
      let bump = vJoin (boolTab [x] (\at -> Poss (if at x then LMedium else LLow)))
      case lascend 100 bump (tabBottom [(x, 2)] :: Tab Poss) of
        Left  _ -> assertBool "budget exhausted on a finite lattice" False
        Right v -> assertEqual "reaches the constant" LMedium (readAt v x PSingleton))

  , ("lattice/a-lattice-needs-no-valuation-algebra", do
      -- 'Level' has no domain, no combine and no marginalise, and it is a
      -- Lattice.  That this module compiles is the assertion; the run-time
      -- checks below merely confirm the instance is not vacuous.
      --
      -- It matters because Kleene's ascent needs the order and nothing else:
      -- 'lascend' is Lattice-constrained, and the Java Spyderisk's algorithm
      -- is exactly this shape.
      assertBool "least is least" (vLte (Level LNegligible) (Level LHigh))
      assertEqual "join is max" (Level LHigh) (vJoin (Level LLow) (Level LHigh))
      case lascend 100 (vJoin (Level LMedium)) (Level LNegligible) of
        Left  _ -> assertBool "budget exhausted on a five-point scale" False
        Right v -> assertEqual "ascends to the constant" (Level LMedium) v)
  ]

-- | A Boolean-frame table: every class at size 2, and the assignment handed
-- to the caller as a 'Bool'.  Populations live in the frame now
-- ("Spyderisk.Likelihood.Impl.Carrier.Table"), so a fixture that means bits has to say
-- so.
boolTab :: [ClassId] -> ((ClassId -> Bool) -> s) -> Tab s
boolTab cs f = mkTab [ (c, 2) | c <- cs ] (\at -> f ((/= 0) . at))
