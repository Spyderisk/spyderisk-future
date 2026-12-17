{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __S13, the propagated triple__: the Java Spyderisk's algorithm, as this
-- library's cheapest solver.
--
-- One value per class, no frame, no factor, no treewidth.  It reaches exactly
-- one algorithm — 'Math.LocalComputation.Algorithm.Kleene.kleeneValues' — and that is the
-- point of it rather than a limitation.
--
-- == What these tests establish
--
--   * that a value lattice with a gate /evaluator/ solves a model at all,
--     which is the standing evidence that
--     'Math.Lattice.Lattice' needs no valuation algebra;
--   * that cycles are native, because a fixpoint needs no order;
--   * where the propagated triple __loses__ against the exact population of
--     "Spyderisk.Likelihood.Impl.Value.Multiset", and that it is composition rather than
--     any single fold.
module Test.Infer.TripleSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (emptyGraph)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.Impl.Value.Triple
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal
         (Olik(..), Opop(..), Spread, Invertible, DeMorganLik(..), JavaLik(..))
import Test.Build (addNodes, edge)
import Spyderisk.Infer
import Test.Harness

-- | A positive, one-to-one edge at the given quantifier.
posE :: Quantifier -> Opop -> EdgeSpec Opop
posE q k = EdgeSpec OneToOne k q Positive

-- | @A → B → C@: a prior, and two classes that read it through @q@.
chainL :: Quantifier -> Opop -> v -> ([ClassId], Network v Opop)
chainL q k p = (ns, mkNetwork t
  [ (a, Input k p)
  , (b, Gated (mkGate k Disjunctive [posE q k]))
  , (c, Gated (mkGate k Disjunctive [posE q k])) ])
  where
    (ns@[a, b, c], t0) = addNodes 3 emptyGraph
    t = edge b c (edge a b t0)

-- | @E → A@, @A ⇄ B@: a cycle, driven from outside.
cycleL :: v -> ([ClassId], Network v Opop)
cycleL p = (ns, mkNetwork t
  [ (e, Input PSingleton p)
  , (a, Gated (mkGate PSingleton Disjunctive
                 [posE Existential PSingleton, posE Existential PSingleton]))
  , (b, Gated (mkGate PSingleton Disjunctive [posE Existential PSingleton])) ])
  where
    (ns@[e, a, b], t0) = addNodes 3 emptyGraph
    t = edge a b (edge b a (edge e a t0))

solved :: (Spread v Opop, Invertible v, Ord v, Bounded v)
       => Network v Opop -> Map.Map ClassId (Triple v)
solved net = mustConverge ((runSolverOn (triples 100)) net)

-- | The propagated triple.
--
-- Checks: that a chain propagates its prior; that a cycle converges without
-- any cycle machinery; that the triple's three levels are ordered; that the
-- spread model is what distinguishes the two variants; and that propagating
-- rather than computing the triple is what loses under composition.
--
-- All but 'triple/THE-SPREAD-MODEL-IS-THE-ONLY-DIFFERENCE' run under
-- 'DeMorganLik' — any one spread model exercises the machinery equally, and
-- that test is the one place the two are compared.
tests :: [Test]
tests =
  [ ("triple/a-chain-carries-the-prior", do
      -- Population one, so the spread model does nothing and the answer is
      -- just the prior copied twice.  If this fails nothing below means
      -- anything.
      sequence_
        [ do let ([_, _, c], net) = chainL Existential PSingleton (DeMorganLik p)
             assertEqual ("prior " ++ show p) p
                         (unDeMorganLik (tTypical (solved net Map.! c)))
        | p <- [LLow, LMedium, LHigh] ])

  , ("triple/A-CYCLE-NEEDS-NO-CYCLE-MACHINERY", do
      -- No unrolling, no condensation, no interface enumeration: a fixpoint
      -- needs no order, so feedback costs nothing.  This is what the value
      -- architecture buys, and it is why the Java system never had a cycle
      -- problem.
      sequence_
        [ do let ([_, a, b], net) = cycleL (DeMorganLik p)
             assertEqual ("A at " ++ show p) p
                         (unDeMorganLik (tTypical (solved net Map.! a)))
             assertEqual ("B at " ++ show p) p
                         (unDeMorganLik (tTypical (solved net Map.! b)))
        | p <- [LNegligible, LLow, LMedium, LHigh, LVeryHigh] ])

  , ("triple/the-three-levels-are-ordered", do
      -- all-of <= typical <= any-of, at every population and level: "all of
      -- them fire" is never easier than a typical member, "at least one" never
      -- harder.  The invariant vJoin has to preserve.
      sequence_
        [ do let t = tripleOf k (DeMorganLik p)
             assertBool (show (k, p) ++ ": all <= typical")
                        (tAll t <= tTypical t)
             assertBool (show (k, p) ++ ": typical <= any")
                        (tTypical t <= tAny t)
        | k <- [minBound .. maxBound], p <- [minBound .. maxBound] ])

  , ("triple/at-population-one-the-triple-is-flat", do
      -- A singleton population has one member, so all three readings coincide
      -- and the spread model is inert.  Every divergence between the carriers
      -- is therefore a statement about populations and nothing else.
      sequence_
        [ do let t = tripleOf PSingleton (DeMorganLik p)
             assertEqual (show p) (Triple (DeMorganLik p) (DeMorganLik p) (DeMorganLik p)) t
        | p <- [minBound .. maxBound] ])

  , ("triple/THE-SPREAD-MODEL-IS-THE-ONLY-DIFFERENCE", do
      -- DeMorganLik decays a level at a time; JavaLik saturates at once.  Both
      -- are propagated identically, so any disagreement between two runs of
      -- this solver is the spread model and never the algorithm.
      let k = PFew
      assertEqual "DeMorgan all-of" LMedium
                  (unDeMorganLik (tAll (tripleOf k (DeMorganLik LHigh))))
      assertEqual "JavaLUT all-of"  LNegligible
                  (unJavaLik (tAll (tripleOf k (JavaLik LHigh))))
      assertEqual "and they agree on any-of"
                  (unDeMorganLik (tAny (tripleOf k (DeMorganLik LHigh))))
                  (unJavaLik     (tAny (tripleOf k (JavaLik     LHigh)))))

  , ("triple/PROPAGATING-COMPOUNDS-WHERE-COMPUTING-WOULD-NOT", do
      -- The composition failure, isolated, and it runs in BOTH directions.
      --
      -- At each hop the child's triple is RE-DERIVED from its typical level
      -- and its population rather than tracked, so the spread model is applied
      -- again.  Minimum and maximum are a sufficient statistic for ONE fold;
      -- a second fold re-spreads an already-spread value.
      --
      -- Universal: each hop takes the weakest member, so the level decays,
      -- and the decay accumulates.
      let ([_, ub, uc], unet) = chainL Universal PFew (DeMorganLik LHigh)
          us = solved unet
      assertEqual "universal, one hop"  LMedium (unDeMorganLik (tTypical (us Map.! ub)))
      assertEqual "universal, two hops" LLow    (unDeMorganLik (tTypical (us Map.! uc)))

      -- Existential: each hop takes the strongest member, so the level rises,
      -- and it saturates.
      let ([_, eb, ec], enet) = chainL Existential PFew (DeMorganLik LHigh)
          es = solved enet
      assertEqual "existential, one hop"  LVeryHigh (unDeMorganLik (tTypical (es Map.! eb)))
      assertEqual "existential, two hops" LVeryHigh (unDeMorganLik (tTypical (es Map.! ec)))

      -- What it is departing from: Test.Infer.MultisetSpec's exact reading
      -- gives LHigh for both folds at any depth, because n members each
      -- definitely at LHigh stay there however often they are folded.  So the
      -- drift is the propagation, not the spread model's one-hop answer --
      -- which is exactly what an exact frame was needed to establish.
      assertBool "the two directions bracket the exact reading"
                 (unDeMorganLik (tTypical (us Map.! uc)) < LHigh
                    && LHigh < unDeMorganLik (tTypical (es Map.! ec))))
  ]
