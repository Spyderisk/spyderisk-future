{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __Negation: the guard, and the transformation.__  P3, and the two model
-- guards.
--
-- Three claims, and the third is the reason to have the other two:
--
--   1. 'nonMonotone' finds every negative edge, so the precondition
--      "Spyderisk.Infer.Solver.Unroll", 'Spyderisk.Infer.kleeneWithDecomp' and
--      "Test.Oracle" all /state/ is now one a caller can /ask/ — and the first
--      thing asking it produced was that all three said /six/ where the model
--      has __eleven__;
--   2. 'eliminateNegation' removes the ones it can and reports the ones it
--      cannot, exactly — every other class's answer is unchanged to the last
--      bit, and a flipped class's is the involution of what it was;
--   3. __and that is what the fixpoint route was missing.__  On a model with
--      one negative edge the least-fixpoint solver disagrees with the exact
--      one; on the same model after P3 the two agree.  The transformation is
--      not tidying — it is what makes the cheap architecture applicable.
module Test.Infer.PolaritySpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId, emptyGraph)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer.Solver.Polarity
import Spyderisk.Infer
import Spyderisk.Infer.Solver.Unroll (unrollable)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..), invert)
import Test.Build (addNodes, edge)
import Test.Harness
import Test.Infer.Models (Prob, posE)
import Test.Infer.TranslateSpec (netOf)
import Test.Spyderisk.CaseStudy (smallCase)

-- | A negative existential edge at population 1.
negE :: EdgeSpec Int
negE = EdgeSpec OneToOne 1 Existential Negative

-- | @C = ¬A ∧ B@, with @A@ and @B@ exogenous.  The case P3 is exactly right
-- for: the negated parent is a prior, and nothing else reads it.
guarded :: Double -> Double -> ([NodeId], Prob)
guarded p q = (ns, mkNetwork t
  [ (a, Input 1 p), (b, Input 1 q)
  , (c, Gated (mkGate 1 Conjunctive [negE, posE])) ])
  where
    (ns@[a, b, c], t0) = addNodes 3 emptyGraph
    t = edge b c (edge a c t0)

-- | The same, but @A@ is also read positively by a second child.  P3 must
-- decline: replacing @A@ by its complement would break @D@.
mixed :: Double -> ([NodeId], Prob)
mixed p = (ns, mkNetwork t
  [ (a, Input 1 p), (b, Input 1 0.6)
  , (c, Gated (mkGate 1 Conjunctive [negE, posE]))
  , (d, Gated (mkGate 1 Disjunctive [posE])) ])
  where
    (ns@[a, b, c, d], t0) = addNodes 4 emptyGraph
    t = edge a d (edge b c (edge a c t0))

-- | @A → B@, and @C = ¬B@.  The negated parent is /gated/, so its complement
-- is a dual model rather than a prior to invert, and P3 declines.
gatedParent :: Double -> ([NodeId], Prob)
gatedParent p = (ns, mkNetwork t
  [ (a, Input 1 p)
  , (b, Gated (mkGate 1 Disjunctive [posE]))
  , (c, Gated (mkGate 1 Conjunctive [negE])) ])
  where
    (ns@[a, b, c], t0) = addNodes 3 emptyGraph
    t = edge b c (edge a b t0)

-- | @C = ¬A ∨ B@ on the ordinal scale, where a 'Math.Lattice.Lattice' — and so
-- the fixpoint route — is available.
--
-- __Disjunctive, and that is the whole of the fixture's design.__  An ascent
-- starts every class at "does not fire", where a negated parent reads as
-- /fully true/; under a disjunction that fires the child on the first sweep,
-- and a join-ascent never takes it back.  Under a conjunction the other
-- operand is still at the floor and the spurious value is swallowed — which is
-- why the negation has to meet a @max@ before it does any damage.
guardedL :: Network Olik Opop
guardedL = mkNetwork t
  [ (a, Input PSingleton LHigh), (b, Input PSingleton LLow)
  , (c, Gated (mkGate PSingleton Disjunctive [negL, posL])) ]
  where
    ([a, b, c], t0) = addNodes 3 emptyGraph
    t     = edge b c (edge a c t0)
    posL  = EdgeSpec OneToOne PSingleton Existential Positive
    negL  = EdgeSpec OneToOne PSingleton Existential Negative

answers :: Prob -> Map.Map ClassId Double
answers = (resValues . runSolverOn (junctionTree @(Tab P)))

-- | The negation guard and the negation transformation.
--
-- Checks: that 'negativeEdges' and 'nonMonotone' find the reference model's
-- six; that "Spyderisk.Infer.Solver.Unroll" 's precondition is this one restricted to
-- cycles; that 'eliminateNegation' preserves every answer but a flipped
-- class's, which it inverts; that it declines a gated parent and a
-- mixed-polarity one, and says so; and that after it the least-fixpoint solver
-- agrees with the exact one where before it did not.
tests :: [Test]
tests =
  [ ("polarity/THE-REFERENCE-MODEL-HAS-FIVE-NEGATIVE-EDGES-ONE-PER-ENTRANCE", do
      -- The precondition three modules state, measured on the model they are
      -- run against.  It has been re-counted twice, and the count is a
      -- diagnostic of the model rather than a constant:
      --
      --   6   asserted at 156 classes, never re-counted
      --   11  measured at 228 classes
      --   5   measured at 214 classes, and this one is DERIVED
      --
      -- Every negative edge here is E.D.SPES.6's @triggeredBy@ onto its
      -- LockedDoor control strategy, and that threat has one
      -- instance per (Outside, Door, Inside) combination.  Under the oriented
      -- from/to pattern each of the model's FIVE Entrances yields exactly one,
      -- so five is not a measurement that could drift --- it is the number of
      -- Entrances.  The 11 was the symmetric pattern double-counting the two
      -- private-private doors and then multiplying by their duplicated
      -- LockedDoor strategies.
      --
      -- None is inside a cycle, which is why unrolling has always worked; and
      -- every class read negatively is ALSO read positively, which is why P3
      -- can remove none of them.  That is a fact about @triggeredBy@ -- a
      -- control strategy both triggers one threat and blocks another -- rather
      -- than a limitation of the transformation, and it survived the recount.
      let net = netOf smallCase
          out = eliminateNegation (1 -) net
      assertEqual "five negative edges" 5 (length (negativeEdges net))
      assertEqual "one per Entrance" 5 (length (nonMonotone net))
      assertEqual "from five distinct parents" 5
                  (length (negResidue out) + length (negFlipped out))
      assertEqual "every one of them read both ways" 5 (length (mixedPolarity net))
      assertEqual "so P3 removes none of them" [] (negFlipped out)
      assertEqual "none of them inside a cycle" [] (unrollable net))

  , ("polarity/THE-CYCLE-PRECONDITION-IS-THIS-ONE-RESTRICTED-TO-CYCLES", do
      -- 'unrollable' asks for no negative edge INSIDE a component; 'nonMonotone'
      -- asks for none at all.  So one is the other restricted, and a model
      -- that fails the weaker one fails the stronger.  Stated on a cycle built
      -- to fail it, since the reference model does not.
      let ([a, b, c], t0) = addNodes 3 emptyGraph
          t   = edge c b (edge b c (edge a b t0))
          net = mkNetwork t [ (a, Input 1 (0.3 :: Double))
                            , (b, Gated (mkGate 1 Disjunctive [posE, negE]))
                            , (c, Gated (mkGate (1 :: Int) Disjunctive [posE])) ]
      assertEqual "the negative edge is inside the cycle" [b] (unrollable net)
      assertBool "and it is one of the non-monotone classes"
                 (all (`elem` nonMonotone net) (unrollable net)))

  , ("polarity/ELIMINATION-PRESERVES-EVERY-OTHER-ANSWER", do
      -- The transformation, and the theorem behind it: a class of population N
      -- at rate p holds k ~ Binomial(N, p), the edge reads N - k, and that is
      -- the count of a class at rate 1 - p.  So this is a change of variable
      -- and not an approximation, and the arithmetic has to come out to the
      -- last bit.
      let (ns@[a, _, _], g) = guarded 0.3 0.6
          out = eliminateNegation (1 -) g
          g'  = negNetwork out
      assertEqual "one class flipped" [a] (negFlipped out)
      assertEqual "and nothing is left over" [] (negResidue out)
      assertEqual "so the result is monotone" [] (nonMonotone g')
      -- C is 0.42 either way: (1 - 0.3) * 0.6
      sequence_
        [ assertApproxWith 1e-12 ("class " ++ show i) (answers g Map.! i)
                                                      (answers g' Map.! i)
        | i <- ns, i /= a ]
      assertApproxWith 1e-12 "and the answer is the model's own" 0.42
                       (answers g Map.! last ns)
      -- the flipped class reports its complement, which is the one thing a
      -- caller has to know
      assertApproxWith 1e-12 "the flipped class is inverted"
                       (1 - answers g Map.! a) (answers g' Map.! a))

  , ("polarity/IT-DECLINES-WHAT-IT-CANNOT-DO-AND-SAYS-SO", do
      -- Two blocks, both reported rather than worked around.
      --
      -- A gated parent: the complement of a gate is a dual model, not a prior
      -- to invert.  A parent read both ways: replacing it by its complement
      -- would break the other child, and adding a separate complement class
      -- would treat two deterministically opposite classes as independent --
      -- the very correlation a summary carrier already loses.
      let ([_, b, _], gp) = gatedParent 0.3
          outG = eliminateNegation (1 -) gp
      assertEqual "the gated parent is residue" [b] (negResidue outG)
      assertEqual "and nothing was flipped" [] (negFlipped outG)

      let ([a, _, _, _], mx) = mixed 0.3
          outM = eliminateNegation (1 -) mx
      assertEqual "the mixed-polarity class is found" [a] (mixedPolarity mx)
      assertEqual "so it is residue too" [a] (negResidue outM)
      assertEqual "and nothing was flipped" [] (negFlipped outM)
      -- and declining is not silently answering something else: the model it
      -- returns gives the model's own answers
      sequence_
        [ assertApproxWith 1e-12 ("class " ++ show i)
                           (answers mx Map.! i) (answers (negNetwork outM) Map.! i)
        | i <- allClasses mx ])

  , ("polarity/AND-IT-IS-WHAT-THE-FIXPOINT-ROUTE-WAS-MISSING", do
      -- The payoff, and the reason P3 is worth having rather than merely
      -- reporting.  the fixpoint route needs a monotone model: its ascent starts at
      -- "does not fire", where a negated parent reads as fully true, so a
      -- negative edge fires the child at the floor and the iteration is not
      -- climbing towards the answer.
      --
      -- Before P3 the least-fixpoint solver disagrees with the exact one.
      -- After it, on the same model, they agree -- and the exact answer never
      -- moved, which is what makes this a licence rather than a repair.
      let before = guardedL
          out    = eliminateNegation invert before
          after  = negNetwork out
          exact  = (resValues . runSolverOn (junctionTree @(Tab Poss)))
          fix n  = mustConverge ((runSolverOn (kleeneFlat @(Tab Poss) 100)) n)
          cls    = last (allClasses before)
      assertEqual "the model starts non-monotone" 1 (length (nonMonotone before))
      assertEqual "and P3 makes it monotone" [] (nonMonotone after)
      assertEqual "the exact answer is the same model's either way"
                  (exact before Map.! cls) (exact after Map.! cls)
      assertBool "before: the fixpoint route disagrees with it"
                 (fix before Map.! cls /= exact before Map.! cls)
      assertEqual "after: it agrees"
                  (exact after Map.! cls) (fix after Map.! cls))
  ]
