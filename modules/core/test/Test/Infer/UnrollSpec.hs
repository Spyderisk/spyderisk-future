{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | Cycles under the __least-fixpoint__ semantics: an edge is a /possible/
-- cause, and no real causal chain uses the same event twice.
--
-- The tests are built around one question: does the unrolled solver agree with
-- a ground network in which every node is a deterministic function of its
-- parents and the value of a cycle is its least fixpoint?  'Test.Oracle' now
-- computes exactly that — by iterating from all-false rather than by a
-- topological recursion — so a cyclic model has a ground truth to be measured
-- against.
--
-- A second, independent route is asserted to agree rather than described:
-- against 'Spyderisk.Infer.kleeneFlat', which reaches the same
-- least fixpoint by iteration rather than unrolling, and needs an idempotent
-- semiring to do it where the unrolled route does not.
module Test.Infer.UnrollSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId, emptyGraph)
import Math.LocalComputation.Algorithm.Condense
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer
import Spyderisk.Infer.Solver.Unroll
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Test.Build (addNodes, edge)
import Test.Harness
import Test.Infer.Models
import Test.Oracle

least :: Prob -> Map.Map ClassId Double
least = (resValues . runSolverOn (junctionTree @(Tab P)))

-- | @E → A@, @A ⇄ B@, @A → C@, @C → B@ — the graph from the design
-- discussion.  @A → C → B@ is a legitimate chain; @A → B → A@ is not.
theExample :: Double -> ([NodeId], Prob)
theExample p = (ns, mkNetwork t
  [ (e, Input 1 p)
  , (a, Gated (mkGate 1 Disjunctive [posE, posE]))   -- E, B
  , (b, Gated (mkGate 1 Disjunctive [posE, posE]))   -- A, C
  , (c, Gated (mkGate 1 Disjunctive [posE])) ])      -- A
  where
    (ns@[e, a, b, c], t0) = addNodes 4 emptyGraph
    t = edge a c (edge c b (edge a b (edge b a (edge e a t0))))

theExampleG :: Double -> [GNode]
theExampleG p =
  [ GExo p
  , GGate GOr [(0, True), (2, True)]   -- A = E or B
  , GGate GOr [(1, True), (3, True)]   -- B = A or C
  , GGate GOr [(1, True)]              -- C = A
  ]

-- | @E₁ → A@, @E₂ → B@, @A ⇄ B@ but through __conjunctions__: neither can
-- fire, because each needs the other and no chain avoids repetition.
conjCycle :: ([NodeId], Prob)
conjCycle = (ns, mkNetwork t
  [ (e1, Input 1 0.9), (e2, Input 1 0.9)
  , (a, Gated (mkGate 1 Conjunctive [posE, posE]))   -- E1, B
  , (b, Gated (mkGate 1 Conjunctive [posE, posE])) ]) -- E2, A
  where
    (ns@[e1, e2, a, b], t0) = addNodes 4 emptyGraph
    t = edge a b (edge e2 b (edge b a (edge e1 a t0)))

conjCycleG :: [GNode]
conjCycleG =
  [ GExo 0.9, GExo 0.9
  , GGate GAnd [(0, True), (3, True)]
  , GGate GAnd [(1, True), (2, True)]
  ]

-- | The ordinal version of a model, for comparing against Kleene.
asOrdinal :: Olik -> Prob -> Network Olik Opop
asOrdinal prior net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input _ _ -> Input PSingleton prior
          Gated g   -> Gated (mapGatePop (const PSingleton) g))
  | c <- allClasses net ]

-- | Cycles under the __least-fixpoint__ semantics of
-- "Spyderisk.Infer.Solver.Unroll": an edge is a /possible/ cause, and no real
-- causal chain uses the same event twice.
--
-- Checks: the design example against its ground network; a conjunctive cycle
-- never fires; agreement with "Math.LocalComputation.Algorithm.Kleene" where
-- Kleene applies; that an acyclic model is left alone; that the result is a
-- DAG; that depth is one plus the feedback set; and that a negated cycle is
-- refused by name rather than approximated.
tests :: [Test]
tests =
  [ ("unroll/the-design-example-matches-its-ground-network", do
      -- A -> C -> B is a chain; A -> B -> A is not.  Everything downstream of
      -- E therefore fires exactly when E does.
      sequence_
        [ assertApproxWith 1e-9 ("p=" ++ show p ++ " node " ++ show i) want got
        | p <- [0.0, 0.3, 0.7, 1.0]
        , let (ns, g) = theExample p
        , (i, want, got) <- zip3 [0 :: Int ..] (exactMarginals (theExampleG p))
                                 [ least g Map.! c | c <- ns ] ])

  , ("unroll/and-the-answer-is-just-the-exogenous-prior", do
      -- Stated separately because it is the whole intuition: a disjunctive
      -- cycle propagates fully, so A, B and C all end up at P(E).
      let (ns, g) = theExample 0.3
      sequence_ [ assertApproxWith 1e-9 (show c) 0.3 (least g Map.! c) | c <- ns ])

  , ("unroll/a-conjunctive-cycle-never-fires", do
      -- The other half of the rule: A needs B, B needs A, and no chain avoids
      -- repeating one of them.  Both are dead however likely their other
      -- causes are.
      let (ns@[_, _, a, b], g) = conjCycle
      sequence_
        [ assertApproxWith 1e-9 ("node " ++ show i) want got
        | (i, want, got) <- zip3 [0 :: Int ..] (exactMarginals conjCycleG)
                                 [ least g Map.! x | x <- ns ] ]
      assertApproxWith 1e-9 "A" 0 (least g Map.! a)
      assertApproxWith 1e-9 "B" 0 (least g Map.! b))

  , ("unroll/matches-the-ground-network-on-the-two-node-cycle", do
      -- The model the rest of the suite already uses: B = A or C, C = B.
      sequence_
        [ assertApproxWith 1e-9 ("p=" ++ show p) p (least g Map.! b)
        | p <- [0.0, 0.25, 0.5, 1.0], let ([_, b, _], g) = cyclic p ])

  , ("unroll/agrees-with-kleene-where-kleene-applies", do
      -- Both compute the least fixpoint; only one of them needs an idempotent
      -- semiring.  On the ordinal carrier they must give the same answer, and
      -- the unrolled route gets there without a Lattice.
      sequence_
        [ do let gl = asOrdinal prior g
             let bs = mustConverge (runSolverOn (kleeneFlat @(Tab Poss) 100) gl)
                 byTree = resValues (runSolverOn (junctionTree @(Tab Poss)) gl)
             sequence_ [ assertEqual (show prior ++ " at " ++ show c)
                                     (bs Map.! c) (byTree Map.! c)
                       | c <- allClasses gl ]
        | prior <- [LNegligible, LMedium, LVeryHigh]
        , let (_, g) = theExample 0.5 ])

  , ("unroll/leaves-an-acyclic-model-alone", do
      -- The transformation must be the identity where there is nothing to do,
      -- or every acyclic answer in the suite would be at risk: no new
      -- classes, and every class maps to itself rather than to a fresh copy.
      sequence_
        [ do let (net', tops) = unroll (0 :: Double) g
             assertEqual (nm ++ ": no new classes")
                         (length (allClasses g)) (length (allClasses net'))
             assertEqual (nm ++ ": every class maps to itself")
                         [ (c, c) | c <- allClasses g ] (Map.toList tops)
        | (nm, g) <- [ ("chain",   snd (chain 0.3))
                     , ("diamond", snd (diamond 0.3))
                     , ("nested",  snd (nestedDiamond 0.3))
                     , ("collider", snd (collider 0.3 0.6)) ] ])

  , ("unroll/produces-a-dag", do
      sequence_
        [ assertBool (nm ++ " is still cyclic after unrolling")
                     (not (any isCyclic (condense (allClasses net') (parentsOf net'))))
        | (nm, g) <- [ ("two-cycle", snd (cyclic 0.5))
                     , ("example",   snd (theExample 0.5))
                     , ("conjunctive", snd conjCycle) ]
        , let (net', _) = unroll (0 :: Double) g ])

  , ("unroll/depth-is-one-plus-the-feedback-set", do
      -- The bound that makes this affordable: with the feedback set clamped
      -- the rest of a component settles in one sweep, so a monotone system
      -- needs at most |fvs| + 1 of them.
      let (_, g) = theExample 0.5
          ds     = unrollDepths g
      assertEqual "acyclic classes get one level"
                  1 (minimum (Map.elems ds))
      assertEqual "the cycle's members get two"
                  2 (maximum (Map.elems ds)))

  , ("unroll/refuses-a-negated-cycle", do
      -- The precondition, enforced.  With a negative edge inside the cycle
      -- there is no least fixpoint to unroll to, and the answer must be a
      -- refusal rather than a number.
      let ([e, a, b], t0) = addNodes 3 emptyGraph
          t = edge b a (edge a b (edge e a t0))
          neg = EdgeSpec OneToOne (1 :: Int) Existential Negative
          g = mkNetwork t
                [ (e, Input 1 (0.5 :: Double))
                , (a, Gated (mkGate 1 Disjunctive [posE, neg]))
                , (b, Gated (mkGate 1 Disjunctive [posE])) ]
      assertEqual "the offending class is reported" [a] (unrollable g))

  , ("unroll/an-acyclic-model-is-unrollable-vacuously", do
      sequence_
        [ assertEqual nm [] (unrollable g)
        | (nm, g) <- [ ("diamond", snd (diamond 0.3))
                     , ("two-cycle", snd (cyclic 0.5)) ] ])
  ]
