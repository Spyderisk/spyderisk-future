{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | End to end: the composite solver, against the ground-network oracle.
--
-- This is where the architecture is answerable for a number rather than a law.
-- Four groups:
--
--   * __exactness__ — @Tab P@ against 'Test.Oracle', on every model;
--   * __approximation, measured__ — the narrower carriers against the same
--     oracle, with the discrepancy recorded as a value so that a change in it
--     is a test failure rather than a shrug;
--   * __semiring independence__ — the same model, the same code, under
--     @(+, ×)@ and @(∨, ∧)@;
--   * __cycles__ — the least-fixpoint semantics, by unrolling and by Kleene.
module Test.Infer.SolveSpec (tests) where

import Control.Exception (SomeException, evaluate, try)
import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map

import Math.Graph (emptyGraph)
import Test.Build (addNodes, edge)

import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API
import Spyderisk.Infer
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate (Combinator(..), mapGatePop, mkGate)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Spyderisk.Likelihood.Impl.Value.SemiBool (B)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Catalogue (facSolver)
import Test.Harness
import Test.Infer.Models
import Test.Oracle (exactMarginals)

-- | Solve with the exact carrier.
exact :: Prob -> Map.Map ClassId Double
exact = (resValues . runSolverOn (junctionTree @(Tab P)))

-- | Solve with a width-bounded carrier.
factored :: Prob -> Map.Map ClassId Double
factored = (resValues . runSolverOn (facSolver @P (Width 3)))

-- | The other architecture: whole-model least fixpoint, ordinal carrier only.
leastFix :: Network Olik Opop -> Result Olik
leastFix = runSolverOn (kleeneFlat @(Tab Poss) 100)

-- | Every class's answer, in node order, for comparison with the oracle.
inOrder :: Prob -> Map.Map ClassId Double -> [Double]
inOrder net m = [ m Map.! c | c <- allClasses net ]

-- | End to end: 'Spyderisk.Infer.junctionTree' against the ground
-- network of "Test.Oracle".
--
-- Checks: chain, collider, diamond and nested diamond are exact; a width-3
-- factored carrier is exact on the diamond and a width-1 one is not;
-- __semiring independence__ — the same model and the same algorithm over
-- Boolean and ordinal values; and that the least-fixpoint cycle semantics does
-- not bootstrap but does propagate a real cause.
tests :: [Test]
tests =
  [ ("solve/chain-is-exact", do
      let (_, g) = chain 0.3
      sequence_ [ assertApproxWith 1e-9 "chain" e a
                | (e, a) <- zip (exactMarginals (chainG 0.3))
                                (inOrder g (exact g)) ])

  , ("solve/collider-is-exact", do
      let (_, g) = collider 0.3 0.6
      sequence_ [ assertApproxWith 1e-9 "collider" e a
                | (e, a) <- zip (exactMarginals (colliderG 0.3 0.6))
                                (inOrder g (exact g)) ])

  , ("solve/diamond-is-exact", do
      -- THE test.  A carrier that assumes independence gives p^2 = 0.09 here;
      -- the exact one must give p = 0.3.
      let (ns, g) = diamond 0.3
          d       = last ns
      assertApproxWith 1e-9 "P(D)" 0.3 (exact g Map.! d)
      sequence_ [ assertApproxWith 1e-9 "diamond" e a
                | (e, a) <- zip (exactMarginals (diamondG 0.3))
                                (inOrder g (exact g)) ])

  , ("solve/nested-diamond-is-exact", do
      let (ns, g) = nestedDiamond 0.3
          d2      = last ns
      assertApproxWith 1e-9 "P(D2)" 0.3 (exact g Map.! d2)
      sequence_ [ assertApproxWith 1e-9 "nested" e a
                | (e, a) <- zip (exactMarginals (nestedDiamondG 0.3))
                                (inOrder g (exact g)) ])

  , ("solve/factored-width-3-is-exact-on-the-diamond", do
      -- The diamond's treewidth is 2, so a width-3 carrier loses nothing.
      -- This is the claim that width interpolates, made concrete.
      let (ns, g) = diamond 0.3
      assertApproxWith 1e-9 "P(D)" 0.3 (factored g Map.! last ns))

  , ("solve/factored-width-1-destroys-the-gate", do
      -- The measured consequence of a rank-one carrier, and it is worse than
      -- the p^2 one might expect.  A gate factor couples its parents to its
      -- child; retracting it to width 1 leaves three unrelated distributions,
      -- so D is disconnected from A entirely and reports 1/4 -- the AND
      -- indicator's own marginal -- for EVERY prior.  Not an inaccurate
      -- answer to the question, but an answer to a different question.
      --
      -- This is why Fac carries a width at all, and why the plan's
      -- "rank-one" carrier had to be generalised: rank-one is not a coarse
      -- approximation of the model, it is unrelated to it.
      let solveAt p = let (ns, g) = diamond p
                      in  (resValues . runSolverOn (facSolver @P (Width 1))) g Map.! last ns
      assertApproxWith 1e-9 "p = 0.3" 0.25 (solveAt 0.3)
      assertApproxWith 1e-9 "p = 0.9" 0.25 (solveAt 0.9)
      assertApproxWith 1e-9 "p = 0.0" 0.25 (solveAt 0.0))

  , ("solve/factored-width-2-is-still-not-enough-for-a-three-way-gate", do
      -- The AND gate's factor has domain {B, C, D}: width 3.  At width 2 it is
      -- still split, so the diamond is still not answered.  The width has to
      -- reach the largest family, which is max in-degree + 1.
      let (ns, g) = diamond 0.3
          got     = (resValues . runSolverOn (facSolver @P (Width 2))) g Map.! last ns
      assertBool "not yet exact" (abs (got - 0.3) > 1e-9))

  , ("solve/THE-WIDTH-IS-A-RUNTIME-ARGUMENT", do
      -- The width is a field of 'Fac', not a type parameter, so one program
      -- can sweep the knob, refine a region, or read a width from a
      -- configuration file.  Here the same model is asked at every width in a
      -- list.
      --
      -- What the sweep shows is where the width bites and where it stops
      -- mattering: the AND gate's family is {B, C, D}, so 1 and 2 both split
      -- it and give the indicator's own marginal, and every width from 3 up
      -- holds it whole and is exact.  A step at max in-degree + 1, not a
      -- gradient -- which is the honest shape of this knob and is not visible
      -- from any single width.
      let (ns, g) = diamond 0.3
          d       = last ns
          at w    = (resValues . runSolverOn (facSolver @P (Width w))) g Map.! d
          sweep   = map at [1 .. 5]
      sequence_ [ assertApproxWith 1e-9 ("width " ++ show w ++ " splits the gate")
                                   0.25 v
                | (w, v) <- zip [1 :: Int ..] (take 2 sweep) ]
      sequence_ [ assertApproxWith 1e-9 ("width " ++ show w ++ " is exact") 0.3 v
                | (w, v) <- zip [3 :: Int ..] (drop 2 sweep) ])

  , ("solve/semiring-independence-boolean", do
      -- The identical code, over ({0,1}, or, and): "can D fire at all?"
      let (ns, g) = diamond 1.0
          gb      = mkBool g
          ans     = (resValues . runSolverOn (junctionTree @(Tab B))) gb
      assertEqual "D is reachable" True (ans Map.! last ns))

  , ("solve/semiring-independence-boolean-blocked", do
      let (ns, g) = diamond 0.0
          gb      = mkBool g
          ans     = (resValues . runSolverOn (junctionTree @(Tab B))) gb
      assertEqual "D cannot fire" False (ans Map.! last ns))

  , ("solve/semiring-independence-ordinal", do
      -- And over (Olik, max, min).  Same model, same solver, different answer
      -- type -- which is the content of "the algorithm mentions no values".
      let (ns, g) = diamond 0.5
          gl      = mkOrdinal LHigh g
          ans     = (resValues . runSolverOn (junctionTree @(Tab Poss))) gl
      assertEqual "D inherits the prior" LHigh (ans Map.! last ns))

  , ("solve/cycle-least-fixpoint-does-not-bootstrap", do
      -- B = A or C, C = B, over the ordinal carrier.  With A negligible the
      -- least fixpoint is negligible: the loop does not support itself.
      let ([a, b, c], g) = cyclic 0.5
      let bs = mustConverge (leastFix (mkOrdinal LNegligible g))
      assertEqual "A" LNegligible (bs Map.! a)
      assertEqual "B" LNegligible (bs Map.! b)
      assertEqual "C" LNegligible (bs Map.! c))

  , ("solve/cycle-least-fixpoint-propagates-a-real-cause", do
      let ([_, b, c], g) = cyclic 0.5
      let bs = mustConverge (leastFix (mkOrdinal LHigh g))
      assertEqual "B rises to A" LHigh (bs Map.! b)
      assertEqual "C rises to B" LHigh (bs Map.! c))

  , ("solve/kleene-and-the-dag-solver-agree-on-an-acyclic-model", do
      -- Where both apply they must give the same answer; the architectures
      -- differ in cost, not in what they compute.
      let (_, g)  = nestedDiamond 0.5
          gl      = mkOrdinal LMedium g
          byTree  = (resValues . runSolverOn (junctionTree @(Tab Poss))) gl
      assertEqual "same answers" byTree (mustConverge (leastFix gl)))

  , ("solve/cycle-propagates-when-the-cause-fires", do
      let ([_, b, _], g) = cyclic 1.0
      assertApproxWith 1e-9 "certain" 1.0 (exact g Map.! b))

  , ("solve/the-arity-bridge-rejects-a-mismatched-gate", do
      -- 'mkNetwork' checks every gate's arity against its node's in-degree
      -- once, when the network is assembled, so nothing downstream has to.
      let ([a, b], t0) = addNodes 2 emptyGraph
          t            = edge a b t0
          g = mkNetwork t
                [ (a, Input 1 0.5)
                  -- one incoming edge, but a gate declaring two
                , (b, Gated (mkGate 1 Conjunctive [posE, posE])) ]
      r <- try (evaluate (exact g))
      case r :: Either SomeException (Map.Map ClassId Double) of
        Left e  -> assertBool "names the node and both counts"
                              ("1 parent" `isInfixOf` show e)
        Right _ -> assertBool "should have rejected the model" False)

  , ("solve/kleene-reports-a-budget-it-cannot-meet", do
      -- A truncated run must not be mistaken for a converged one.  One
      -- iteration is not enough to push a value along a two-edge chain.
      let (_, g) = chain 0.5
          gl     = mkOrdinal LHigh g
      assertEqual "one sweep should not have converged"
                  (BudgetExhausted 1)
                  (resStatus (runSolverOn (kleeneFlat @(Tab Poss) 1) gl)))
  ]

-- ---------------------------------------------------------------------------
-- Re-typing a model for another semiring.
--
-- Only the priors and the population scalars change; the graph and the
-- gates' shape are untouched, which is the point being demonstrated.

mkBool :: Prob -> Network Bool Double
mkBool net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input n p -> Input (fromIntegral n) (p > 0.5)
          Gated g   -> Gated (mapGatePop fromIntegral g))
  | c <- allClasses net ]

mkOrdinal :: Olik -> Prob -> Network Olik Opop
mkOrdinal prior net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input _ _ -> Input PSingleton prior
          Gated g   -> Gated (reScale g))
  | c <- allClasses net ]
  where
    reScale = mapGatePop (const PSingleton)
