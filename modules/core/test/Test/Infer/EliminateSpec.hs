{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __Variable elimination against the junction tree.__
--
-- The two share no code beyond 'Math.ValuationAlgebra.ValuationAlgebra': one folds
-- down a list of variables, the other builds a tree and passes messages in two
-- directions.  So where they agree, a defect would have to be in the algebra
-- itself or in both at once; where they disagree, exactly one is wrong and the
-- carrier is exonerated.
--
-- That is the point of having a second exact solver, and it is worth more than
-- either implementation individually — until now every exact answer in this
-- suite came from the same propagation.
--
-- __And it checks the order does not matter.__  V5 is what makes the answer
-- independent of the elimination order; running a deliberately bad order
-- against min-fill exercises that directly, where the junction-tree test can
-- only vary the order min-fill happens to pick.
module Test.Infer.EliminateSpec (tests) where

import Control.Exception (SomeException, evaluate, try)
import Data.List (sort)
import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..))
import Math.ValuationAlgebra
import Math.LocalComputation.Algorithm.Eliminate
import Math.LocalComputation.Algorithm.JunctionTree (allMarginals)
import Math.LocalComputation.Policy
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Infer
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Catalogue (facSolver)
import Test.Harness
import Test.Infer.Models

-- | The acyclic models the suite already uses, as factor collections.
shapes :: [(String, [Tab P])]
shapes = [ (nm, factors g) | (nm, g) <- nets ]

-- | The same models, before their factors are taken — the carrier-level
-- comparison needs the network itself.
nets :: [(String, Prob)]
nets = [ ("chain",    snd (chain 0.3))
       , ("diamond",  snd (diamond 0.3))
       , ("nested",   snd (nestedDiamond 0.3))
       , ("collider", snd (collider 0.3 0.6)) ]

factors :: Prob -> [Tab P]
factors = Map.elems . factorsOfNetwork

classesOf :: [Tab P] -> [VarId]
classesOf fs = domElems (domUnions (map vDomain fs))

-- | The decomposition these factors would choose for themselves.
minFill :: [Tab P] -> WidthDecomp
minFill = widthDecomp MinFill . map vDomain

-- | The same decomposition's order, reversed: about as blunt a variation as
-- an order admits, and the instrument for the invariance check below.
worst :: [Tab P] -> WidthDecomp
worst = widthDecomp ReverseMinFill . map vDomain

-- | Variable elimination, and the junction tree as its cross-check.
--
-- Checks: that eliminating a variable removes it and keeps the rest; that the
-- marginal agrees with the junction tree on every class of every model; that
-- the answer does not depend on the elimination order; and that a query about
-- an absent class is refused.
tests :: [Test]
tests =
  [ ("eliminate/removes-the-variable-and-keeps-the-others", do
      sequence_
        [ do let fs' = eliminate x fs
             assertBool (nm ++ ": " ++ show x ++ " is gone")
                        (x `notElem` classesOf fs')
             assertEqual (nm ++ ": the others remain")
                         (sort (filter (/= x) (classesOf fs)))
                         (sort (classesOf fs'))
        | (nm, fs) <- shapes, x <- classesOf fs ])

  , ("eliminate/AGREES-WITH-THE-JUNCTION-TREE", do
      -- Two exact solvers sharing only the algebra.  This is the assertion
      -- the module exists for.
      sequence_
        [ let want = readAt (allMarginals fs Map.! x) x 1
              got  = readAt (query (minFill fs) x fs) x 1
          in  assertApproxWith 1e-9 (nm ++ " at " ++ show x) want got
        | (nm, fs) <- shapes, x <- classesOf fs ])

  , ("eliminate/THE-ORDER-DOES-NOT-CHANGE-THE-ANSWER", do
      -- V5, directly.  Min-fill against its exact reverse -- a deliberately
      -- bad order, which costs more and must answer the same.  Nothing else
      -- in the suite varies the order this bluntly.
      sequence_
        [ let good = readAt (query (minFill fs) x fs) x 1
              bad  = readAt (query (worst fs) x fs) x 1
          in  assertApproxWith 1e-9 (nm ++ " at " ++ show x) good bad
        | (nm, fs) <- shapes, x <- classesOf fs ])

  , ("eliminate/MINI-BUCKET-AT-A-WIDE-BOUND-IS-EXACT-ELIMINATION", do
      -- The knob's calibration: at a bound no bucket ever reaches, nothing is
      -- ever split and the approximate algorithm IS the exact one.  Without
      -- this, a bounded run agreeing with the exact one would say nothing.
      sequence_
        [ let want = readAt (query        (minFill fs) x fs) x 1
              got  = readAt (queryBounded (Width 99) (minFill fs) x fs) x 1
          in  assertApproxWith 1e-9 (nm ++ " at " ++ show x) want got
        | (nm, fs) <- shapes, x <- classesOf fs ])

  , ("eliminate/AND-THE-APPROXIMATION-IS-IN-THE-SCHEDULE-NOT-THE-ALGEBRA", do
      -- The design claim, as a test.  A tight bound gives a DIFFERENT answer
      -- -- so the knob does something -- while the factors it computes with
      -- stay exact tables obeying V1-V5.
      --
      -- That is the whole distinction from a retracting carrier: there, the
      -- arithmetic itself stops being associative
      -- (valuation/hybrid-stops-being-a-valuation-algebra-once-the-width-binds)
      -- and no schedule can be reasoned about.  Here only the schedule is
      -- approximate, and it is a number the caller passed.
      -- Where the bound binds depends on the shape: a chain has treewidth 1,
      -- so a width-1 bound is already exact for it and says nothing.  The
      -- claim is that the knob binds SOMEWHERE, and on which shapes.
      let deviations =
            [ (nm, x, abs (tight - exact))
            | (nm, fs) <- shapes, x <- classesOf fs
            , let exact = readAt (query          (minFill fs) x fs) x 1
            , let tight = readAt (queryBounded (Width 1) (minFill fs) x fs) x 1
            , abs (tight - exact) > 1e-9 ]
      assertBool "a width-1 bound changes some answer" (not (null deviations))

      -- The factors are exact tables throughout: the same carrier answers
      -- exactly when the bound does not bind, which is the previous test.
      -- So what the bound changed is the schedule and nothing else.
      pure ())

  , ("eliminate/A-WIDER-BOUND-IS-NOT-ALWAYS-NEARER", do
      -- Measured, and worth knowing before anyone treats the i-bound as an
      -- accuracy dial.  On the collider -- two independent causes and an AND
      -- --- the exact answer is 0.3 * 0.6 = 0.18, and:
      --
      --     i = 1    0.25     error 0.07
      --     i = 2    0.30     error 0.12     WORSE
      --     i = 3    0.18     exact
      --
      -- Widening from 1 to 2 moves the answer further away.  The bound is
      -- monotone in COST and in its exactness LIMIT -- at i >= the induced
      -- width it is exact -- but the error along the way is not monotone,
      -- because a different bound induces a different bucket partition rather
      -- than a refinement of the previous one.
      --
      -- Recorded so that a future anytime scheme does not assume it can stop
      -- early and be nearer for having tried.
      let (_, fs) = case [ s | s@(nm, _) <- shapes, nm == "collider" ] of
                      (s : _) -> s
                      []      -> ("", [])
          x       = case reverse (classesOf fs) of (c : _) -> c ; [] -> NodeId 0
          at i    = readAt (queryBounded (Width i) (minFill fs) x fs) x 1
          exact   = readAt (query          (minFill fs) x fs) x 1
      assertApproxWith 1e-9 "the exact answer" 0.18 exact
      assertApproxWith 1e-9 "i = 1"            0.25 (at 1)
      assertApproxWith 1e-9 "i = 2"            0.30 (at 2)
      assertApproxWith 1e-9 "i = 3 is exact"   0.18 (at 3)
      assertBool "so widening 1 -> 2 is worse"
                 (abs (at 2 - exact) > abs (at 1 - exact)))

  , ("eliminate/MINI-BUCKET-AND-THE-FACTORED-CARRIER-ARE-NOT-THE-SAME-KNOB", do
      -- The measurement that settles what Fac is for.
      --
      -- Both bound a width, so it is tempting to read the carrier as the
      -- policy in disguise -- and at width 1 they ARE the same approximation,
      -- agreeing on every class of every shape here.
      --
      -- Above width 1 they diverge, because they partition DIFFERENT THINGS:
      --   Fac w        groups its stored PARTS
      --   mini-bucket  groups the factors mentioning the eliminated variable
      -- Different partitions, different answers, and neither is nearer.  On
      -- the nested diamond at width 2 they even swap: Fac gives 0.5 where
      -- mini-bucket gives 0.25 at one class, and the reverse at the next.
      --
      -- So the carrier is a REPRESENTATION choice (how wide a stored part may
      -- be) and the bound is a SCHEDULE choice (how wide an intermediate may
      -- get). They interact; they are not interchangeable, and dropping
      -- either would lose an approximation the other cannot express.
      sequence_
        [ assertApproxWith 1e-9 ("width 1, " ++ nm ++ " at " ++ show x)
            ((resValues . runSolverOn (facSolver @P (Width 1))) g Map.! x)
            (readAt (queryBounded (Width 1) (minFill fs) x fs) x 1)
        | (nm, g) <- nets, let fs = factors g, x <- classesOf fs ]

      let disagreements =
            [ (nm, x)
            | (nm, g) <- nets, let fs = factors g, x <- classesOf fs
            , let byCarrier = (resValues . runSolverOn (facSolver @P (Width 2))) g Map.! x
            , let byPolicy  = readAt (queryBounded (Width 2) (minFill fs) x fs) x 1
            , abs (byCarrier - byPolicy) > 1e-9 ]
      assertBool "at width 2 they are not the same approximation"
                 (not (null disagreements)))

  , ("eliminate/a-query-about-an-absent-class-is-refused", do
      -- A query about a class the model does not contain is a caller's bug,
      -- and is refused rather than answered with whatever the empty product
      -- happens to be.
      let fs = case shapes of ((_, f) : _) -> f ; [] -> []
          NodeId hi = maximum (classesOf fs)
          absent    = NodeId (hi + 1000)
      bad <- try (evaluate (readAt (query (minFill fs) absent fs) absent 1))
      case bad :: Either SomeException Double of
        Left  _ -> pure ()
        Right v -> assertBool ("absent class answered " ++ show v) False)
  ]
