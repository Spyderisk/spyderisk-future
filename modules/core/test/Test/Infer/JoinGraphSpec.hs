{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | Iterative join-graph propagation: the interpolation it claims, and the
-- choice it refuses to make silently.
--
-- IJGP bounds the /clusters/ where the junction tree bounds nothing and pays
-- the model's treewidth.  What has to be established about it is not that it
-- is accurate — it is approximate on purpose — but that it is a genuine
-- interpolation with the exact algorithm at one end:
--
-- @
--   claim                                      status      where
--   i-bound >= treewidth IS the junction tree  theorem     exact to 1e-9
--   the clusters really are bounded            theorem     structural
--   too few rounds visibly differ              measurement
--   the reconnection changes the answer        MEASUREMENT and a warning
--   it runs where the junction tree cannot     the reason it exists
-- @
--
-- __The fourth row is why 'ConnectPolicy' is data.__  Splitting a bucket is
-- forced by the i-bound; rejoining the pieces is not, and the two rules here
-- give different numbers on the same model at the same width.  That is a
-- modelling decision, and burying it in the construction would be the mistake
-- the whole policy split exists to avoid.
module Test.Infer.JoinGraphSpec (tests) where

import Data.List (nub)
import qualified Data.Map.Strict as Map

import Math.LocalComputation.Policy
import Math.ValuationAlgebra
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork, solveWidth)
import Test.Harness
import Test.Infer.Models

factorsOf :: Prob -> [Tab P]
factorsOf = Map.elems . factorsOfNetwork

domainsOf :: Prob -> [Domain]
domainsOf = map vDomain . factorsOf

-- | The exact answer, for comparison.
exact :: Prob -> Map.Map ClassId Double
exact = resValues . runSolverOn (junctionTree @(Tab P))

-- | IJGP at an explicit order, reconnection, width and round count.
ijgpAt :: OrderPolicy -> ConnectPolicy -> Int -> Int
       -> Prob -> Map.Map ClassId Double
ijgpAt op cp w r =
  resValues . runSolverOn (ijgpWith @(Tab P) (Fixed op) cp (Width w) r)

-- | The largest disagreement between two answers, over the classes both give.
gap :: Map.Map ClassId Double -> Map.Map ClassId Double -> Double
gap x y = maximum (0 : Map.elems (Map.intersectionWith (\a b -> abs (a - b)) x y))

-- | The bounded join graph, and propagation over it.
--
-- Checks: that an i-bound at or above the model's treewidth reproduces the
-- junction tree exactly; that the clusters are bounded, and that a single
-- factor is never split; that the round count is a live dial; that the
-- reconnection and the order both change the answer, which is why each is
-- data; that the default solver reports 'WidthExceeded' exactly when it
-- approximates; __that the probability route underflows past a round count__;
-- and that the construction covers every variable and builds no self-loop.
tests :: [Test]
tests =
  [ ("joingraph/AN-I-BOUND-AT-THE-TREEWIDTH-IS-THE-JUNCTION-TREE", do
      -- THE PROPERTY THAT MAKES IT AN INTERPOLATION RATHER THAN A DIFFERENT
      -- ALGORITHM.  At or above the model's own width no bucket is ever split,
      -- so the graph has no cycles, and enough rounds to cross it reproduce the
      -- junction tree exactly --- not nearly, and not up to a tolerance.
      --
      -- Run over four shapes, and at the model's width AND above it, because
      -- the claim is about a threshold and a threshold needs both sides.
      sequence_
        [ assertApproxWith 1e-9 (nm ++ " at width " ++ show w) 0
            (gap (exact net) (ijgpAt MinFill ChainSiblings w 30 net))
        | (nm, net) <- shapes
        , let need = solveWidth @(Tab P) defaultPolicy net
        , w <- [need, need + 2] ])

  , ("joingraph/THE-CLUSTERS-REALLY-ARE-BOUNDED", do
      -- The structural claim, and the whole reason to prefer a graph: the
      -- decomposition's width is the i-bound, where the TREE's width is
      -- whatever the model demands.  Checked on the shape where the two
      -- differ most.
      let (_, net) = nestedDiamond 0.3
          doms     = domainsOf net
          treeW    = solveWidth @(Tab P) defaultPolicy net
      sequence_
        [ assertBool ("width " ++ show w ++ " bounds the clusters")
            (jgdWidth (joinGraphDecomp ChainSiblings MinFill (Width w) doms) <= max w widest)
        | w <- [1 .. 4] ]
      assertBool "and the bound bites: the tree is wider than an i-bound of 2"
                 (treeW > 2))

  , ("joingraph/A-SINGLE-FACTOR-IS-NEVER-SPLIT", do
      -- The one case where the i-bound does not bind, stated so that the
      -- previous test's `max w widest` is not mistaken for slack.  A factor is
      -- an input and cannot be partitioned, so a cluster is as wide as the
      -- widest factor in it whatever the bound says.
      let (_, net) = diamond 0.3
          doms     = domainsOf net
          jgd      = joinGraphDecomp ChainSiblings MinFill (Width 1) doms
      assertEqual "the widest factor survives at an i-bound of 1"
                  (maximum (map length doms)) (jgdWidth jgd))

  , ("joingraph/ROUNDS-ARE-A-DIAL-AND-ONE-IS-NOT-ENOUGH", do
      -- Calibration.  Information crosses one edge per round, so on a model
      -- wider than one cluster a single round cannot have reached everything
      -- and more rounds must change the answer.  If this ever stopped being
      -- true the round count would be doing nothing.
      let (_, net) = nestedDiamond 0.3
          need     = solveWidth @(Tab P) defaultPolicy net
          at r     = ijgpAt MinFill ChainSiblings need r net
      assertBool "one round differs from many"
                 (gap (at 1) (at 30) > 1e-6)
      assertApproxWith 1e-9 "and many rounds have settled" 0
                       (gap (at 30) (at 40)))

  , ("joingraph/THE-RECONNECTION-CHANGES-THE-ANSWER", do
      -- WHY ConnectPolicy IS DATA.  Same model, same i-bound, same rounds ---
      -- and the two rules for rejoining a split bucket disagree.  Neither is
      -- nearer the truth as a matter of principle, which is exactly why the
      -- choice is the caller's and is named at the call site.
      --
      -- Asserted as a DIFFERENCE and not as digits: what is being pinned is
      -- that the knob is live, not what either rule answers.
      --
      -- The width matters and is the point of the second assertion.  The two
      -- rules can only differ where a bucket splits into at least THREE
      -- mini-buckets --- a chain and a star over two nodes are the same edge
      -- --- so at width 2 this model produces identical graphs and the knob is
      -- dead.  A test that asserted a difference there would be asserting
      -- nothing, so both halves are here: the graphs differ, and the answers
      -- they give differ.
      let (_, net) = nestedDiamond 0.3
          doms     = domainsOf net
          edgesAt cp w = jgdEdges (joinGraphDecomp cp MinFill (Width w) doms)
      assertBool "the two reconnections build different graphs"
                 (edgesAt ChainSiblings 1 /= edgesAt StarSiblings 1)
      assertBool "and different answers follow"
                 (gap (ijgpAt MinFill ChainSiblings 1 6 net)
                      (ijgpAt MinFill StarSiblings  1 6 net) > 1e-9)
      assertEqual "while at width 2 no bucket splits three ways, so they agree"
                  (edgesAt ChainSiblings 2) (edgesAt StarSiblings 2))

  , ("joingraph/THE-ORDER-CHANGES-THE-ANSWER-TOO", do
      -- The other half of the same point, and the reason 'ijgp' names an order
      -- rather than inheriting min-fill.  On a TREE the order is invisible ---
      -- V5, and @policy/THE-ORDER-DOES-NOT-CHANGE-THE-ANSWER@ --- but a
      -- bounded graph is built by the order, so here it is a real choice.
      let (_, net) = nestedDiamond 0.3
          byFill   = ijgpAt MinFill        ChainSiblings 2 6 net
          byRev    = ijgpAt ReverseMinFill ChainSiblings 2 6 net
      assertBool "min-fill and its reverse disagree at a binding width"
                 (gap byFill byRev > 1e-9))

  , ("joingraph/THE-DEFAULT-SOLVER-IS-EXACT-WHERE-IT-SAYS-IT-IS", do
      -- 'ijgp' itself, not 'ijgpWith': the constant a caller actually reaches
      -- for, with its causal order and its warning.  At a width above the
      -- model's own it must agree with the junction tree AND report no
      -- WidthExceeded; below it, it must report one.  The absence of that
      -- warning is documented as a guarantee, so it is checked as one.
      let (_, net) = diamond 0.3
          need     = solveWidth @(Tab P) defaultPolicy net
          wide     = runSolverOn (ijgp @(Tab P) (Width (need + 2)) 30) net
          narrow   = runSolverOn (ijgp @(Tab P) (Width 1) 30) net
      assertApproxWith 1e-9 "exact above the model's width" 0
                       (gap (exact net) (resValues wide))
      assertEqual "and says so" [] [ () | WidthExceeded _ _ <- resWarnings wide ]
      assertEqual "while a binding width is reported"
                  1 (length [ () | WidthExceeded _ _ <- resWarnings narrow ]))

  , ("joingraph/IT-RUNS-WHERE-THE-JUNCTION-TREE-CANNOT", do
      -- The reason it exists.  A wide shared-cause model has a treewidth the
      -- exact route cannot pay; this answers it at a bounded width, in the
      -- probability semiring, with no lattice and no idempotence.
      --
      -- What is asserted is that it ANSWERS --- one probability per class ---
      -- and not that the answer is right.  It is approximate here by
      -- construction; the exactness claim is the first test's.
      let (ns, net) = allOfShared 4 0.4
          got       = ijgpAt MinFill ChainSiblings 2 8 net
      assertEqual "one answer per class" (length ns) (Map.size got)
      assertBool "and they are probabilities"
                 (all (\v -> v >= -1e-12 && v <= 1 + 1e-12) (Map.elems got)))

  , ("joingraph/THE-PROBABILITY-ROUTE-UNDERFLOWS-PAST-A-ROUND-COUNT", do
      -- A FINDING, recorded rather than hidden, and the one thing a caller of
      -- this algorithm has to know.
      --
      -- Under (+, x) a cycle multiplies a message into a cluster that already
      -- carries it, so the numbers shrink every round.  Nothing here corrects
      -- that --- a correction needs division, which 'Math.ValuationAlgebra'
      -- does not have and deliberately (@semiring/MIN-HAS-NO-INVERSE@).  The
      -- shrinking is harmless while the readout can still divide the scale
      -- out, and then it is not: at some round the cluster's total underflows
      -- to zero and the answer becomes NaN.
      --
      -- On this shape that is round 35 at an i-bound of 2 and round 44 at 1.
      -- Both halves are asserted, because each alone would be misleading: that
      -- a SANE budget is safe, and that the cliff is REALLY THERE, so nobody
      -- deletes the warning on the grounds that they could not reproduce it.
      --
      -- MORE ROUNDS IS THEREFORE NOT BETTER.  Information crosses one edge per
      -- round, so the count worth paying for is the graph's diameter; past it
      -- the iteration is re-multiplying what it already knows.
      let (_, net) = nestedDiamond 0.3
          finite vs = all (\v -> v >= -1e-12 && v <= 1 + 1e-12) (Map.elems vs)
          at w r = ijgpAt MinFill ChainSiblings w r net
      sequence_
        [ assertBool ("still a probability at width " ++ show w
                        ++ ", " ++ show r ++ " rounds")
                     (finite (at w r))
        | w <- [1, 2, 3], r <- [1, 2, 5, 10, 20] ]
      assertBool "and the cliff is real: it degenerates by 60 rounds"
                 (not (finite (at 2 60))))

  , ("joingraph/EVERY-VARIABLE-IS-IN-SOME-CLUSTER", do
      -- The construction's obligation, and the one that would silently lose a
      -- class if it failed: a variable no cluster mentions gets no answer at
      -- all rather than a wrong one.
      sequence_
        [ assertEqual (nm ++ " covers every variable at width " ++ show w)
            (domUnions (domainsOf net))
            (domUnions (jgdClusters
                       (joinGraphDecomp cp MinFill (Width w) (domainsOf net))))
        | (nm, net) <- shapes
        , w  <- [1, 2, 3]
        , cp <- [ChainSiblings, StarSiblings] ])

  , ("joingraph/THE-EDGES-ARE-NORMALISED-AND-DISTINCT", do
      -- A self-loop or a repeated edge would make a cluster send itself a
      -- message, which double-counts on the spot.  Cheap to state and the kind
      -- of thing a construction gets wrong.
      sequence_
        [ do assertBool (nm ++ ": no self-loop") (all (uncurry (/=)) es)
             assertBool (nm ++ ": ordered")      (all (uncurry (<)) es)
             assertEqual (nm ++ ": distinct")    (length (nub es)) (length es)
        | (nm, net) <- shapes
        , w  <- [1, 2, 3]
        , cp <- [ChainSiblings, StarSiblings]
        , let es = jgdEdges (joinGraphDecomp cp MinFill (Width w) (domainsOf net)) ])
  ]
  where
    shapes =
      [ ("chain",         snd (chain 0.3))
      , ("diamond",       snd (diamond 0.3))
      , ("collider",      snd (collider 0.3 0.6))
      , ("nestedDiamond", snd (nestedDiamond 0.3))
      ]
    widest = maximum (map length (domainsOf (snd (nestedDiamond 0.3))))
