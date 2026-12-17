{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The DAG solver: the tree it builds, and the property that makes it
-- correct.
--
-- Two things are worth checking separately from the end-to-end answers.
--
-- __The running intersection property.__  It is what discharges, structurally,
-- the obligation that the old forward driver needed a separator to meet — and
-- got wrong.  If a class appears in two bags, it must appear in every bag on
-- the path between them; otherwise a message can carry information about a
-- class that a later bag does not know it already has, and the answer
-- double-counts.
--
-- __The width.__  Elimination is bounded by treewidth where a directed
-- traversal grows with depth.  On the nested diamonds the tree's width stays
-- put as levels are added, and that is measured here.
module Test.Infer.JoinTreeSpec (tests) where

import Data.List (nub)
import qualified Data.Map.Strict as Map

import Math.LocalComputation.Algorithm.JunctionTree
import Spyderisk.Infer.Solver.Network (allClasses)
import Spyderisk.Likelihood.API
import Spyderisk.Infer.Solver.Solve
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Test.Harness
import Test.Infer.Models

factorsOf :: Prob -> [Tab P]
factorsOf = Map.elems . factorsOfNetwork

-- | Does every class occupy a connected subtree?
runningIntersection :: JoinTree v -> Bool
runningIntersection t = all connected classes
  where
    bags    = Map.toList (jtBags t)
    classes = domElems (domUnions [ bagLabel b | (_, b) <- bags ])
    holders c = [ n | (n, b) <- bags, c `elem` bagLabel b ]

    connected c = case holders c of
      []       -> True
      (n : ns) -> all (`elem` reachable c n) ns

    -- walk the tree, never leaving bags that hold c
    reachable c start = go [start] [start]
      where
        go seen []       = seen
        go seen (v : vs) =
          let next = [ u | (a, b) <- jtEdges t
                         , (x, u) <- [(a, b), (b, a)], x == v
                         , u `notElem` seen
                         , c `elem` bagLabel (jtBags t Map.! u) ]
          in  go (seen ++ next) (vs ++ next)

-- | The join tree "Math.LocalComputation.Algorithm.JunctionTree" builds, and the property
-- that makes propagation correct.
--
-- Checks: every factor and every class is covered; the __running intersection
-- property__; that the result is a tree; that width is bounded by treewidth
-- rather than depth; that one propagation yields every marginal; and that the
-- answer does not depend on the elimination order.
tests :: [Test]
tests =
  [ ("jointree/covers-every-factor", do
      let (_, g) = nestedDiamond 0.3
          fs     = factorsOf g
          t      = buildJoinTree fs
          labels = [ bagLabel b | b <- Map.elems (jtBags t) ]
      assertBool "every factor's domain sits in some bag"
                 (all (\f -> any (vDomain f `domSubset`) labels) fs))

  , ("jointree/THE-ADJACENCY-INDEX-IS-THE-SCAN", do
      -- Propagation asks for every bag's neighbours, so it builds the index
      -- once rather than scanning the edge list per bag.  What it must give
      -- back is 'neighbours' exactly, ORDER INCLUDED: that order is the order
      -- the incoming messages are combined in, and a carrier lax about
      -- associativity answers differently if it changes.
      sequence_
        [ let t = buildJoinTree (factorsOf g)
          in  assertEqual (name ++ ": index is the scan")
                [ (n, neighbours t n) | n <- Map.keys (jtBags t) ]
                [ (n, Map.findWithDefault [] n (adjacency t))
                | n <- Map.keys (jtBags t) ]
        | (name, g) <- [ ("chain",         snd (chain 0.3))
                       , ("diamond",       snd (diamond 0.3))
                       , ("nestedDiamond", snd (nestedDiamond 0.3))
                       , ("collider",      snd (collider 0.3 0.6)) ] ])

  , ("jointree/covers-every-class", do
      let (_, g) = nestedDiamond 0.3
          t      = buildJoinTree (factorsOf g)
          covered = domUnions [ bagLabel b | b <- Map.elems (jtBags t) ]
      assertEqual "all classes" (domain (allClasses g)) covered)

  , ("jointree/running-intersection-property", do
      -- The property the old separator had to be chosen to satisfy, and which
      -- the tree construction gives outright.
      sequence_
        [ assertBool ("RIP for " ++ name)
                     (runningIntersection (buildJoinTree (factorsOf g)))
        | (name, g) <- [ ("chain",   snd (chain 0.3))
                       , ("diamond", snd (diamond 0.3))
                       , ("nested",  snd (nestedDiamond 0.3))
                       , ("collider", snd (collider 0.3 0.6)) ] ])

  , ("jointree/is-a-tree", do
      let t = buildJoinTree (factorsOf (snd (nestedDiamond 0.3)))
          n = Map.size (jtBags t)
      assertEqual "edges = bags - 1" (n - 1) (length (jtEdges t)))

  , ("jointree/width-is-bounded-by-treewidth-not-depth", do
      -- The measurement: adding diamonds does not widen the
      -- tree.  Both models here have treewidth 2, so both trees have width 3.
      let w1 = treeWidth (buildJoinTree (factorsOf (snd (diamond 0.3))))
          w2 = treeWidth (buildJoinTree (factorsOf (snd (nestedDiamond 0.3))))
      assertEqual "one diamond"  3 w1
      assertEqual "two diamonds" 3 w2)

  , ("jointree/every-marginal-in-one-propagation", do
      -- Two passes, every class answered.  This is the requirement a Spyderisk
      -- model has -- a likelihood on every consequence, not on one -- and the
      -- reason the driver is a junction tree rather than a query engine.
      let (_, g) = nestedDiamond 0.3
          ms     = allMarginals (factorsOf g)
      assertEqual "one marginal per class"
                  (domain (allClasses g)) (domain (Map.keys ms))
      sequence_ [ assertEqual ("domain of " ++ show c) (domSingleton c) (vDomain v)
                | (c, v) <- Map.toList ms ])

  , ("jointree/answer-does-not-depend-on-the-elimination-order", do
      -- V5 is what licenses this.  Reversing the factor order changes the
      -- min-fill tie-breaking and so the tree; the answers must not move.
      let (_, g)  = nestedDiamond 0.3
          fs      = factorsOf g
          answers order = [ readAt v c 1 | (c, v) <- Map.toList (allMarginals order) ]
      sequence_ [ assertApproxWith 1e-9 "order-independent" a b
                | (a, b) <- zip (answers fs) (answers (reverse fs)) ])
  ]
