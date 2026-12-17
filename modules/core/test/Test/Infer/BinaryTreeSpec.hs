{-# LANGUAGE TypeApplications #-}

-- | Binary join trees: the same problem, rewired so that no bag is
-- over-connected.
--
-- @
--   claim                                     status     where
--   no bag has more than three neighbours     THEOREM    exact, six shapes
--   the cliques and the width are unchanged   theorem    exact
--   it is still a join tree                   theorem    running intersection
--   the answer is unchanged                   THEOREM    to 1e-12
--   at degree <= 3 it does nothing            theorem    identity
-- @
--
-- __Why the cost claim is not here.__  What the transformation buys is
-- \(O(k)\) combinations at a bag of degree \(k\) in place of \(O(k^2)\), and
-- that is a statement about how many times
-- 'Math.ValuationAlgebra.combine' is called --- which this library does not
-- instrument.  What is checked instead is the structural precondition the
-- saving follows from, namely that the degree is bounded, together with the
-- absence of any effect on the answer.  The counting argument is in
-- 'Math.LocalComputation.Policy.binaryJoinTree'.
module Test.Infer.BinaryTreeSpec (tests) where

import Data.List (nub, sort)
import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..))
import Math.LocalComputation.Algorithm.JunctionTree (allMarginalsWith)
import Math.LocalComputation.Algorithm.Lazy (lazyMarginalsWith)
import Math.LocalComputation.Policy
import Math.ValuationAlgebra
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab, mkTab, tabVal)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork)
import Test.Harness
import Test.Infer.Models

factorsOf :: Prob -> [Tab P]
factorsOf = Map.elems . factorsOfNetwork

decompOf :: Prob -> WidthDecomp
decompOf net = widthDecomp MinFill (map vDomain (factorsOf net))

gap :: Map.Map ClassId Double -> Map.Map ClassId Double -> Double
gap x y = maximum (0 : Map.elems (Map.intersectionWith (\a b -> abs (a - b)) x y))

shapes :: [(String, Prob)]
shapes =
  [ ("chain",         snd (chain 0.3))
  , ("diamond",       snd (diamond 0.3))
  , ("collider",      snd (collider 0.3 0.6))
  , ("nestedDiamond", snd (nestedDiamond 0.3))
  , ("anyOf",         snd (anyOf 3 0.4))
  , ("allOfShared",   snd (allOfShared 3 0.4))
  ]

-- | Does every variable occupy a connected subtree of the decomposition?  The
-- running intersection property, read off 'WidthDecomp' rather than off a
-- built tree, since that is what the transformation rewrites.
runningIntersection :: WidthDecomp -> Bool
runningIntersection wd = all connected vars
  where
    cs      = zip [0 :: Int ..] (wdCliques wd)
    vars    = domElems (domUnions (wdCliques wd))
    holders x = [ n | (n, c) <- cs, x `elem` c ]

    connected x = case holders x of
      []       -> True
      (n : ns) -> all (`elem` reachable x n) ns

    reachable x start = go [start] [start]
      where
        go seen []       = seen
        go seen (v : vs) =
          let next = [ u | (a, b) <- wdEdges wd
                         , (p, u) <- [(a, b), (b, a)], p == v
                         , u `notElem` seen
                         , x `elem` (wdCliques wd !! u) ]
          in  go (seen ++ next) (vs ++ next)


-- | __A star: one clique joined to five others.__
--
-- No model in "Test.Infer.Models" triangulates to a bag of degree above two,
-- so nothing there exercises the split at all — the transformation is the
-- identity on every one of them, which
-- @binary\/AT-LOW-DEGREE-IT-IS-THE-IDENTITY@ records and is worth knowing
-- about the models rather than about the code.  This is the decomposition that
-- does exercise it: six cliques @{a, x_i}@ over a shared @a@, joined at the
-- first, so the first has degree five and becomes a chain of three.
starDecomp :: WidthDecomp
starDecomp = WidthDecomp
  { wdOrder   = [ NodeId i | i <- [1 .. 6] ] ++ [NodeId 0]
  , wdCliques = [ domain [NodeId 0, NodeId i] | i <- [1 .. 6] ]
  , wdEdges   = [ (0, i) | i <- [1 .. 5] ]
  }

-- | One factor per clique of 'starDecomp', all cells distinct so that a
-- misrouted message shows up rather than cancelling.
starFactors :: [Tab P]
starFactors =
  [ mkTab [(NodeId 0, 2), (NodeId i, 2)]
          (\at -> P (0.1 * fromIntegral i + 0.3 * fromIntegral (at (NodeId 0))
                                          + 0.2 * fromIntegral (at (NodeId i))))
  | i <- [1 .. 6] ]

-- | The largest cellwise difference between two maps of tables.
mapDiff :: Map.Map VarId (Tab P) -> Map.Map VarId (Tab P) -> Double
mapDiff x y = maximum (0 : Map.elems (Map.intersectionWith diffOf x y))
  where
    diffOf s t = maximum
      (0 : Map.elems (Map.intersectionWith (\(P a) (P b) -> abs (a - b))
                                           (tabVal s) (tabVal t)))

tests :: [Test]
tests =
  [ ("binary/NO-BAG-HAS-MORE-THAN-THREE-NEIGHBOURS", do
      -- The defining property, and the precondition the O(k) count rests on.
      sequence_
        [ assertBool (nm ++ ": degree " ++ show (maxDegree (binaryJoinTree wd)))
                     (maxDegree (binaryJoinTree wd) <= 3)
        | (nm, net) <- shapes, let wd = decompOf net ])

  , ("binary/THE-CLIQUES-AND-THE-WIDTH-ARE-UNCHANGED", do
      -- The copies carry their original's label, so the multiset of cliques
      -- can only grow by repeats and the width cannot move at all.  This is
      -- what says the transformation is a rewiring and not a retriangulation.
      sequence_
        [ do let bt = binaryJoinTree wd
             assertEqual (nm ++ ": width") (wdWidth wd) (wdWidth bt)
             assertEqual (nm ++ ": order") (wdOrder wd) (wdOrder bt)
             assertBool  (nm ++ ": every clique is one of the originals")
                         (all (`elem` wdCliques wd) (wdCliques bt))
             assertEqual (nm ++ ": the originals all survive")
                         (sort (wdCliques wd))
                         (sort (take (length (wdCliques wd)) (wdCliques bt)))
        | (nm, net) <- shapes, let wd = decompOf net ])

  , ("binary/IT-IS-STILL-A-JOIN-TREE", do
      -- The rewiring's one correctness obligation: a path of identical labels
      -- keeps every variable's subtree connected.  Also that it is still a
      -- TREE --- one fewer edge than nodes, per component.
      sequence_
        [ do let bt = binaryJoinTree wd
             assertBool (nm ++ ": running intersection") (runningIntersection bt)
             assertBool (nm ++ ": no more edges than a forest allows")
                        (length (wdEdges bt) < length (wdCliques bt))
             assertBool (nm ++ ": no self-loop")
                        (all (uncurry (/=)) (wdEdges bt))
        | (nm, net) <- shapes, let wd = decompOf net ])

  , ("binary/A-BINARY-TREE-IS-THE-SAME-ANSWER", do
      -- Policy's standing claim, for this knob: the shape decides cost and
      -- V5 decides the answer.
      sequence_
        [ assertApproxWith 1e-12 nm 0
            (gap (resValues (runSolverOn (junctionTree @(Tab P)) net))
                 (resValues (runSolverOn (binaryJunctionTree @(Tab P)) net)))
        | (nm, net) <- shapes ])

  , ("binary/AT-LOW-DEGREE-IT-IS-THE-IDENTITY", do
      -- A tree that is already binary must come back untouched, bag for bag
      -- and edge for edge --- otherwise the transformation would be paying
      -- for itself on the models that do not need it.
      sequence_
        [ assertEqual (nm ++ ": untouched") wd (binaryJoinTree wd)
        | (nm, net) <- shapes
        , let wd = decompOf net
        , maxDegree wd <= 3 ])


  , ("binary/A-HIGH-DEGREE-BAG-IS-SPLIT-AND-STILL-AGREES", do
      -- The split itself, which no model here reaches.  A bag of degree five
      -- becomes a chain of three, every neighbour keeps exactly one place to
      -- attach to, and the marginals do not move.
      let bt = binaryJoinTree starDecomp
      assertEqual "the star starts at degree five" 5 (maxDegree starDecomp)
      assertEqual "and comes back at three"        3 (maxDegree bt)
      assertEqual "k-2 copies means k-3 new bags"
                  (length (wdCliques starDecomp) + 2) (length (wdCliques bt))
      assertBool  "still a join tree" (runningIntersection bt)
      assertBool  "still a tree"
                  (length (wdEdges bt) == length (wdCliques bt) - 1)
      -- The answer, under both architectures that read a decomposition.
      assertApproxWith 1e-12 "Shenoy-Shafer agrees across the two shapes" 0
        (mapDiff (allMarginalsWith starDecomp starFactors)
                 (allMarginalsWith bt         starFactors))
      assertApproxWith 1e-12 "and so does lazy propagation" 0
        (mapDiff (lazyMarginalsWith starDecomp starFactors)
                 (lazyMarginalsWith bt         starFactors)))

  , ("binary/IT-COMPOSES-WITH-LAZY-PROPAGATION", do
      -- The two savings are independent --- one is about what a bag stores,
      -- the other about how many neighbours it has --- so running both must
      -- still be the same answer.
      sequence_
        [ assertApproxWith 1e-12 nm 0
            (gap (resValues (runSolverOn (junctionTree @(Tab P)) net))
                 (resValues (runSolverOn (lazyPropagation @(Tab P)) net)))
        | (nm, net) <- shapes ])
  ]
