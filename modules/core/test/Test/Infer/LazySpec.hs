{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | Lazy propagation: the junction tree's answer without the junction tree's
-- bag potential.
--
-- @
--   claim                                        status     where
--   project eliminates onto the separator        theorem    exact
--   its factors' combination is the marginal     theorem    to 1e-12
--   lazy = Shenoy-Shafer                         THEOREM    to 1e-12, six shapes
--   no message factor is as wide as its bag      MEASURED   on the wide shapes
--   the order inside a bag changes no answer     theorem    V5 again
-- @
--
-- __The fourth row is the point__, and it is a measurement rather than a law:
-- lazy propagation is not a different answer and not a different tree, so the
-- only thing that can distinguish it is what it builds on the way, and that is
-- what is counted here.
module Test.Infer.LazySpec (tests) where

import qualified Data.Map.Strict as Map

import Math.LocalComputation.Algorithm.JunctionTree (buildJoinTreeWith, treeWidth)
import Math.LocalComputation.Algorithm.Lazy
import Math.LocalComputation.Policy
import Math.ValuationAlgebra
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab, tabVal)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork)
import Test.Harness
import Test.Infer.Models

factorsOf :: Prob -> [Tab P]
factorsOf = Map.elems . factorsOfNetwork

-- | The largest disagreement between two answers, over the classes both give.
gap :: Map.Map ClassId Double -> Map.Map ClassId Double -> Double
gap x y = maximum (0 : Map.elems (Map.intersectionWith (\a b -> abs (a - b)) x y))

-- | The largest cellwise difference between two tables on the same frame.
diffOf :: Tab P -> Tab P -> Double
diffOf s t = maximum
  (0 : Map.elems (Map.intersectionWith (\(P a) (P b) -> abs (a - b))
                                       (tabVal s) (tabVal t)))

bySS, byLazy, byLazyBinary :: Prob -> Map.Map ClassId Double
bySS         = resValues . runSolverOn (junctionTree @(Tab P))
byLazy       = resValues . runSolverOn
                 (lazyPropagationWith @(Tab P) AsTriangulated (Fixed MinFill))
byLazyBinary = resValues . runSolverOn (lazyPropagation @(Tab P))

shapes :: [(String, Prob)]
shapes =
  [ ("chain",         snd (chain 0.3))
  , ("diamond",       snd (diamond 0.3))
  , ("collider",      snd (collider 0.3 0.6))
  , ("nestedDiamond", snd (nestedDiamond 0.3))
  , ("anyOf",         snd (anyOf 3 0.4))
  , ("allOfShared",   snd (allOfShared 3 0.4))
  ]

-- | The widest factor lazy propagation ever puts in a message, against the
-- widest bag of the tree it is propagating over.
widestMessage :: Prob -> (Int, Int)
widestMessage net = (widest, treeWidth t)
  where
    fs   = factorsOf net
    wd   = widthDecomp MinFill (map vDomain fs)
    t    = buildJoinTreeWith wd fs
    msgs = lazyPropagateWith (wdOrder wd) t
    widest = maximum (0 : [ length (vDomain f) | m <- Map.elems msgs, f <- m ])

tests :: [Test]
tests =
  [ ("lazy/PROJECT-LEAVES-ONLY-THE-SEPARATOR", do
      -- The one operation this architecture adds: eliminate down to a domain
      -- without combining.  Two obligations --- what is left mentions nothing
      -- outside the target, and its combination is the marginal the junction
      -- tree would have formed.
      let fs         = factorsOf (snd (diamond 0.3))
          (f0 : _)   = fs
          keep       = domain (take 1 (domElems (vDomain f0)))
          out  = project [] keep fs
      assertBool "nothing outside the separator survives"
                 (all (\f -> vDomain f `domSubset` keep) out)
      assertApproxWith 1e-12 "and the combination is the marginal" 0
                       (diffOf (marginalise keep (combineAll fs))
                               (combineAll out)))

  , ("lazy/LAZY-AND-SHENOY-SHAFER-AGREE", do
      -- THE POINT.  Same tree, same schedule, same numbers --- asserted as
      -- equality to 1e-12 and not as closeness, because a decomposed potential
      -- is a storage decision and not an approximation.
      sequence_
        [ assertApproxWith 1e-12 nm 0 (gap (bySS net) (byLazy net))
        | (nm, net) <- shapes ])

  , ("lazy/THE-BINARY-TREE-DOES-NOT-CHANGE-IT-EITHER", do
      -- The two savings compose, and neither is visible in the answer.
      sequence_
        [ assertApproxWith 1e-12 nm 0 (gap (bySS net) (byLazyBinary net))
        | (nm, net) <- shapes ])

  , ("lazy/A-MESSAGE-FACTOR-IS-NARROWER-THAN-ITS-BAG", do
      -- What the architecture is FOR, measured rather than argued: the widest
      -- thing built during propagation, against the widest bag of the same
      -- tree.  Shenoy-Shafer forms the bag potential itself, so its number is
      -- the second one by construction; this one is at most that and on a
      -- structured model strictly less.
      sequence_
        [ do let (widest, w) = widestMessage net
             assertBool (nm ++ ": no message factor exceeds the tree width")
                        (widest <= w)
        | (nm, net) <- shapes ]
      -- And on the shape built to have a wide bag, it is strictly less.
      let (widest, w) = widestMessage (snd (allOfShared 3 0.4))
      assertBool ("allOfShared: " ++ show widest ++ " < " ++ show w)
                 (widest < w))

  , ("lazy/THE-ORDER-INSIDE-A-BAG-IS-A-COST-AND-NOT-AN-ANSWER", do
      -- V5, at the one place this architecture has a schedule the junction
      -- tree does not: the elimination order WITHIN a bag.  Reversing it must
      -- change nothing.
      sequence_
        [ do let fs  = factorsOf net
                 wd  = widthDecomp MinFill (map vDomain fs)
                 fwd = lazyMarginalsOrderedBy (wdOrder wd)           wd fs
                 rev = lazyMarginalsOrderedBy (reverse (wdOrder wd)) wd fs
             assertApproxWith 1e-12 (nm ++ ": reversed") 0
               (maximum (0 : Map.elems
                  (Map.intersectionWith diffOf fwd rev)))
        | (nm, net) <- shapes ])

  , ("lazy/IT-CARRIES-THE-SAME-WIDTH-AND-WARNINGS", do
      -- Same tree as the junction tree, so the reported width and the model's
      -- guards must be identical: choosing this architecture is not also
      -- choosing a decomposition.
      sequence_
        [ do assertEqual (nm ++ ": width")
               (resWidth (runSolverOn (junctionTree @(Tab P)) net))
               (resWidth (runSolverOn
                  (lazyPropagationWith @(Tab P) AsTriangulated (Fixed MinFill)) net))
             assertEqual (nm ++ ": warnings")
               (resWarnings (runSolverOn (junctionTree @(Tab P)) net))
               (resWarnings (runSolverOn
                  (lazyPropagationWith @(Tab P) AsTriangulated (Fixed MinFill)) net))
        | (nm, net) <- shapes ])
  ]
