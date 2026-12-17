{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | Division, and the architecture it buys.
--
-- @
--   claim                                    status     where
--   sdiv inverts <.> off zero                theorem    exact
--   0/0 = 0, the LS convention               theorem    by construction
--   vDivide inverts combine (D1)             theorem    to 1e-12
--   HUGIN = Shenoy-Shafer                    THEOREM    to 1e-12, six shapes
--   propagation leaves the tree consistent   theorem    the naming property
--   only P is divisible                      COMPILE    stated, not run
-- @
--
-- __The fourth row is the point.__  Two architectures, two storage schemes,
-- one answer.  HUGIN is not an approximation of the junction tree and not a
-- variant of it — it computes the same marginals from the same tree, and the
-- test asserts equality rather than closeness.
--
-- __The last row cannot be a test, and is the most important thing here.__
-- That @'Spyderisk.Infer.hugin' \@(Tab Poss)@ does not compile is a statement
-- about which instances exist, so no runtime assertion can make it; what is
-- checked instead is the counterexample underneath it —
-- @semiring\/MIN-HAS-NO-INVERSE@ in "Test.Infer.SemiringSpec" — and the
-- positive law here.  The two together say that the class boundary falls where
-- the algebra puts it.
module Test.Infer.HuginSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.LocalComputation.Algorithm.Hugin
import Math.LocalComputation.Algorithm.JunctionTree
       (JoinTree(..), Bag(..), buildJoinTreeWith)
import Math.LocalComputation.Carrier.Table (tabOne)
import Math.LocalComputation.Policy
import Math.Graph (NodeId(..))
import Math.Semiring
import Math.ValuationAlgebra
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab(..), mkTab)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork)
import Test.Harness
import Test.Infer.Models

factorsOf :: Prob -> [Tab P]
factorsOf = Map.elems . factorsOfNetwork

-- | The largest disagreement between two answers, over the classes both give.
gap :: Map.Map ClassId Double -> Map.Map ClassId Double -> Double
gap x y = maximum (0 : Map.elems (Map.intersectionWith (\a b -> abs (a - b)) x y))

bySS, byHugin :: Prob -> Map.Map ClassId Double
bySS    = resValues . runSolverOn (junctionTree @(Tab P))
byHugin = resValues . runSolverOn (hugin       @(Tab P))

-- | The largest cellwise difference between two tables on the same frame.
diffOf :: Tab P -> Tab P -> Double
diffOf s t = maximum
  (0 : Map.elems (Map.intersectionWith (\(P a) (P b) -> abs (a - b))
                                       (tabVal s) (tabVal t)))

-- | A table over one or two variables, from a list of cells.
tab1 :: VarId -> [Double] -> Tab P
tab1 v ps = mkTab [(v, length ps)] (\at -> P (ps !! at v))

tab2 :: VarId -> VarId -> [[Double]] -> Tab P
tab2 u v ps = mkTab [(u, length ps), (v, maximum (0 : map length ps))]
                    (\at -> P (ps !! at u !! at v))

shapes :: [(String, Prob)]
shapes =
  [ ("chain",         snd (chain 0.3))
  , ("diamond",       snd (diamond 0.3))
  , ("collider",      snd (collider 0.3 0.6))
  , ("nestedDiamond", snd (nestedDiamond 0.3))
  , ("anyOf",         snd (anyOf 3 0.4))
  , ("allOfShared",   snd (allOfShared 3 0.4))
  ]

-- | Division, and the HUGIN architecture over it.
--
-- Checks: the scalar inverse law and the zero convention; the valuation-level
-- D1 and D2; that HUGIN and Shenoy--Shafer agree on every shape and under
-- either order; that propagation leaves every clique holding its own marginal;
-- and that the two architectures agree on the reported width, being handed the
-- same tree.
tests :: [Test]
tests =
  [ ("hugin/SDIV-INVERTS-THE-PRODUCT", do
      -- The scalar law, and the whole content of 'DivisibleSemiring'.
      sequence_
        [ assertApproxWith 1e-12 ("(" ++ show a ++ " * " ++ show b ++ ") / " ++ show b)
                           a (unP (sdiv (P a <.> P b) (P b)))
        | a <- [0, 0.25, 1, 7.5], b <- [0.5, 1, 3] ]
      -- And the convention where no inverse exists.  Annihilation means zero
      -- destroys its argument, so this is a CHOICE and not a derivation ---
      -- the Lauritzen-Spiegelhalter one, and the reason it is right is that a
      -- separator of no mass sits under a clique of no mass.
      assertEqual "0/0 is 0, not NaN" (P 0) (sdiv (P 0) (P 0))
      assertBool  "and it is a number" (not (isNaN (unP (sdiv (P 0) (P 0))))))

  , ("hugin/VDIVIDE-INVERTS-COMBINE", do
      -- D1 at the valuation level, over a sub-domain divisor, which is the
      -- only shape HUGIN ever divides by.
      let a = NodeId 0
          b = NodeId 1
          f = tab2 a b [[0.1, 0.4], [0.2, 0.3]]
          g = tab1 b [0.25, 0.75]
      assertApproxWith 1e-12 "D1: (f (x) g) / g = f" 0
                       (diffOf f (vDivide (combine f g) g))
      -- D2: the domain is the union, exactly as combine's is.
      assertEqual "D2: the domain is the union"
                  (domUnion (vDomain f) (vDomain g)) (vDomain (vDivide f g))
      -- D3: a zero divisor gives zero rather than NaN or an error.
      let z = tab1 b [0, 1]
      assertBool "D3: dividing by a zero cell stays finite"
                 (all (\(P x) -> not (isNaN x)) (Map.elems (tabVal (vDivide f z))))
      -- Dividing by the neutral element changes nothing.
      assertApproxWith 1e-12 "f / e = f" 0
                       (diffOf f (vDivide f (tabOne (tabDom f)))))

  , ("hugin/HUGIN-AND-SHENOY-SHAFER-AGREE", do
      -- THE POINT.  Two architectures, two storage schemes, one answer ---
      -- asserted as equality to 1e-12 and not as closeness, because HUGIN is
      -- not an approximation of the junction tree.
      sequence_
        [ assertApproxWith 1e-12 nm 0 (gap (bySS net) (byHugin net))
        | (nm, net) <- shapes ])

  , ("hugin/THE-ORDER-DOES-NOT-CHANGE-THE-ANSWER", do
      -- V5 again, and for the same reason it holds for the junction tree: the
      -- order picks the tree and the tree does not pick the answer.  Worth its
      -- own check here because HUGIN also has to ROOT the tree, and a rooting
      -- that leaked into the answer would be a bug this would catch.
      sequence_
        [ assertApproxWith 1e-12 (nm ++ " under " ++ show op) 0
            (gap (bySS net)
                 (resValues (runSolverOn (huginWith @(Tab P) (Fixed op)) net)))
        | (nm, net) <- shapes
        , op <- [MinFill, ReverseMinFill] ])

  , ("hugin/PROPAGATION-LEAVES-THE-TREE-CONSISTENT", do
      -- The property the architecture is NAMED for, and what distinguishes it
      -- from Shenoy-Shafer as a data structure rather than as an answer: after
      -- the two passes every clique potential IS that clique's marginal, so
      -- two cliques sharing a variable agree about it and a query needs no
      -- further message passing.
      --
      -- Checked directly against the joint, on a model small enough to build
      -- one: the whole product marginalised onto each bag's label.
      let (_, net) = diamond 0.3
          fs       = factorsOf net
          wd       = widthDecomp MinFill (map vDomain fs)
          jt       = buildJoinTreeWith wd fs
          pots     = huginPotentials jt
          joint    = combineAll fs
      assertBool "the tree has bags to check" (not (Map.null (jtBags jt)))
      sequence_
        [ assertApproxWith 1e-12 ("bag " ++ show n ++ " holds its marginal") 0
            (diffOf (marginalise (vDomain p) joint) p)
        | (n, b) <- Map.toList (jtBags jt)
        , Just p <- [Map.lookup n pots]
        , not (null (bagLabel b)) ])

  , ("hugin/THE-ROOTING-IS-A-TRAVERSAL-AND-COVERS-THE-FOREST", do
      -- HUGIN needs the traversal written down where Shenoy-Shafer gets it
      -- from the recursion, so the rooting is a thing that can be wrong.  Two
      -- obligations: every bag but one per component is somebody's child, and
      -- no bag is its own ancestor by appearing twice.
      sequence_
        [ do let jt  = buildJoinTreeWith (widthDecomp MinFill doms) fs
                 es  = rootedEdges jt
                 kids = map fst es
             assertEqual (nm ++ ": every child appears once")
                         (length kids) (length (Map.fromList (zip kids kids)))
             assertBool (nm ++ ": no bag is its own parent")
                        (all (uncurry (/=)) es)
             assertBool (nm ++ ": the edges are the tree's")
                        (all (\(c, p) -> (min c p, max c p) `elem` jtEdges jt) es)
             assertEqual (nm ++ ": one root per component")
                         (length (jtBags jt) - length (jtEdges jt))
                         (length (jtBags jt) - length es)
        | (nm, net) <- shapes
        , let fs   = factorsOf net
        , let doms = map vDomain fs ])

  , ("hugin/THE-TWO-ARCHITECTURES-REPORT-THE-SAME-WIDTH", do
      -- They are handed the same tree, so they must.  This is what says the
      -- choice of architecture is not also a change of decomposition --- the
      -- cost model is shared, and only the constant factor at a clique differs.
      sequence_
        [ assertEqual nm (resWidth (runSolverOn (junctionTree @(Tab P)) net))
                         (resWidth (runSolverOn (hugin       @(Tab P)) net))
        | (nm, net) <- shapes ])

  , ("hugin/IT-CARRIES-THE-SAME-WARNINGS", do
      -- The guards are the model's business and not the algorithm's, so a
      -- caller swapping architectures must not lose them.  The reference
      -- model's dropped causes are the case that matters.
      sequence_
        [ assertEqual nm (resWarnings (runSolverOn (junctionTree @(Tab P)) net))
                         (resWarnings (runSolverOn (hugin       @(Tab P)) net))
        | (nm, net) <- shapes ])
  ]
