{-# LANGUAGE TypeApplications #-}

-- | __Policies are data, and here is what that buys.__
--
-- "Math.LocalComputation.Policy" and "Math.LocalComputation.Algorithm" split every dial an
-- algorithm exposes out of its type and into a value passed at the call site.
-- Three things follow, and each is checked here:
--
-- [the order is free] By V5 a 'WidthDecomp' changes the cost and not the
--   answer, so min-fill, its reverse and an arbitrary order agree exactly.
--   That is what makes an order a /policy/ rather than a correctness-critical
--   parameter, and it is the fixture the schedule-invariance work extends to
--   the lax carriers.
--
-- [the solver is free] The three DAG solvers of 'DagAlg' answer the same
--   question and agree wherever the width does not bind, sharing only the
--   algebra and the decomposition.
--
-- [the width is not free, and only one solver has one] A tight
--   'Math.LocalComputation.Policy.Width' changes an answer.  Nothing else in a
--   'SolvePolicy' can, and no exact algorithm can be handed one — that half is
--   a __type__ error and so is checked by the compiler rather than here.  See
--   "Math.LocalComputation.Algorithm".
--
-- And one about the other decomposition: declining to condense is a policy
-- too, and 'Math.LocalComputation.Policy.flatDep' is how it is said.
module Test.Infer.PolicySpec (tests) where

import Data.List (sort)
import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..))
import Math.ValuationAlgebra
import Math.LocalComputation.Algorithm.Condense (membersOf)
import Math.LocalComputation.Algorithm.JunctionTree (buildJoinTree, treeWidth)
import Math.LocalComputation.Policy
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer
import Spyderisk.Infer.Solver.Unroll (unroll)
import Test.Infer.TranslateSpec (netOf)
import Test.Spyderisk.CaseStudy (CaseStudy, allCaseStudies)
import Spyderisk.Infer.Solver.Solve
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Test.Harness
import Test.Infer.Models

-- | Re-type a probability model onto the ordinal scale, which is where a
-- 'Math.Lattice.Lattice' -- and so the fixpoint route -- is
-- available.  The same helper as "Test.Infer.ArchitectureSpec" 's.
asOrdinal :: Prob -> Network Olik Opop
asOrdinal net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input _ _ -> Input PSingleton LHigh
          Gated g   -> Gated (mapGatePop (const PSingleton) g))
  | c <- allClasses net ]

-- | The acyclic models the suite already uses.
nets :: [(String, Prob)]
nets = [ ("chain",    snd (chain 0.3))
       , ("diamond",  snd (diamond 0.3))
       , ("nested",   snd (nestedDiamond 0.3))
       , ("collider", snd (collider 0.3 0.6)) ]

-- | One of 'nets' by name.  Errors rather than substituting another model: a
-- test that silently measured the wrong shape would be worse than one that
-- fails.
netNamed :: String -> Prob
netNamed nm = case [ g | (n, g) <- nets, n == nm ] of
  (g : _) -> g
  []      -> error ("Test.Infer.PolicySpec: no model named " ++ nm)

factors :: Prob -> [Tab P]
factors = Map.elems . factorsOfNetwork

domainsOf :: Prob -> [Domain]
domainsOf = map vDomain . factors

-- | The reference model's domains, unrolled: 374 variables at width 21.
--
-- The four shapes above are small enough that a triangulation has little to
-- get wrong.  The two decomposition tests below are about /which/ tree gets
-- built out of many possible ones, so they are given a model with enough
-- cliques for the choice to be a real one.
refDomains :: [Domain]
refDomains = map vDomain (Map.elems (factorsOfNetwork net' :: Map.Map ClassId (Tab P)))
  where (net', _) = unroll (0 :: Double) (netOf (caseNamed "small"))

caseNamed :: String -> CaseStudy
caseNamed nm = maybe (error ("no case study " ++ nm)) id (lookup nm allCaseStudies)

-- | Every class's answer under a policy, as a list of doubles keyed by class.
--
-- Through "Spyderisk.Infer": the order and the DAG algorithm are what a
-- 'SolvePolicy' held, and 'dagSolverWith' is where a caller now names them.
under :: OrderPolicy -> DagAlg -> Prob -> [(ClassId, Double)]
under o alg g =
  Map.toList (resValues (runSolverOn (dagSolverWith @(Tab P) "policy" (SolvePolicy o alg) id) g))

-- | The same, for a policy that names only its order.
byOrder :: OrderPolicy -> Prob -> [(ClassId, Double)]
byOrder op = under op ByJunctionTree

-- | Pairwise comparison of two answer maps.
agree :: Double -> String -> [(ClassId, Double)] -> [(ClassId, Double)] -> IO ()
agree eps what xs ys = do
  assertEqual (what ++ ": the same classes") (map fst xs) (map fst ys)
  sequence_ [ assertApproxWith eps (what ++ " at " ++ show c) a b
            | ((c, a), (_, b)) <- zip xs ys ]

-- | The policy layer's own obligations.
--
-- Checks that varying the order leaves the answer alone; that the three DAG
-- solvers agree where the width does not bind; that a width below the model's
-- own moves every answer and at the model's own moves none; that a
-- 'WidthDecomp' describes the tree actually built; that a partial
-- 'GivenOrder' is completed; and that 'flatDep' and 'depDecomp' reach the same
-- fixpoint.
tests :: [Test]
tests =
  [ ("policy/THE-ORDER-DOES-NOT-CHANGE-THE-ANSWER", do
      -- V5 through the calculator's own entry point, rather than through
      -- Alg.Eliminate.  Min-fill against its exact reverse and against the
      -- classes in numerical order: three orders, one answer.
      --
      -- Here the carrier is exact and the
      -- theorem guarantees the result, which is what makes the test a
      -- CALIBRATION -- it says the policy is actually being honoured -- rather
      -- than a discovery.  Run over a lax carrier the same code becomes a real
      -- question.
      sequence_
        [ do let ordered = GivenOrder (sort (domElems (domUnions (domainsOf g))))
             agree 1e-9 (nm ++ ": reversed")   (byOrder MinFill g)
                                               (byOrder ReverseMinFill g)
             agree 1e-9 (nm ++ ": by number")  (byOrder MinFill g)
                                               (byOrder ordered g)
        | (nm, g) <- nets ])

  , ("policy/THE-INDEXED-CLIQUE-PAIRS-BUILD-THE-SAME-TREE", do
      -- 'overlappingPairs' omits every clique pair that shares no variable,
      -- of which there are quadratically many, and 'spanningTree' closes the
      -- tree with them at the end instead.  The claim is that the tree is
      -- identical edge for edge, not merely a valid one, so it is checked
      -- against 'allPairs' --- the definition written out --- on every shape
      -- here and under both orders, the reversed one included because it
      -- changes which cliques exist.
      sequence_
        [ do let cs = maximalOnly (cliquesOf ds (orderFor op ds))
                 n  = length cs
             assertEqual (nm ++ ": same tree")
               (spanningTree n (allPairs cs))
               (spanningTree n (overlappingPairs cs))
        | (nm, ds) <- ("reference", refDomains) : [ (n, domainsOf g) | (n, g) <- nets ]
        , op <- [MinFill, ReverseMinFill] ])

  , ("policy/THE-KEPT-FILL-SCORES-GIVE-THE-SAME-ORDER", do
      -- 'minFillOrder' rescores only the two-step neighbourhood of the
      -- variable it just eliminated and keeps every other score.  The claim is
      -- that this is the same ORDER, not merely as good an order --- everything
      -- downstream is a function of it, and a lax carrier's answer is a
      -- function of the tree --- so it is checked against
      -- 'minFillOrderRescoring', which rescores everything every round.
      sequence_
        [ assertEqual (nm ++ ": same order")
            (minFillOrderRescoring ds)
            (minFillOrder ds)
        | (nm, ds) <- ("reference", refDomains)
                        : [ (n, domainsOf g) | (n, g) <- nets ] ])

  , ("policy/THE-THREE-DAG-SOLVERS-AGREE-WHERE-THE-WIDTH-DOES-NOT-BIND", do
      -- The junction tree, variable elimination and mini-bucket at a bound no
      -- bucket reaches.  They share the algebra and the decomposition and
      -- nothing else: the tree passes messages, elimination folds down a list,
      -- and the third partitions buckets it never has to split.
      --
      -- So the policy is a genuine choice of ALGORITHM and not a relabelling
      -- of one, and swapping it does not move the answer.
      sequence_
        [ do let byTree = under MinFill ByJunctionTree g
             agree 1e-9 (nm ++ ": elimination") byTree
                        (under MinFill ByElimination g)
             agree 1e-9 (nm ++ ": mini-bucket at 99") byTree
                        (under MinFill (ByMiniBucket (Width 99)) g)
        | (nm, g) <- nets ])

  , ("policy/A-TIGHT-WIDTH-IS-THE-ONLY-FIELD-THAT-MOVES-AN-ANSWER", do
      -- The other half of the previous test, and the reason the width is a
      -- policy field at all: it does something, and it is the only field that
      -- does.
      --
      -- The calibration is against each model's OWN width rather than against
      -- 99: at 'wdWidth' the bound is exactly the largest intermediate exact
      -- elimination would form, so no bucket is ever split and the approximate
      -- algorithm IS the exact one.  Anything below that is approximate.
      let exact nm = under MinFill ByJunctionTree (netNamed nm)
          at w nm  = under MinFill (ByMiniBucket (Width w))
                           (netNamed nm)
          ownWidth = wdWidth . widthDecomp MinFill . domainsOf . netNamed

      sequence_
        [ agree 1e-9 (nm ++ " at its own width") (exact nm)
                     (at (ownWidth nm) nm)
        | (nm, _) <- nets ]

      -- And below it every one of these shapes moves -- INCLUDING the chain,
      -- which is the place the two width conventions bite.  A chain's
      -- treewidth is 1 in the usual convention, but a Width counts VARIABLES
      -- (as 'wdWidth' and 'treeWidth' do), and a chain's own gate factors are
      -- already two variables wide.  So a Width of 1 splits every factor of
      -- every model here, and there is no shape at which it says nothing.
      let moved =
            [ nm | (nm, _) <- nets
                 , or [ abs (a - b) > 1e-9
                      | ((_, a), (_, b)) <- zip (exact nm) (at 1 nm) ] ]
      assertEqual "a width of 1 moves every one of these"
                  (map fst nets) moved)

  , ("policy/the-decomposition-describes-the-tree-it-builds", do
      -- wdWidth and treeWidth are the same number by construction -- the tree's
      -- bags ARE the decomposition's cliques -- and the point of saying so is
      -- that a caller can size a run BEFORE building anything with a carrier
      -- in it.  This is what makes the 'widthExceeded' guard writable.
      sequence_
        [ do let fs = factors g
                 wd = widthDecomp MinFill (map vDomain fs)
             assertEqual (nm ++ ": width") (treeWidth (buildJoinTree fs))
                                           (wdWidth wd)
             assertEqual (nm ++ ": the order covers every class")
                         (sort (allClasses g)) (sort (wdOrder wd))
        | (nm, g) <- nets ])

  , ("policy/a-partial-order-is-completed", do
      -- A GivenOrder that omits classes is completed rather than refused, and
      -- one that names absent classes drops them.  Documented on OrderPolicy,
      -- so it is checked: a policy that quietly dropped a class would leave
      -- its factors unassigned, and a wrong answer is worse than a refusal.
      let g       = netNamed "diamond"
          fs      = factors g
          doms    = map vDomain fs
          classes = domUnions doms
          NodeId hi = maximum classes
          partial = GivenOrder (take 1 (domElems classes) ++ [NodeId (hi + 1000)])
          wd      = widthDecomp partial doms
      assertEqual "every class is ordered" (domElems classes) (sort (wdOrder wd))
      assertBool "the given prefix is respected"
                 (take 1 (wdOrder wd) == take 1 (domElems classes))
      agree 1e-9 "and the answer is unchanged"
            (byOrder MinFill g) (byOrder partial g))

  , ("policy/DECLINING-TO-CONDENSE-IS-A-POLICY", do
      -- The fixpoint route's decomposition, and the whole difference between
      -- two architectures, as one function under a policy.
      --
      -- flatDep is one component holding the model; depDecomp is its strongly
      -- connected components.  Same algorithm, same answer, one policy field
      -- apart -- and the cost between them is a factor of the model's depth,
      -- which architecture/condensation-earns-its-keep measures.
      let g      = netNamed "nested"
          flat   = flatDep (allClasses g)
          scc    = depDecomp (allClasses g) (parentsOf g)

      assertEqual "flatDep is one component" 1 (length (ddComponents flat))
      assertEqual "and it holds every class"
                  (sort (allClasses g))
                  (domElems (domUnions (map membersOf (ddComponents flat))))
      assertBool "the model has more than one component"
                 (length (ddComponents scc) > 1)

      let run dd = Map.toList (mustConverge
                     (runSolverOn (kleeneWithDecomp @(Tab Poss) dd 200)
                                  (asOrdinal g)))
      assertEqual "and both decompositions give the same fixpoint"
                  (run flat) (run scc))
  ]
