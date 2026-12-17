{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | Condensation: the part that needs no algebra.
--
-- Two properties carry the whole design, and both are checked here rather than
-- assumed:
--
--   * every component appears __after__ everything it depends on, so a forward
--     sweep over the result is well defined;
--   * a single node with a self-loop is a __cycle__, not an acyclic component.
--     Missing that would hand a self-supporting node to the DAG solver, which
--     has no way to notice.
module Test.Infer.CondenseSpec (tests) where

import Math.Graph (emptyGraph)

import Math.ValuationAlgebra (domEmpty, domain, domElems, domSingleton)
import Math.LocalComputation.Algorithm.Condense
import Spyderisk.Infer.Solver.Network (parentsOf, allClasses)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics (ClassId)
import Test.Build (addNodes, edge)
import Test.Harness
import Test.Infer.Models

-- | Is every component's dependency listed before it?
topologicallySound :: (ClassId -> [ClassId]) -> [Component] -> Bool
topologicallySound parents comps = go [] comps
  where
    go _    []       = True
    go seen (c : cs) =
      all (`elem` (seen ++ members c)) (concatMap parents (members c))
        && go (seen ++ members c) cs
    members (AcyclicComp a) = [a]
    members (CyclicComp ms) = domElems ms

-- | 'Math.LocalComputation.Algorithm.Condense.condense'.
--
-- Checks: a DAG condenses to singletons; the result is topologically ordered;
-- cycles and self-loops are found; and a component's interface is what enters
-- it from outside.
tests :: [Test]
tests =
  [ ("condense/a-dag-is-all-singletons", do
      let ([_, _, _, _], g) = diamond 0.3
          cs = condense (allClasses g) (parentsOf g)
      assertEqual "four components" 4 (length cs)
      assertBool  "none cyclic" (not (any isCyclic cs)))

  , ("condense/is-topologically-ordered", do
      let ([_, _, _, _, _, _, _], g) = nestedDiamond 0.3
          cs = condense (allClasses g) (parentsOf g)
      assertBool "parents come first" (topologicallySound (parentsOf g) cs))

  , ("condense/finds-the-cycle", do
      let ([a, b, c], g) = cyclic 0.3
          cs = condense (allClasses g) (parentsOf g)
      assertEqual "two components" 2 (length cs)
      assertEqual "A alone, acyclic" [AcyclicComp a] (filter (not . isCyclic) cs)
      assertEqual "B and C together" [CyclicComp (domain [b, c])] (filter isCyclic cs)
      assertBool "still topologically ordered"
                 (topologicallySound (parentsOf g) cs))

  , ("condense/a-self-loop-is-a-cycle", do
      -- The case Data.Graph reports as AcyclicSCC and we must not believe.
      let ([a], t0) = addNodes 1 emptyGraph
          t         = edge a a t0
          parents n = if n == a then [a] else []
      assertEqual "self-loop" [CyclicComp (domSingleton a)] (condense [a] parents)
      assertEqual "no self-loop" [AcyclicComp a] (condense [a] (const []))
      assertBool "graph is unused here" (t `seq` True))

  , ("condense/interface-is-what-enters-from-outside", do
      let ([a, b, c], g) = cyclic 0.3
          [comp]         = filter isCyclic (condense (allClasses g) (parentsOf g))
      assertEqual "the component" (CyclicComp (domain [b, c])) comp
      assertEqual "A enters it" (domSingleton a) (interfaceOf (parentsOf g) comp))

  , ("condense/interface-of-an-acyclic-node-is-its-parents", do
      let ([a, b, c, d], g) = diamond 0.3
          parents           = parentsOf g
      assertEqual "of D" (domain [b, c]) (interfaceOf parents (AcyclicComp d))
      assertEqual "of A" (domEmpty)     (interfaceOf parents (AcyclicComp a))
      assertEqual "of B" (domSingleton a)    (interfaceOf parents (AcyclicComp b))
      assertEqual "of C" (domSingleton a)    (interfaceOf parents (AcyclicComp c)))
  ]
