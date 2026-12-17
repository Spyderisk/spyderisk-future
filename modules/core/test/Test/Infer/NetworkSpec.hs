{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The structural layer: ancestry, parent order, and d-separation.
--
-- Nothing here depends on how valuations are represented.
--
-- __What is gone, and why it is worth a note.__  The separator tests went with
-- the separator.  One of them recorded that the default separator was
-- /unsound/ — @lcaSeparator@ returned @[M]@ on a graph where @A@ reached
-- both targets around @M@, so the driver performed an unlicensed pairing —
-- and another that it was non-progressive on the same shape.  Both
-- defects were properties of choosing what to condition on, and a junction
-- tree makes no such choice: the running intersection property discharges the
-- obligation structurally.  The 'separates' tests below survive because
-- d-separation remains a fact about the model worth being able to state.
module Test.Infer.NetworkSpec (tests) where

import qualified Data.Set as Set

import Math.Graph (NodeId, Graph, emptyGraph)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API.Gate
import Test.Build (addNodes, edge)
import Test.Harness

-- A network whose values are irrelevant: only the graph is under test.
type G = Network () ()

net :: Graph -> [NodeId] -> G
net t ns = mkNetwork t [ (n, Input () ()) | n <- ns ]

-- | A -> B, A -> C, D <- B, C.
diamond :: ([NodeId], G)
diamond = (ns, net t ns)
  where
    (ns@[a, b, c, d], t0) = addNodes 4 emptyGraph
    t = edge c d (edge b d (edge a c (edge a b t0)))

-- | @A -> M@, @B -> M@, and @A -> U@, @M -> U@, @A -> V@, @M -> V@.
--
-- The graph on which conditioning on @M@ alone is /not/ enough: @A@ reaches
-- both targets directly, so @U <- A -> V@ stays open.
bypass :: ([NodeId], G)
bypass = (ns, mkNetwork t
  [ (a, Input () ()), (b, Input () ())
  , (m, gate), (u, gate), (v, gate) ])
  where
    (ns@[a, b, m, u, v], t0) = addNodes 5 emptyGraph
    t    = edge m v (edge a v (edge m u (edge a u (edge b m (edge a m t0)))))
    e    = EdgeSpec OneToOne () Existential Positive
    gate = Gated (mkGate () Disjunctive [e, e])

-- | The structural layer of "Spyderisk.Infer.Solver.Network".
--
-- Checks: 'Spyderisk.Infer.Solver.Network.ancestors' and its inclusive form;
-- that 'Spyderisk.Infer.Solver.Network.parentsOf' returns parents __in edge
-- order__, which is the order a gate's edge vector is indexed by; children;
-- and d-separation, including that a conditioned class is separated from
-- everything.
tests :: [Test]
tests =
  [ ("network/ancestors", do
      let ([a, b, c, d], g) = diamond
      assertEqual "of D" (Set.fromList [a, b, c]) (ancestors g d)
      assertEqual "of B" (Set.fromList [a])       (ancestors g b)
      assertEqual "of A" Set.empty                (ancestors g a))

  , ("network/ancestors-inclusive", do
      let ([a, b, _, _], g) = diamond
      assertEqual "of B" (Set.fromList [a, b]) (ancestorsIncl g b))

  , ("network/parents-in-edge-order", do
      let ([_, b, c, d], g) = diamond
      assertEqual "of D" [b, c] (parentsOf g d))

  , ("network/children", do
      let ([a, b, c, d], g) = diamond
      assertEqual "of A" [b, c] (childrenOf g a)
      assertEqual "of D" []     (childrenOf g d))

  , ("network/d-separation-blocks-a-common-cause", do
      -- B and C share A and nothing else, so conditioning on A separates them.
      let ([a, b, c, _], g) = diamond
      assertBool "unconditioned they are dependent" (not (separates g [] [b] [c]))
      assertBool "A separates them"                 (separates g [a] [b] [c]))

  , ("network/d-separation-does-not-block-a-bypass", do
      -- The graph that made the old separator unsound: A reaches U and V
      -- around M, so [M] leaves a path open and [A, M] is needed.
      let ([a, _, m, u, v], g) = bypass
      assertBool "[M] does not separate"  (not (separates g [m] [u] [v]))
      assertBool "[A, M] does"            (separates g [a, m] [u] [v]))

  , ("network/a-conditioned-class-is-separated-from-everything", do
      let ([a, b, _, _], g) = diamond
      assertBool "A given A" (separates g [a] [a] [b]))

  , ("network/inputs-and-gates", do
      let ([a, _, _, _], g) = diamond
      assertBool "everything is an input here" (isInput g a)
      let ([_, _, m, _, _], g') = bypass
      assertBool "M is gated" (not (isInput g' m)))
  ]
