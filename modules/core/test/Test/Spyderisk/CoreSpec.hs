{-# LANGUAGE DataKinds #-}

-- | __'anchoredCore' as a 'Math.TypedGraph.Union.union'__: that the
-- reconstruction is exactly the nine-node, nine-edge schema the module
-- header states, that each half is exactly what it claims, and that the
-- embeddings 'Spyderisk.Model.Core.union' returns actually witness the
-- halves sitting inside the whole.
module Test.Spyderisk.CoreSpec (tests) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Preorder (leq)
import Math.TypedGraph
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Spyderisk.Model.Core

import Test.Harness

n :: Nid 'Core -> NodeId
n = unNid

e :: Eid 'Core -> EdgeId
e = unEid

tests :: [Test]
tests =
  [ ("core/anchoredCore-has-nine-nodes", do
      assertEqual "node count" 9 (Set.size (qObjects (tgBase anchoredCore)))
      assertEqual "the nine, by name"
        (Set.fromList (map n
           [ assetTypeNode, assetRelationTypeNode, threatNode, controlStrategyNode
           , assetControlNode, assetTWAttributeNode, assetBehaviourNode
           , threatCauseNode, assetPropertyNode ]))
        (qObjects (tgBase anchoredCore)))

  , ("core/anchoredCore-has-nine-edges-with-the-right-endpoints", do
      assertEqual "edge count" 9 (Map.size (qArrows (tgBase anchoredCore)))
      assertEqual "the nine, with endpoints"
        (Map.fromList
           [ (e assetRelationSrcEdge, (n assetRelationTypeNode, n assetTypeNode))
           , (e assetRelationTrgEdge, (n assetRelationTypeNode, n assetTypeNode))
           , (e underminesEdge,  (n assetBehaviourNode,  n assetTWAttributeNode))
           , (e inducesEdge,     (n threatNode,           n assetBehaviourNode))
           , (e triggeredByEdge, (n threatNode,           n controlStrategyNode))
           , (e hasControlEdge,  (n controlStrategyNode,  n assetControlNode))
           , (e causedByEdge,    (n threatNode,           n threatCauseNode))
           , (e hasPropertyEdge, (n assetTypeNode,        n assetPropertyNode))
           , (e involvesEdge,    (n threatNode,           n assetTypeNode))
           ])
        (qArrows (tgBase anchoredCore)))

  , ("core/anchoredCore-carries-the-isa-diamond", do
      assertBool "a behaviour is a threat cause"
        (leq (tgPreorder anchoredCore) (n assetBehaviourNode) (n threatCauseNode))
      assertBool "a behaviour is an asset property"
        (leq (tgPreorder anchoredCore) (n assetBehaviourNode) (n assetPropertyNode))
      assertBool "an asset type is neither"
        (not (leq (tgPreorder anchoredCore) (n assetTypeNode) (n threatCauseNode))))

  , ("core/the-two-halves-partition-it-exactly", do
      let structNodes = qObjects (tgBase (untag structuralCoreModel))
          causalNodes  = qObjects (tgBase (untag causalCoreModel))
      assertEqual "structural: two nodes"
        (Set.fromList (map n [assetTypeNode, assetRelationTypeNode])) structNodes
      assertEqual "causal: the other seven"
        (Set.difference (qObjects (tgBase anchoredCore)) structNodes) causalNodes
      assertBool "disjoint" (Set.null (Set.intersection structNodes causalNodes))
      assertEqual "together, all nine"
        (qObjects (tgBase anchoredCore)) (Set.union structNodes causalNodes))

  , ("core/the-structural-half-has-no-subtyping", do
      assertBool "no structural node is below another"
        (not (leq (tgPreorder (untag structuralCoreModel))
                  (n assetTypeNode) (n assetRelationTypeNode))))

  , ("core/the-embeddings-witness-both-halves-inside-the-whole", do
      let structNodes = qObjects (tgBase (untag structuralCoreModel))
          causalNodes  = qObjects (tgBase (untag causalCoreModel))
      assertEqual "embedStructuralCore is the identity on structural nodes"
        structNodes (Set.map (qhObj embedStructuralCore) structNodes)
      assertEqual "embedCausalCore is the identity on causal nodes"
        causalNodes (Set.map (qhObj embedCausalCore) causalNodes)
      assertEqual "and both land inside anchoredCore"
        (Set.union structNodes causalNodes) (qObjects (tgBase anchoredCore)))
  ]
