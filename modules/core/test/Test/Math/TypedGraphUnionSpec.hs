-- | __'Math.TypedGraph.Union' against toy graphs__, before it is used for
-- anything Spyderisk-shaped.
--
-- Every fixture here is typed over the terminal graph — the "core" level —
-- since that is the level 'union' needs nothing else to exercise: no prior
-- embedding, no domain vocabulary, just two small schemas and a connector.
module Test.Math.TypedGraphUnionSpec (tests) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Quiver (addArrow, addObject, emptyQuiver)
import Math.TypedGraph
import Math.TypedGraph.Union

import Data.Maybe (isJust, isNothing)

import Test.Harness

-- | Build a toy schema, typed over the terminal graph, from a plain
-- node/edge list. Total on any acyclic-multigraph description with no
-- duplicate identifiers.
toy :: [String] -> [(String, String, String)] -> Maybe (SimpleTypedGraph ())
toy nodes edges = do
  q0 <- foldl (\acc n -> acc >>= addObject (NodeId n)) (Just emptyQuiver) nodes
  q1 <- foldl (\acc (e, s, t) -> acc >>= addArrow (EdgeId e) (NodeId s) (NodeId t))
              (Just q0) edges
  mkTypedGraph (fromStrictHom (terminalMor q1)) ()

expect :: String -> Maybe a -> IO a
expect msg = maybe (failWith msg) pure
  where failWith m = assertBool m False >> error "unreachable"

-- | A structural-shaped toy: two nodes, one edge.
structTG :: SimpleTypedGraph ()
Just structTG = toy ["A", "B"] [("ab", "A", "B")]

-- | A causal-shaped toy: two nodes, one edge, disjoint identifiers from
-- 'structTG'.
causalTG :: SimpleTypedGraph ()
Just causalTG = toy ["X", "Y"] [("xy", "X", "Y")]

-- | The one connector both spec tests below glue with: B (structural) to
-- X (causal), mirroring @hasProperty@'s shape at the real core level.
connector :: Connector
connector = Connector (EdgeId "bx") (EdgeId "_") (FromFirst (NodeId "B")) (FromSecond (NodeId "X"))

tests :: [Test]
tests =
  [ ("union/glues-elements-and-the-connector", do
      (uni, _, _) <- expect "union failed" (union structTG causalTG [connector])
      assertEqual "nodes" (Set.fromList (map NodeId ["A","B","X","Y"]))
        (qObjects (tgBase uni))
      assertEqual "edges, including the connector"
        (Map.fromList [ (EdgeId "ab", (NodeId "A", NodeId "B"))
                      , (EdgeId "xy", (NodeId "X", NodeId "Y"))
                      , (EdgeId "bx", (NodeId "B", NodeId "X")) ])
        (qArrows (tgBase uni)))

  , ("union/refuses-overlapping-identifiers", do
      assertBool "a graph does not disjointly union with itself"
        (isNothing (union structTG structTG []))
      -- sanity: the non-overlapping pair from the first test still succeeds
      assertBool "the disjoint pair still unions"
        (isJust (union structTG causalTG [connector])))

  , ("union/refuses-a-connector-with-a-dangling-endpoint", do
      let bad = Connector (EdgeId "bad") (EdgeId "_")
                  (FromFirst (NodeId "NoSuchNode")) (FromSecond (NodeId "X"))
      assertBool "an endpoint outside either graph is refused"
        (isNothing (union structTG causalTG [bad])))

  , ("union/refuses-a-duplicate-connector-identifier", do
      let clash = Connector (EdgeId "ab") (EdgeId "_")  -- "ab" already names structTG's edge
                    (FromFirst (NodeId "A")) (FromSecond (NodeId "X"))
      assertBool "a connector may not reuse an existing edge name"
        (isNothing (union structTG causalTG [clash])))

  , ("union/embeddings-are-the-identity", do
      (_, e1, e2) <- expect "union failed" (union structTG causalTG [connector])
      assertEqual "embed1 renames nothing"
        (Map.fromList [(NodeId "A", NodeId "A"), (NodeId "B", NodeId "B")])
        (Map.fromList [ (n, qhObj e1 n) | n <- Set.toList (qObjects (tgBase structTG)) ])
      assertEqual "embed2 renames nothing"
        (Map.fromList [(NodeId "X", NodeId "X"), (NodeId "Y", NodeId "Y")])
        (Map.fromList [ (n, qhObj e2 n) | n <- Set.toList (qObjects (tgBase causalTG)) ]))

  , ("connectorLaw/narrowing-the-union-back-down-along-embed1-recovers-graph1", do
      (uni, e1, _) <- expect "union failed" (union structTG causalTG [connector])
      -- Narrow the union to exactly the image of embed1: this must be structTG
      -- again, node for node and edge for edge (up to the embedding, which is
      -- the identity here, so exactly).
      let image = Set.map (qhObj e1) (qObjects (tgBase structTG))
          narrowed = getSubgraph (inducedSubgraphOf uni (`Set.member` image) (const True))
      assertEqual "nodes recovered" (qObjects (tgBase structTG)) (qObjects (tgBase narrowed))
      assertEqual "edges recovered" (qArrows (tgBase structTG)) (qArrows (tgBase narrowed)))

  , ("connectorLaw/symmetrically-for-embed2", do
      (uni, _, e2) <- expect "union failed" (union structTG causalTG [connector])
      let image = Set.map (qhObj e2) (qObjects (tgBase causalTG))
          narrowed = getSubgraph (inducedSubgraphOf uni (`Set.member` image) (const True))
      assertEqual "nodes recovered" (qObjects (tgBase causalTG)) (qObjects (tgBase narrowed))
      assertEqual "edges recovered" (qArrows (tgBase causalTG)) (qArrows (tgBase narrowed)))

  , ("widen/retypes-a-graph-one-level-up-along-the-union-s-embedding", do
      (uni, e1, _) <- expect "union failed" (union structTG causalTG [connector])
      -- A toy "domain-level" graph, typed over structTG alone.
      let Just overStruct = do
            q0 <- addObject (NodeId "a1") emptyQuiver
            h  <- mkQuiverHom q0 (tgBase structTG)
                    (fromList [(NodeId "a1", NodeId "A")]) (fromList [])
            mkTypedGraph (fromStrictHom h) structTG :: Maybe (SimpleTypedGraph (SimpleTypedGraph ()))
      widened <- expect "widen failed" (widen e1 uni overStruct)
      assertEqual "the graph's own elements are unchanged"
        (qObjects (tgBase overStruct)) (qObjects (tgBase widened))
      assertEqual "but it is now typed over the union"
        (qObjects (tgBase uni)) (qObjects (tgBase (tgTypeGraph widened))))

  , ("widen/refuses-when-the-embedding-does-not-cover-the-graph-s-own-type", do
      -- e2 embeds causalTG's elements, not structTG's; widening a graph typed
      -- over structTG along e2 must fail rather than silently mistype it.
      (uni, _, e2) <- expect "union failed" (union structTG causalTG [connector])
      let Just overStruct = do
            q0 <- addObject (NodeId "a1") emptyQuiver
            h  <- mkQuiverHom q0 (tgBase structTG)
                    (fromList [(NodeId "a1", NodeId "A")]) (fromList [])
            mkTypedGraph (fromStrictHom h) structTG :: Maybe (SimpleTypedGraph (SimpleTypedGraph ()))
      assertBool "the mismatched embedding is refused"
        (isNothing (widen e2 uni overStruct)))
  ]
