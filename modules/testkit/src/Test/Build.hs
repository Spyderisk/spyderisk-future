-- | Shared graph-building helpers for the inference test modules.
module Test.Build
  ( addNodes
  , edge
  ) where

import Math.Graph (NodeId, Graph, addNode, addEdge)

-- | Add @n@ fresh nodes, returning their ids in order plus the new graph.
addNodes :: Int -> Graph -> ([NodeId], Graph)
addNodes 0 t = ([], t)
addNodes n t = let (nid, t')   = addNode t
                   (rest, t'') = addNodes (n - 1) t'
               in (nid : rest, t'')

-- | Add a directed edge, erroring on failure (test-local convenience).
edge :: NodeId -> NodeId -> Graph -> Graph
edge s d t = case addEdge s d t of
  Just (_, t') -> t'
  Nothing      -> error "Test.Build.edge: addEdge failed"
