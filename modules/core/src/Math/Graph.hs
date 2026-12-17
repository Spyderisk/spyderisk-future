-- | __A directed multigraph, built for traversal.__  Opaque,
-- 'IntMap'-backed identifiers, an auto-incrementing counter, and adjacency
-- kept in insertion order.
--
-- == Two graph types, and which to use
--
-- "Math.Quiver" is /also/ a directed multigraph, and the two are not
-- interchangeable:
--
-- @
--   "Math.Quiver"  caller-chosen ids, homomorphisms, pushouts, subtyping
--   "Math.Graph"   opaque ids, ordered adjacency, IntMap lookups
-- @
--
-- A quiver is an object of a category and carries everything a rewriting
-- engine needs.  This carries nothing but the answer to /which node has which
-- parents, in what order/, and answers it fast.  Neither type is a
-- generalisation of the other; each module names its graph type @Graph@, so a
-- module wanting both must qualify one.
--
-- Build with 'emptyGraph', 'addNode' and 'addEdge'; read with the queries.
--
-- __Parent order is significant.__  A node's incoming edges are returned in
-- the order they were added, and a caller may index its parents by that
-- order.  'addEdge' must therefore preserve it, which is why adjacency is a
-- list rather than a set.
--
-- 'Graph' is an /opaque/ type: its constructor and field accessors are
-- not exported.  Callers build and query a graph exclusively through
-- the functions in this module.
--
-- === Internal structure
--
-- Two fields are the /source of truth/ — the minimal information needed
-- to reconstruct the graph from scratch:
--
-- *  @_edges   :: IntMap (Int, Int)@  —  EdgeId → (src NodeId, tgt NodeId)
-- *  @_parents :: IntMap [Int]@       —  NodeId → [EdgeId] in insertion order
--
-- Four fields are /cached indices/, each derivable from the two above:
--
-- *  @_children :: IntMap [Int]@    —  NodeId → [EdgeId]  (forward traversal)
-- *  @_edgeSet  :: Set (Int, Int)@  —  (src, tgt) for O(log n) duplicate check
-- *  @_nextNode :: Int@             —  next free NodeId counter
-- *  @_nextEdge :: Int@             —  next free EdgeId counter
--
-- All four caches are maintained in lock-step by 'addNode' and 'addEdge';
-- they are never exposed to callers.
module Math.Graph
  ( -- * Identifiers
    NodeId(..)
  , EdgeId(..)
    -- * Graph (opaque)
  , Graph
  , emptyGraph
  , addNode
  , addEdge
    -- * Queries
  , parentEdgesOf
  , childEdgesOf
  , srcOf
  , tgtOf
  , allNodeIds
  , allEdgeIds
  ) where

import Control.Monad (guard)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.Set (Set)
import qualified Data.Set as Set

-- ---------------------------------------------------------------------------
-- Identifiers

-- | Opaque node identifier.  Internally an 'Int' for 'IntMap' efficiency.
newtype NodeId = NodeId { unNodeId :: Int }
  deriving (Eq, Ord, Show)

-- | Opaque edge identifier.  Internally an 'Int'; see 'NodeId'.
newtype EdgeId = EdgeId { unEdgeId :: Int }
  deriving (Eq, Ord, Show)

-- ---------------------------------------------------------------------------
-- Graph (constructor not exported)

-- | A directed multigraph.  Opaque: build with 'emptyGraph', 'addNode' and
-- 'addEdge', and read with the queries below.
--
-- Of the six fields, two are the source of truth — the edge table and the
-- parent adjacency — and four are indices derived from them, maintained in
-- lock-step by 'addEdge'.
data Graph = Graph
  { -- source of truth
    _edges    :: IntMap (Int, Int)  -- EdgeId → (src, tgt)
  , _parents  :: IntMap [Int]       -- NodeId → [EdgeId] insertion order
    -- cached indices
  , _children :: IntMap [Int]       -- NodeId → [EdgeId]
  , _edgeSet  :: Set  (Int, Int)    -- (src, tgt) pairs
  , _nextNode :: Int
  , _nextEdge :: Int
  } deriving (Eq, Show)

-- ---------------------------------------------------------------------------
-- Construction

-- | The empty graph: no nodes, no edges.
emptyGraph :: Graph
emptyGraph = Graph
  { _edges    = IntMap.empty
  , _parents  = IntMap.empty
  , _children = IntMap.empty
  , _edgeSet  = Set.empty
  , _nextNode = 0
  , _nextEdge = 0
  }

-- | Add a fresh node.  The 'NodeId' is assigned automatically.
addNode :: Graph -> (NodeId, Graph)
addNode t =
  let nid = _nextNode t
  in  ( NodeId nid
      , t { _parents  = IntMap.insert nid [] (_parents  t)
          , _children = IntMap.insert nid [] (_children t)
          , _nextNode = nid + 1
          }
      )

-- | Add a directed edge from @src@ to @tgt@.
-- Returns 'Nothing' if either node is absent or the edge already exists.
--
-- The edge is /appended/ to @tgt@'s parent list, preserving insertion order.
-- Every consumer that indexes a node's parents positionally relies on that
-- order, so a node's parents must be added in the intended order.
addEdge :: NodeId -> NodeId -> Graph -> Maybe (EdgeId, Graph)
addEdge (NodeId s) (NodeId tgt) t = do
  guard (IntMap.member s   (_parents t))
  guard (IntMap.member tgt (_parents t))
  guard (not (Set.member (s, tgt) (_edgeSet t)))
  let eid = _nextEdge t
  Just . (EdgeId eid ,) $ t
    { _edges    = IntMap.insert eid (s, tgt)        (_edges    t)
    , _parents  = IntMap.adjust (++ [eid])  tgt     (_parents  t)
    , _children = IntMap.adjust  (eid :)    s       (_children t)
    , _edgeSet  = Set.insert (s, tgt)               (_edgeSet  t)
    , _nextEdge = eid + 1
    }

-- ---------------------------------------------------------------------------
-- Queries

-- | Incoming edge IDs of a node in insertion order.  This order is the
-- canonical positional order of the node's parents.
parentEdgesOf :: NodeId -> Graph -> [EdgeId]
parentEdgesOf (NodeId n) t =
  map EdgeId (IntMap.findWithDefault [] n (_parents t))

-- | Outgoing edge IDs of a node (order not significant).
childEdgesOf :: NodeId -> Graph -> [EdgeId]
childEdgesOf (NodeId n) t =
  map EdgeId (IntMap.findWithDefault [] n (_children t))

-- | Source node of an edge.
srcOf :: EdgeId -> Graph -> Maybe NodeId
srcOf (EdgeId e) t = NodeId . fst <$> IntMap.lookup e (_edges t)

-- | Target node of an edge.
tgtOf :: EdgeId -> Graph -> Maybe NodeId
tgtOf (EdgeId e) t = NodeId . snd <$> IntMap.lookup e (_edges t)

-- | All node IDs in the graph (arbitrary order).
allNodeIds :: Graph -> [NodeId]
allNodeIds t = map NodeId (IntMap.keys (_parents t))

-- | All edge IDs in the graph (arbitrary order).
allEdgeIds :: Graph -> [EdgeId]
allEdgeIds t = map EdgeId (IntMap.keys (_edges t))
