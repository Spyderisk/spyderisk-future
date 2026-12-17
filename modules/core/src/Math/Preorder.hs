-- | __A preorder as its reflexive-transitive closure, and the DAG that
-- generates it.__  A 'DAG' records only the immediate @child ≤ parent@
-- edges — its Hasse diagram — and a 'Preorder' is the same relation closed
-- under reflexivity and transitivity, so that @child ≤ parent@ is a single
-- lookup rather than a graph search.  'toPreorder' computes the closure from
-- the generating 'DAG'.
--
-- == Complexity
--
-- Let \(n\) be the number of names and \(e\) the number of @IS-A@ edges.
--
-- @
--   leq, descendants, isLeaf, parents      O(log n)
--   mkDAG, toPreorder                      O(n (n + e) log n)
--   toList                                 O(c), c the size of the closure
-- @
--
-- The quadratic factor is one graph traversal per node: 'toPreorder' walks
-- the ancestors of every node, and each walk visits an edge at most once and
-- pays @log n@ per @Set@ operation.  'mkDAG' pays the same for cycle
-- detection, which asks the same reachability question from every node.  Both
-- run once when the structure is built, not on every query.
--
-- __Remark.__ This is the subtyping order used for both node types and arrow
-- types; see "Math.PQuiver".  'DAG' is what a domain declares — the
-- immediate @child IS-A parent@ edges — and 'Preorder' is what matching
-- reads, computed once when a domain is assembled.
module Math.Preorder
  ( -- * Preorder (transitive closure)
    Preorder
  , trivialPreorder
  , leq
  , isLeaf
  , descendants
    -- * DAG (generating relation / Hasse diagram)
  , DAG
  , mkDAG
  , unsafeDAG
  , parents
  , toPreorder
    -- * Convenience
  , fromParentMap
  , restrictPreorder
  , toList
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

-- ---------------------------------------------------------------------------
-- Preorder

-- | A preorder on @a@, stored as its reflexive-transitive closure.
-- @Map.lookup p m@ gives the set of all strict descendants of @p@
-- (i.e. all @c@ with @c < p@, transitively).
-- Reflexivity is handled by the @c == p@ case in 'leq'.
newtype Preorder a = Preorder (Map a (Set a))
  deriving (Eq, Show)

-- | The equality preorder: @c ≤ p@ iff @c == p@.
trivialPreorder :: Preorder a
trivialPreorder = Preorder Map.empty

-- | @leq order child parent@ — is @child ≤ parent@ in @order@?
leq :: Ord a => Preorder a -> a -> a -> Bool
leq (Preorder m) c p = c == p || maybe False (Set.member c) (Map.lookup p m)

-- | A node is a leaf in the preorder iff it has no strict descendants.
isLeaf :: Ord a => Preorder a -> a -> Bool
isLeaf (Preorder m) n = maybe True Set.null (Map.lookup n m)

-- | All strict descendants of a node (empty if node is a leaf or absent).
descendants :: Ord a => Preorder a -> a -> Set a
descendants (Preorder m) n = Map.findWithDefault Set.empty n m

-- ---------------------------------------------------------------------------
-- DAG

-- | A directed acyclic graph: the Hasse diagram (generating relation) of a
-- partial order.  Each entry @(child, parents)@ records the direct supertypes
-- of @child@.  Constructed via 'mkDAG' (which validates acyclicity) or
-- 'unsafeDAG' (which trusts the caller).
--
-- 'toPreorder' computes the reflexive-transitive closure, giving the
-- corresponding 'Preorder'.
newtype DAG a = DAG { dagParents :: Map a (Set a) }
  deriving (Eq, Show)

-- | Smart constructor.  Returns 'Nothing' if the edge list contains a cycle
-- (including self-loops).  Duplicate edges are silently merged.
mkDAG :: Ord a => [(a, a)] -> Maybe (DAG a)
mkDAG edges
  | hasCycle m = Nothing
  | otherwise  = Just (DAG m)
  where
    m = Map.fromListWith Set.union [(c, Set.singleton p) | (c, p) <- edges]

-- | Build a 'DAG' without cycle checking.  Use only when acyclicity is
-- guaranteed by construction (e.g. a hard-coded schema hierarchy).
unsafeDAG :: Ord a => [(a, a)] -> DAG a
unsafeDAG edges = DAG $
  Map.fromListWith Set.union [(c, Set.singleton p) | (c, p) <- edges]

-- | Direct supertypes of a node (@Nothing@-safe: returns empty set if absent).
parents :: Ord a => DAG a -> a -> Set a
parents (DAG m) n = Map.findWithDefault Set.empty n m

-- | Compute the reflexive-transitive closure of a 'DAG': the 'Preorder' it
-- generates.  For each node @c@, every ancestor @a@ of @c@ will have @c@ in
-- its descendant set.
toPreorder :: Ord a => DAG a -> Preorder a
toPreorder (DAG dag) = Preorder $
  Map.fromListWith Set.union
    [ (anc, Set.singleton child)
    | child <- allNodes
    , anc   <- Set.toList (strictAncestors child)
    ]
  where
    allNodes = Set.toList $
      Set.union (Map.keysSet dag) (Set.unions (Map.elems dag))

    strictAncestors c = go Set.empty
        (Set.toList (Map.findWithDefault Set.empty c dag))
      where
        go visited []     = visited
        go visited (x:xs)
          | Set.member x visited = go visited xs
          | otherwise            = go (Set.insert x visited)
              (Set.toList (Map.findWithDefault Set.empty x dag) ++ xs)

-- ---------------------------------------------------------------------------
-- Internal: cycle detection

-- | Returns True iff the parent map contains a directed cycle
-- (a node that can reach itself by following parent edges).
hasCycle :: Ord a => Map a (Set a) -> Bool
hasCycle dag = any selfReachable allNodes
  where
    allNodes = Set.toList $
      Set.union (Map.keysSet dag) (Set.unions (Map.elems dag))

    selfReachable n = Set.member n (reachable n)

    reachable n = go Set.empty
        (Set.toList (Map.findWithDefault Set.empty n dag))
      where
        go visited []     = visited
        go visited (x:xs)
          | Set.member x visited = go visited xs
          | otherwise            = go (Set.insert x visited)
              (Set.toList (Map.findWithDefault Set.empty x dag) ++ xs)

-- ---------------------------------------------------------------------------
-- Convenience

-- | All strict @(child, parent)@ pairs in the preorder (transitive closure).
-- Returns an empty list for the trivial preorder.
toList :: Preorder a -> [(a, a)]
toList (Preorder m) = [ (c, p) | (p, cs) <- Map.toList m, c <- Set.toList cs ]

-- | Build a 'Preorder' from a forest encoded as an immediate-parent map
-- (@child → parent@, one parent per child).
-- Kept for backward compatibility; prefer 'mkDAG' + 'toPreorder'.
fromParentMap :: Ord a => Map a a -> Preorder a
fromParentMap = toPreorder . DAG . Map.map Set.singleton

-- | Restrict a 'Preorder' to a subset of nodes.
-- Ancestor/descendant pairs where either endpoint is outside @nodes@ are dropped.
restrictPreorder :: Ord a => Set a -> Preorder a -> Preorder a
restrictPreorder nodes (Preorder m) = Preorder $
  Map.filter (not . Set.null)
  $ Map.map (Set.intersection nodes)
  $ Map.filterWithKey (\k _ -> Set.member k nodes) m
