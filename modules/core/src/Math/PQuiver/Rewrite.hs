-- | Concrete match-enumeration algorithm for quiver-typed rewriting.
-- Polymorphic in the object type @o@ and arrow type @a@; never references
-- 'Math.TypedGraph.NodeId' or 'Math.TypedGraph.EdgeId'.  The subtype-aware node
-- matching is controlled by
-- the 'Math.Preorder.Preorder' argument: pass
-- 'Math.Preorder.trivialPreorder' to recover exact-type
-- matching.
module Math.PQuiver.Rewrite
  ( -- * Distinctness constraints
    DistinctConstraints(..)
  , mkDistinctConstraints
  , distinctNeighbours
    -- * Match enumeration
  , findAllMatches
  , findNewMatches
  , findMatchesExtending
  , findAllMatchesByType
  ) where

import Control.Monad (guard)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

import Math.FinMap (FinMap(..), PlainMap, singleton, member, empty)
import Math.Quiver.Internal
  ( Quiver(qObjects, qArrows)
  , QuiverHom(..)
  , qhObj, qhArr
  )
import Math.Preorder (Preorder, leq, descendants)

-- ---------------------------------------------------------------------------
-- Distinctness constraints

-- | Pairwise distinctness requirements on pattern nodes: for each constrained
-- pair the two pattern nodes must map to distinct host nodes.
newtype DistinctConstraints o = DistinctConstraints (Map o (Set o))

-- | Build from a set of unordered pairs; symmetrises automatically.
mkDistinctConstraints :: Ord o => Set (o, o) -> DistinctConstraints o
mkDistinctConstraints pairs = DistinctConstraints $
  Map.fromListWith Set.union
    [ (n, Set.singleton n')
    | (n1, n2) <- Set.toList pairs
    , (n, n') <- [(n1, n2), (n2, n1)] ]

-- | The set of pattern nodes that @n@ must map to host nodes distinct from.
distinctNeighbours :: Ord o => DistinctConstraints o -> o -> Set o
distinctNeighbours (DistinctConstraints m) n = Map.findWithDefault Set.empty n m

-- ---------------------------------------------------------------------------
-- Internal helpers

nodeViolatesDistinct :: Ord o => DistinctConstraints o -> o -> o -> PlainMap o o -> Bool
nodeViolatesDistinct dc n h acc =
  any (\n' -> maybe False (h ==) (apply n' acc))
      (Set.toList (distinctNeighbours dc n))

-- | Core backtracking search: extend partial node/edge assignments to all
-- complete matches.  Seeds are accepted as-is without re-checking.
--
-- Algorithm: edge-first.  We iterate over LHS edges in key order and, for each
-- unassigned pattern edge, look up host edges with the right domain-edge type
-- (O(log n) via the FiberMap stored in @hostTyping@).  Each host-edge
-- candidate pins the assignments of its two endpoint pattern nodes, pruning the
-- search space at every step rather than enumerating nodes independently.
-- Pattern nodes that have no adjacent LHS edges are assigned last by
-- type-only enumeration (the @assignUnmatched@ fallback).
matchesFrom
  :: (Ord o, Ord a, FinMap ml, FinMap mh)
  => Bool                   -- use the incidence index?  See 'findAllMatchesByType'
  -> QuiverHom ml o a       -- lhs typing morphism
  -> DistinctConstraints o
  -> Preorder o             -- type graph ISA preorder, on nodes
  -> Preorder a             -- ... and on arrows
  -> QuiverHom mh o a       -- host typing morphism
  -> PlainMap o o           -- seed node assignments
  -> PlainMap a a           -- seed edge assignments
  -> [QuiverHom PlainMap o a]
matchesFrom useIndex lhsTyping dc order arrOrder hostTyping seedNodes seedEdges =
    searchEdges (Map.toList (qArrows lhsBase)) seedNodes seedEdges
  where
    lhsBase     = qhSrc lhsTyping
    hostBase    = qhSrc hostTyping
    lhsAllNodes = Set.toList (qObjects lhsBase)

    -- Iterate over LHS edges, propagating node assignments from endpoints.
    -- Falls through to assignUnmatched for isolated pattern nodes.
    searchEdges []                      nodeAcc edgeAcc =
      [ QuiverHom lhsBase hostBase finalNodes edgeAcc
      | finalNodes <- assignUnmatched lhsAllNodes nodeAcc ]

    searchEdges ((le, (ls, lt)) : rest) nodeAcc edgeAcc
      | Just he <- apply le edgeAcc = do
          -- Seeded edge: verify endpoints are consistent, then cover them.
          let (hs, ht) = qArrows hostBase Map.! he
          guard (consistent ls hs nodeAcc)
          let nodeAcc1 = extendIfNew ls hs nodeAcc
          guard (consistent lt ht nodeAcc1)
          searchEdges rest (extendIfNew lt ht nodeAcc1) edgeAcc
      | otherwise =
          -- The pattern edge's endpoint types do not vary over the candidates,
          -- so they are read once here rather than once per candidate.
          let tls = qhObj lhsTyping ls
              tlt = qhObj lhsTyping lt
          in do
          he <- candidateEdges le ls lt nodeAcc
          let (hs, ht) = qArrows hostBase Map.! he
          -- __Cheapest guard first.__  Once an endpoint is bound, consistency
          -- rejects a candidate with one lookup and a comparison, where the
          -- type check costs two map reads and a walk up the preorder --- and
          -- it rejects far more of them, since the pattern is connected and
          -- most candidates fail on the endpoint rather than on the type.
          guard (consistent ls hs nodeAcc)
          guard (not (nodeViolatesDistinct dc ls hs nodeAcc))
          let nodeAcc1 = extendIfNew ls hs nodeAcc
          -- nodeAcc1 is used so that ls==lt (self-loop) is handled correctly.
          guard (consistent lt ht nodeAcc1)
          guard (not (nodeViolatesDistinct dc lt ht nodeAcc1))
          -- Subtype-aware node-type check for both endpoints.
          guard (leq order (qhObj hostTyping hs) tls)
          guard (leq order (qhObj hostTyping ht) tlt)
          let nodeAcc2 = extendIfNew lt ht nodeAcc1
          searchEdges rest nodeAcc2 (extend le he edgeAcc)

    -- An arrow type and everything below it.  An arrow subtype is usable
    -- wherever its supertype is, which is what the refinement law guarantees.
    subArrows e = e : Set.toList (descendants arrOrder e)

    -- | __Which host edges could serve this pattern edge.__
    --
    -- When an endpoint is already bound, only the host edges incident to that
    -- node can serve --- so ask for those, rather than asking for every host
    -- edge of the type and rejecting almost all of them.  A seek where the
    -- obvious version scans, and on a connected pattern that is every step
    -- after the first.
    --
    -- 'candidateEdgesByType' is the obvious version, kept as the
    -- specification the indexed one is tested against.
    candidateEdges le ls lt nodeAcc
      | not useIndex = candidateEdgesByType le
      | otherwise = case (apply ls nodeAcc, apply lt nodeAcc) of
        (Just hs, _) -> incident bySrc hs
        (_, Just ht) -> incident byTrg ht
        _            -> candidateEdgesByType le
      where
        incident ix v = concat [ Map.findWithDefault [] (t, v) ix | t <- types ]
        types         = subArrows (qhArr lhsTyping le)

    candidateEdgesByType le =
      concatMap (`preimage` qhArrMap hostTyping) (subArrows (qhArr lhsTyping le))

    -- Host edges keyed by their own domain type and one endpoint.  Built once
    -- per search, and lazily, so a pattern that never binds an endpoint first
    -- never pays for them.
    bySrc = index fst
    byTrg = index snd
    index end = Map.fromListWith (++)
      [ ((qhArr hostTyping he, end st), [he])
      | (he, st) <- Map.toList (qArrows hostBase) ]

    -- Subtype-aware: host nodes whose type is ≤ the pattern node's type.
    candidates n =
      let patType = qhObj lhsTyping n
      in [ h | h <- Set.toList (qObjects hostBase)
             , leq order (qhObj hostTyping h) patType ]

    -- Assign pattern nodes not yet covered by any processed edge.
    assignUnmatched []       acc = [acc]
    assignUnmatched (n : ns) acc
      | member n acc = assignUnmatched ns acc
      | otherwise = do
          h <- candidates n
          guard (not (nodeViolatesDistinct dc n h acc))
          assignUnmatched ns (extend n h acc)

    -- True iff @n@ is either unassigned or already assigned to @h@.
    consistent n h acc = case apply n acc of
      Nothing -> True
      Just h' -> h == h'

    extendIfNew n h acc
      | member n acc = acc
      | otherwise    = extend n h acc

-- ---------------------------------------------------------------------------
-- Public match-finding functions

-- | Find all matches of the LHS in the host.
-- A match is a quiver hom from the LHS base graph to the host base graph.
findAllMatches
  :: (Ord o, Ord a, FinMap ml, FinMap mh)
  => QuiverHom ml o a       -- ^ lhs typing morphism
  -> DistinctConstraints o
  -> Preorder o             -- ^ node ISA preorder (@trivialPreorder@ = exact matching)
  -> Preorder a             -- ^ arrow ISA preorder
  -> QuiverHom mh o a       -- ^ host typing morphism
  -> [QuiverHom PlainMap o a]
findAllMatches lhsTyping dc order arrOrder hostTyping =
  matchesFrom True lhsTyping dc order arrOrder hostTyping empty empty

-- | 'findAllMatches' with the incidence index __disabled__: every candidate
-- host edge is enumerated by domain type and then filtered.
--
-- This is the obvious implementation, and it is kept because it is easier to
-- read than the indexed one and therefore makes a better statement of what
-- matching /means/.  Nothing uses it but the test that the two agree — which
-- is the point: the simple version is the specification, and the fast version
-- has to keep meeting it.
findAllMatchesByType
  :: (Ord o, Ord a, FinMap ml, FinMap mh)
  => QuiverHom ml o a
  -> DistinctConstraints o
  -> Preorder o
  -> Preorder a
  -> QuiverHom mh o a
  -> [QuiverHom PlainMap o a]
findAllMatchesByType lhsTyping dc order arrOrder hostTyping =
  matchesFrom False lhsTyping dc order arrOrder hostTyping empty empty

-- | Find all matches that __extend a partial one__.
--
-- The seeds pin some pattern elements to host elements; the search assigns the
-- rest.  Where 'findNewMatches' anchors on /one/ new element and enumerates
-- which pattern element it could be, this anchors on a whole partial
-- assignment that the caller already knows.
--
-- __Seeds are trusted__ — they are neither type-checked nor distinctness-
-- checked, since they come from an assignment that has already been made.
-- Elements assigned by the search /are/ checked against them.
--
-- Used for amalgamation: a multi-rule's match must agree with the kernel
-- rule's firing on the shared part, and the seed is exactly that agreement.
findMatchesExtending
  :: (Ord o, Ord a, FinMap ml, FinMap mh)
  => QuiverHom ml o a       -- ^ lhs typing morphism
  -> DistinctConstraints o
  -> Preorder o
  -> Preorder a
  -> QuiverHom mh o a       -- ^ host typing morphism
  -> PlainMap o o           -- ^ seed node assignments
  -> PlainMap a a           -- ^ seed edge assignments
  -> [QuiverHom PlainMap o a]
findMatchesExtending = matchesFrom True

-- | Find all matches anchored to the given newly added host elements.
-- Used for incremental match discovery after a rule application.
findNewMatches
  :: (Ord o, Ord a, FinMap ml, FinMap mh)
  => QuiverHom ml o a
  -> DistinctConstraints o
  -> Preorder o
  -> Preorder a
  -> QuiverHom mh o a
  -> Set o                  -- ^ newly added host node IDs
  -> Set a                  -- ^ newly added host edge IDs
  -> [QuiverHom PlainMap o a]
findNewMatches lhsTyping dc order arrOrder hostTyping newNodeIds newEdgeIds =
    dedupMatches (nodeAnchored ++ edgeAnchored)
  where
    hostBase = qhSrc hostTyping
    lhsNodes = Set.toList (qObjects (qhSrc lhsTyping))
    lhsEdges = Map.toList (qArrows  (qhSrc lhsTyping))

    nodeAnchored = do
      hn <- Set.toList newNodeIds
      ln <- lhsNodes
      guard (leq order (qhObj hostTyping hn) (qhObj lhsTyping ln))
      matchesFrom True lhsTyping dc order arrOrder hostTyping (singleton ln hn) empty

    edgeAnchored = do
      he <- Set.toList newEdgeIds
      (le, (ls, lt)) <- lhsEdges
      guard (leq arrOrder (qhArr hostTyping he) (qhArr lhsTyping le))
      let (hs, ht) = qArrows hostBase Map.! he
      guard (not (nodeViolatesDistinct dc lt ht (singleton ls hs)))
      let seedNodes = if lt == ls then singleton ls hs
                                  else extend lt ht (singleton ls hs)
      matchesFrom True lhsTyping dc order arrOrder hostTyping seedNodes (singleton le he)

    -- O(n log n) dedup on the (objMap, arrMap) pair.
    dedupMatches = go Set.empty
      where
        go _    []     = []
        go seen (m:ms)
          | Set.member key seen = go seen ms
          | otherwise           = m : go (Set.insert key seen) ms
          where key = (qhObjMap m, qhArrMap m)
