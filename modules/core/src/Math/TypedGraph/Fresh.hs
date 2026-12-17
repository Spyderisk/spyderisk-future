-- | __Identifier allocation for rewriting.__  A pushout says which elements a
-- rule adds; this module gives them concrete, unused names.
--
-- 'Fresh' is a state-and-error monad over a counter and the sets of node and
-- edge identifiers already in use.  'initFresh' seeds those sets from the host
-- graph, so a name generated during a rewrite cannot collide with one already
-- there, nor with one generated earlier in the same run.
--
-- == Cost
--
-- 'freshNodeFrom' and 'freshEdgeFrom' derive a name by appending @_k@ to a
-- base and increasing @k@ until it is unused.  The counter is shared and never
-- reset, so a @k@ rejected once is never tried again: across a whole run the
-- number of rejected candidates is bounded by the number of accepted ones, and
-- allocation is amortised \(O(\log n)\) per identifier for the set operations.
module Math.TypedGraph.Fresh
  ( Fresh
  , FreshState
  , initFresh
  , runFresh
  , throwFresh
  , freshNodeFrom
  , freshEdgeFrom
  , normalize
  ) where

import Control.Monad (foldM)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

import Math.Quiver.Internal (Quiver, qObjects, qArrows)
import Math.TypedGraph
  ( TypedGraph, NodeId(..), EdgeId(..), fibMap
  , GraphHom
  , LaxQuiverHom(..)
  , PQuiver(..)
  )

-- ---------------------------------------------------------------------------
-- Fresh monad (opaque)

-- | Allocation of fresh identifiers, threading a 'FreshState' and failing
-- with a message.  Run with 'runFresh'.
newtype Fresh a = Fresh { unFresh :: FreshState -> Either String (a, FreshState) }

-- | The identifiers already spoken for, and the counter that proposes the
-- next candidate.  Built by 'initFresh'; opaque.
data FreshState = FreshState
  { _counter   :: !Int
  , _usedNodes :: !(Set NodeId)
  , _usedEdges :: !(Set EdgeId)
  }

instance Functor Fresh where
  fmap f (Fresh g) = Fresh $ \s -> fmap (\(a, s') -> (f a, s')) (g s)

instance Applicative Fresh where
  pure a = Fresh $ \s -> Right (a, s)
  Fresh f <*> Fresh x = Fresh $ \s -> do
    (g, s')  <- f s
    (a, s'') <- x s'
    return (g a, s'')

instance Monad Fresh where
  return = pure
  Fresh x >>= f = Fresh $ \s -> do
    (a, s') <- x s
    unFresh (f a) s'

-- ---------------------------------------------------------------------------
-- Running

-- | Seed the allocator from a host graph: every identifier the graph already
-- uses is marked as taken.
initFresh :: GraphHom m => TypedGraph m t -> FreshState
initFresh tg =
  let g = pqBase (lhSrc (fibMap tg))
  in FreshState
       { _counter   = 0
       , _usedNodes = qObjects g
       , _usedEdges = Set.fromList (Map.keys (qArrows g))
       }

-- | Run an allocation, discarding the final state.  @Left@ carries the
-- message given to 'throwFresh'.
runFresh :: FreshState -> Fresh a -> Either String a
runFresh st (Fresh f) = fmap fst (f st)

-- | Abandon the allocation with a message.
throwFresh :: String -> Fresh a
throwFresh msg = Fresh $ \_ -> Left msg

-- ---------------------------------------------------------------------------
-- Generating fresh IDs

-- | A node identifier not in use, formed as @base_k@ for the least
-- acceptable @k@ at or above the counter.
freshNodeFrom :: NodeId -> Fresh NodeId
freshNodeFrom (NodeId base) = Fresh $ \st ->
  let go k =
        let c = NodeId (base ++ "_" ++ show k)
        in if Set.member c (_usedNodes st) then go (k + 1) else (c, k + 1)
      (fresh, n') = go (_counter st)
  in Right (fresh, st { _counter = n', _usedNodes = Set.insert fresh (_usedNodes st) })

-- | An edge identifier not in use, formed as for 'freshNodeFrom'.
freshEdgeFrom :: EdgeId -> Fresh EdgeId
freshEdgeFrom (EdgeId base) = Fresh $ \st ->
  let go k =
        let c = EdgeId (base ++ "_" ++ show k)
        in if Set.member c (_usedEdges st) then go (k + 1) else (c, k + 1)
      (fresh, n') = go (_counter st)
  in Right (fresh, st { _counter = n', _usedEdges = Set.insert fresh (_usedEdges st) })

-- ---------------------------------------------------------------------------
-- Normalize an abstract pushout graph to a concrete Graph

-- | Assign concrete identifiers to the elements an abstract pushout __adds__.
--
-- In such a pushout a @Left@ element came from the host and a @Right@ element
-- from the rule's right-hand side.  Host elements keep their own identifiers,
-- so the @Left@ half of the assignment is the identity; the maps returned are
-- keyed by the @Right@ elements alone.
--
-- __Cost.__  \(O(r \log n)\) for a right-hand side of size \(r\) against a
-- host of size \(n\), independent of how much of the host the pushout copied.
-- The caller extends the host's own typing morphism with the new elements, so
-- no rebuilt graph is returned either.
normalize
  :: Quiver (Either NodeId NodeId) (Either EdgeId EdgeId)
  -> Fresh (Map NodeId NodeId, Map EdgeId EdgeId)
normalize q = do
  nodeMap <- foldM addNode Map.empty [ n | Right n <- Set.toList (qObjects q) ]
  edgeMap <- foldM addEdge Map.empty [ e | Right e <- Map.keys  (qArrows  q) ]
  return (nodeMap, edgeMap)
  where
    addNode acc n = do { n' <- freshNodeFrom n; return (Map.insert n n' acc) }
    addEdge acc e = do { e' <- freshEdgeFrom e; return (Map.insert e e' acc) }
