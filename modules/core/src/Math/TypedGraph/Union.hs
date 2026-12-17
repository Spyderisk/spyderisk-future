{-# LANGUAGE ScopedTypeVariables #-}

-- | __Gluing two typed graphs together, with an embedding of each part.__
--
-- Two operations, related the way "Math.TypedGraph" already says typing
-- itself is related — /"a graph typed over a type graph that is itself typed
-- over a further graph is, by composing the two morphisms, typed over that
-- further graph too"/:
--
-- @
--   'union'  two typed graphs sharing one target, plus explicit connecting
--            elements  ->  the glued graph, still over that target, and an
--            embedding of each input's own elements into it
--   'widen'  a graph typed over a schema, and an embedding of that schema
--            into a larger one  ->  the same graph, retyped over the larger
--            schema
-- @
--
-- __The two compose across levels.__ Call 'union' on two schemas typed over
-- the terminal graph — two @'SimpleTypedGraph' ()@ values — and its two
-- returned embeddings are exactly what 'widen' needs to retarget graphs one
-- level up, typed over those schemas, onto the schema 'union' just built.
-- Spyderisk uses this twice: once at the core level (gluing a structural and
-- a causal core schema into one, with two connecting edges), and once more,
-- one level up, at the domain level (gluing a domain's structural and causal
-- declarations into one, using the core-level embeddings to retarget each
-- side first). See "Spyderisk.Model.Core" and "Spyderisk.Model.Domain".
--
-- == Why 'union' takes two graphs already sharing a target
--
-- It cannot discover how two /different/ schemas relate — that relationship
-- is exactly what a prior call to 'union', one level down, produces. So
-- 'union' asks for both inputs already typed over the same @t@, and a caller
-- whose two graphs are typed over genuinely different schemas calls 'widen'
-- on each first, using the embeddings that built @t@. This keeps 'union'
-- itself simple: no schema relationship to infer, only elements and
-- connectors to glue.
--
-- == What a connector is
--
-- A fresh edge, with its own identifier and its own type in the shared
-- target, whose two endpoints are each an /existing/ node — one of the first
-- graph's, or the second's. Not a fresh node: nothing this module is built
-- for needs one, and leaving it out is what keeps /connectorLaw/ (below)
-- provable rather than merely plausible. @hasProperty@/@involves@ are core
-- schema's own two connectors; a domain's own @hasProperty@-typed edges are
-- the domain-level ones.
--
-- == Requirements 'union' enforces, returning 'Nothing' otherwise
--
-- [Disjointness] the two graphs' node identifiers and edge identifiers must
--   not overlap, and no connector's identifier may collide with either graph's
--   or with another connector's. Every identifier in this codebase already
--   satisfies this — core kinds are globally unique constants, domain
--   identifiers are namespaced per type — so this is a precondition already
--   true of every actual use, checked rather than assumed.
-- [Conservativity] the two returned embeddings are the identity on each
--   graph's own elements: nothing is renamed. A graph widened along one is
--   the same graph, checkable against a smaller schema than the one it now
--   claims, exactly the way 'cartesianLift' checks a restriction.
-- [The result is validly typed] every element — original or connecting — is
--   checked by 'mkLaxQuiverHom' exactly as it would be building the result by
--   hand: an ill-typed connector, or one landing outside the shared target's
--   own schema, is refused there, not by a separate check here.
--
-- == The law
--
-- [connectorLaw] narrowing the union back down along either embedding's
--   image recovers the graph that went in. Checked in
--   "Test.Math.TypedGraphUnionSpec" against toy graphs, before this module
--   is used for anything Spyderisk-shaped.
--
-- 'widen' has one more obligation beyond 'union': it must be __total__ even
-- when handed the wrong embedding — one built for a different graph, say —
-- because 'Math.FinMap.compose' is not: it crashes rather than fails if a
-- map's image escapes the next map's domain. 'widen' checks that coverage
-- itself and returns 'Nothing', so a caller's mistake is a refusal, not a
-- crash.
module Math.TypedGraph.Union
  ( -- * Connecting elements
    ConnectorEnd(..)
  , Connector(..)
    -- * The two operations
  , union
  , widen
  ) where

import Control.Monad (guard)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Preorder (Preorder, toList, toPreorder, unsafeDAG)
import Math.PQuiver (mkLaxQuiverHom)
import Math.TypedGraph

-- ---------------------------------------------------------------------------
-- Connectors

-- | Which side of a 'union' an existing node belongs to.
data ConnectorEnd = FromFirst NodeId | FromSecond NodeId
  deriving (Eq, Ord, Show)

-- | __A fresh edge joining two existing elements, one from each side of a
-- 'union'.__
--
-- @conType@ is the connector's own type — an edge of the shared target both
-- inputs are typed over — and is checked exactly as any other edge's type is:
-- its declared endpoints in the target must accept what 'conSrc' and
-- 'conTrg' type to.
data Connector = Connector
  { conEdge :: EdgeId
    -- ^ Fresh: must name neither graph's own edge, nor another connector's.
  , conType :: EdgeId
  , conSrc  :: ConnectorEnd
  , conTrg  :: ConnectorEnd
  }
  deriving (Eq, Show)

-- ---------------------------------------------------------------------------
-- union

-- | __Glue two typed graphs, over the same target, with connectors.__
--
-- \(O((n_1 + n_2 + c) \log (n_1 + n_2 + c))\) for \(n_1, n_2\) the two
-- graphs' element counts and \(c\) the connector count: one pass to check
-- disjointness, one to build the combined quiver and typing map, one
-- ('mkLaxQuiverHom') to validate it — each a set or map operation on the
-- combined carrier.
union
  :: forall t. IsTypedGraph t
  => SimpleTypedGraph t
  -> SimpleTypedGraph t
  -> [Connector]
  -> Maybe (SimpleTypedGraph t, Hom, Hom)
union g1 g2 connectors = do
  guard (Set.null (Set.intersection nodes1 nodes2))
  guard (Map.null (Map.intersection edges1 edges2))
  guard (distinct connectorIds)
  guard (Set.null (Set.intersection (Set.fromList connectorIds)
                     (Map.keysSet edges1 `Set.union` Map.keysSet edges2)))
  guard (all endEligible connectors)

  base    <- mkQuiver (Set.union nodes1 nodes2) allArrows
  srcPQ   <- pure (PQuiver base
                     (unionPreorder (pqOrder    src1) (pqOrder    src2))
                     (unionPreorder (pqArrOrder src1) (pqArrOrder src2)))
  objMap  <- pure (fromList (assocOfNodes objMap1 ++ assocOfNodes objMap2))
  arrMap  <- pure (fromList (assocOfEdges arrMap1 ++ assocOfEdges arrMap2
                               ++ [ (conEdge c, conType c) | c <- connectors ]))
  laxH    <- mkLaxQuiverHom srcPQ (lhTrg h1) objMap arrMap
  result  <- mkTypedGraph laxH (fibTgt g1)

  embed1  <- mkQuiverHom (pqBase src1) base (identityMap nodes1) (identityMap (Map.keysSet edges1))
  embed2  <- mkQuiverHom (pqBase src2) base (identityMap nodes2) (identityMap (Map.keysSet edges2))
  pure (result, embed1, embed2)
  where
    h1 = fibMap g1;  h2 = fibMap g2
    src1 = lhSrc h1; src2 = lhSrc h2
    nodes1 = qObjects (pqBase src1); nodes2 = qObjects (pqBase src2)
    edges1 = qArrows  (pqBase src1); edges2 = qArrows  (pqBase src2)
    objMap1 = lhObjMap h1; objMap2 = lhObjMap h2
    arrMap1 = lhArrMap h1; arrMap2 = lhArrMap h2

    connectorIds = map conEdge connectors
    distinct xs  = length xs == Set.size (Set.fromList xs)

    endNode (FromFirst  n) = (n, Set.member n nodes1)
    endNode (FromSecond n) = (n, Set.member n nodes2)
    endEligible c = snd (endNode (conSrc c)) && snd (endNode (conTrg c))

    endpoint (FromFirst  n) = n
    endpoint (FromSecond n) = n

    connectorArrows =
      Map.fromList [ (conEdge c, (endpoint (conSrc c), endpoint (conTrg c)))
                   | c <- connectors ]
    allArrows = Map.union edges1 (Map.union edges2 connectorArrows)

    assocOfNodes :: PlainMap NodeId NodeId -> [(NodeId, NodeId)]
    assocOfNodes m = [ (k, v) | k <- domain m, Just v <- [apply k m] ]

    assocOfEdges :: PlainMap EdgeId EdgeId -> [(EdgeId, EdgeId)]
    assocOfEdges m = [ (k, v) | k <- domain m, Just v <- [apply k m] ]

    identityMap :: Ord a => Set.Set a -> PlainMap a a
    identityMap = fromList . map (\x -> (x, x)) . Set.toList

-- | The union of two preorders on disjoint carriers.  Re-closes the union of
-- both closures — idempotent on an already-closed input — since
-- 'Math.Preorder.Preorder' exposes no constructor to glue two directly.
unionPreorder :: Ord a => Preorder a -> Preorder a -> Preorder a
unionPreorder p q = toPreorder (unsafeDAG (toList p ++ toList q))

-- ---------------------------------------------------------------------------
-- widen

-- | __Retype a graph from a schema onto a larger one it embeds into.__
--
-- The graph's own elements and their own preorder are untouched — widening
-- changes what a graph is checked /against/, not what it contains.  Composes
-- the graph's typing morphism with @embed@ ("typing composes";
-- "Math.TypedGraph" module header), and validates the result exactly as
-- 'mkTypedGraph' always does.
--
-- \(O(n \log n)\) for \(n\) the graph's own element count: one 'compose' each
-- for the object and arrow maps.
widen
  :: forall m s t. (GraphHom m, IsTypedGraph t)
  => Hom              -- ^ how @s@'s elements sit inside @t@'s
  -> t                -- ^ the target to retype against
  -> TypedGraph m s   -- ^ any map representation: 'widen' always answers 'SimpleTypedGraph'
  -> Maybe (SimpleTypedGraph t)
widen embed target g = do
  -- 'compose' (Math.FinMap) is partial: it crashes, rather than failing,
  -- if the first map's image is not covered by the second's domain.  That
  -- is exactly the case of a caller passing the wrong embedding — e.g. one
  -- built for the /other/ side of a 'union' — and this function is meant to
  -- be total, so the coverage 'compose' assumes is checked here first.
  guard (Set.fromList (codomain objMap)
           `Set.isSubsetOf` Set.fromList (domain (qhObjMap embed)))
  guard (Set.fromList (codomain arrMap)
           `Set.isSubsetOf` Set.fromList (domain (qhArrMap embed)))
  laxH <- mkLaxQuiverHom
            (lhSrc h)
            (PQuiver (tgBase target) (tgPreorder target) (tgArrPreorder target))
            (compose objMap (qhObjMap embed))
            (compose arrMap (qhArrMap embed))
  mkTypedGraph laxH target
  where
    h = fibMap g
    -- @g@'s own map representation may be 'FiberMap' (a 'FiberedTypedGraph',
    -- as every 'Spyderisk.Model.System' model is) or 'PlainMap'; 'compose'
    -- needs both sides at the same representation, and 'embed' — built by
    -- 'union' — is always 'PlainMap', so @g@'s side is brought to that rather
    -- than the reverse: widening is rare compared to the fiber queries
    -- rewriting performs on the *result*, which a caller re-fibers with
    -- 'Math.TypedGraph.toFiberedTypedGraph' if it needs to.
    objMap = asPlain (lhObjMap h)
    arrMap = asPlain (lhArrMap h)
