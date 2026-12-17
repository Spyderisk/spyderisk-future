-- | __Iterative join-graph propagation.__  Shenoy--Shafer message passing over
-- a join /graph/ instead of a join tree, swept a fixed number of times.
--
-- @
--   'Math.LocalComputation.Algorithm.JunctionTree'   a TREE, two passes, exact
--   here                                             a GRAPH, n rounds, approximate
-- @
--
-- The algorithm is R. Dechter, K. Kask and R. Mateescu, /Iterative join-graph
-- propagation/, UAI 18, 2002, 128--136,
-- <https://arxiv.org/abs/1301.0564>.
--
-- == What it is for
--
-- A junction tree pays the model's treewidth, and on the reference model that
-- is a bag of \(2^{15}\) or worse.  The escape is to bound the clusters and
-- accept a graph with cycles, which is what
-- 'Math.LocalComputation.Policy.joinGraphDecomp' builds.  __The i-bound
-- interpolates between the two algorithms this library already has__: at 1 it
-- is loopy belief propagation over single variables, at the model's treewidth
-- the decomposition is a tree and enough rounds reproduce
-- 'Math.LocalComputation.Algorithm.JunctionTree.allMarginalsWith' exactly.
-- Both ends are checked, in "Test.Infer.JoinGraphSpec".
--
-- == What it needs of a carrier, and what it does not
--
-- 'Math.ValuationAlgebra.ValuationAlgebra' and nothing else — the same
-- requirement the junction tree makes.  In particular __no order and no
-- idempotence__: this is not the fixpoint family, and it does not iterate to a
-- least fixpoint.  It runs a fixed number of rounds and stops, so a carrier
-- with no lattice — @'Math.LocalComputation.Carrier.Table.Tab' P@, which is
-- most of what a probability model wants — is served by it where
-- "Math.LocalComputation.Algorithm.Kleene" refuses it.
--
-- == The mass drifts, and the readout divides it out
--
-- A cycle means a message can be multiplied into a cluster that already
-- carries it, so the total is not preserved across rounds and __the numbers
-- are not a normalised joint__.  Nothing here corrects that, because a
-- correction would need division and 'Math.ValuationAlgebra' has none — see
-- @semiring\/MIN-HAS-NO-INVERSE@ for why that absence is load-bearing rather
-- than an omission.
--
-- It costs nothing at the readout. Under \((\max, \min)\) the operations are
-- idempotent and there is no drift at all; under \((+, \times)\) the drift is a
-- scalar on each cluster, and every answer is read from one cluster by
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.readAt', whose
-- 'Spyderisk.Likelihood.API.Tabular.readFrame' divides its cluster's total out.
-- What a caller must not do is compare two clusters' unnormalised values, and
-- nothing here does.
--
-- __Round count is the one thing to watch, and more is not better.__
-- Information crosses one edge per round, so the count worth paying for is the
-- graph's diameter; past it the iteration re-multiplies what it already knows,
-- the numbers shrink every round, and eventually a cluster's total underflows
-- to zero and the readout's division answers @NaN@.  On the nested diamond
-- that is __round 35__ at an i-bound of 2 and round 44 at 1;
-- @joingraph\/THE-PROBABILITY-ROUTE-UNDERFLOWS-PAST-A-ROUND-COUNT@ pins both
-- that a sane budget is safe and that the cliff is there.
--
-- The standard remedy — normalising each message as it is built — is not
-- available here, and its absence is structural rather than an omission: it
-- needs a multiplicative inverse, and \((\max, \min)\) has none, which is the
-- same fact that keeps this library on Shenoy--Shafer instead of HUGIN.  An
-- idempotent carrier does not need it, having no drift to correct; a
-- probability carrier does, and pays for it with a bounded round count.
module Math.LocalComputation.Algorithm.JoinGraph
  ( -- * Join graphs
    JoinGraph(..)
  , buildJoinGraphWith
  , graphWidth
    -- * Propagation
  , propagateIter
  , queryAtG
  , allMarginalsIter
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)

import Math.ValuationAlgebra
import Math.LocalComputation.Algorithm.JunctionTree (Bag(..))
import Math.LocalComputation.Policy

-- ---------------------------------------------------------------------------
-- Join graphs

-- | Clusters with their factors, and an adjacency relation that need not be a
-- tree.
--
-- The same 'Bag' the junction tree uses, so the two algorithms disagree about
-- the /shape/ and about nothing else.
data JoinGraph v = JoinGraph
  { jgBags  :: Map Int (Bag v)
  , jgEdges :: [(Int, Int)]
    -- ^ Each edge once, as @(u, v)@ with @u < v@.
  }

-- | The largest cluster's size — 'Math.LocalComputation.Policy.jgdWidth' after
-- the factors have been placed, and the exponent in an exact carrier's cost
-- here exactly as the tree width is there.  \(O(b)\).
graphWidth :: JoinGraph v -> Int
graphWidth g
  | Map.null (jgBags g) = 0
  | otherwise = maximum [ length (bagLabel b) | b <- Map.elems (jgBags g) ]

-- | Place each factor in __the cluster the decomposition built for it__.
--
-- __Not 'Math.LocalComputation.Algorithm.JunctionTree.buildJoinTreeWith' on a
-- graph__, and the difference is the whole correctness of this module.  There,
-- a factor goes to the first clique covering it and any covering clique would
-- do: the running intersection property makes them equivalent.  Here several
-- clusters may cover a factor and they are __not__ equivalent — a factor put
-- anywhere but its own mini-bucket can have its content travel a cycle and
-- come back, and it is then counted twice.  So
-- 'Math.LocalComputation.Policy.jgdAssign' is read rather than recomputed.
--
-- The fallback is for a caller who supplied a decomposition of other factors,
-- whose assignment cannot be trusted to index these: a factor with no entry
-- goes to the first cluster covering it, and to cluster @0@ if none does.
--
-- \(O(f)\) where the assignment applies.
buildJoinGraphWith :: ValuationAlgebra v => JoinGraphDecomp -> [v] -> JoinGraph v
buildJoinGraphWith jgd fs = JoinGraph bags (jgdEdges jgd)
  where
    indexed = zip [0 ..] (jgdClusters jgd)
    assign  = jgdAssign jgd

    covering f = case [ n | (n, c) <- indexed, vDomain f `domSubset` c ] of
                   (n : _) -> n
                   []      -> 0

    bagFor i f
      | i < length assign, let n = assign !! i, n < length (jgdClusters jgd) = n
      | otherwise = covering f

    byBag = Map.fromListWith (flip (++))
              [ (bagFor i f, [f]) | (i, f) <- zip [0 ..] fs ]
    bags  = Map.fromList
      [ (n, Bag c (Map.findWithDefault [] n byBag)) | (n, c) <- indexed ]

-- ---------------------------------------------------------------------------
-- Propagation

neighbours :: JoinGraph v -> Int -> [Int]
neighbours g n =
  [ b | (a, b) <- jgEdges g, a == n ] ++ [ a | (a, b) <- jgEdges g, b == n ]

-- | Every cluster's neighbours at once, in 'neighbours' order.  A round of
-- messages asks for all of them, and the scan above is @O(E)@ per cluster.
adjacencyG :: JoinGraph v -> Map Int [Int]
adjacencyG g = Map.unionWith (++) (from (jgEdges g))
                                  (from [ (b, a) | (a, b) <- jgEdges g ])
  where
    from es = Map.fromListWith (flip (++)) [ (a, [b]) | (a, b) <- es ]

bagAt :: JoinGraph v -> Int -> Bag v
bagAt g n = fromMaybe (error "JoinGraph: no such cluster") (Map.lookup n (jgBags g))

bagValue :: ValuationAlgebra v => Bag v -> Maybe v
bagValue b = case bagFactors b of
  []       -> Nothing
  (f : fs) -> Just (foldl' combine f fs)

combineAllOf :: ValuationAlgebra v => [Maybe v] -> Maybe v
combineAllOf ms = case [ m | Just m <- ms ] of
  [] -> Nothing
  fs -> Just (combineAll fs)

-- | __All messages after @n@ rounds__, both directions on every edge.
--
-- @
--   μ⁰      = nothing
--   μⁿ⁺¹_{v→w} = ( ψ_v ⊗ ⊗_{u ∈ ne(v)∖{w}} μⁿ_{u→v} )^↓(λ(v) ∩ λ(w))
-- @
--
-- __The recursion is on the round and not on the tree__, which is the whole
-- difference from
-- 'Math.LocalComputation.Algorithm.JunctionTree.propagate'.  There a message
-- is defined in terms of the others and the definition is well founded because
-- the graph is a tree, so the map has to be lazy; here each round reads only
-- the round before it, so the map is strict and a cycle is not a deadlock but
-- simply the next round's input.
--
-- The separator is intersected with the domain actually present, for the
-- reason and with the algebra
-- 'Math.LocalComputation.Algorithm.JunctionTree.propagate' gives: a cluster
-- may name a variable none of its factors or messages mention, and projecting
-- onto a domain a value does not have is a crash rather than a wrong answer.
--
-- \(O(n \cdot e)\) combinations for \(n\) rounds and \(e\) edges.
propagateIter :: ValuationAlgebra v => Int -> JoinGraph v -> Map (Int, Int) v
propagateIter rounds g = go (max 0 rounds) Map.empty
  where
    adj = adjacencyG g

    go 0 ms = ms
    go n ms = go (n - 1 :: Int) (round' ms)

    round' ms = Map.fromList
      [ ((v, w), m)
      | (a, b) <- jgEdges g, (v, w) <- [(a, b), (b, a)]
      , Just m <- [message ms v w] ]

    message ms v w = fmap project (combineHere ms v w)
      where
        sep = domMeet (bagLabel (bagAt g v)) (bagLabel (bagAt g w))
        project val = marginalise (domMeet sep (vDomain val)) val

    combineHere ms v w = combineAllOf
      (bagValue (bagAt g v) : [ Map.lookup (u, v) ms
                              | u <- Map.findWithDefault [] v adj, u /= w ])

-- | The valuation at one cluster: its own factors with every incoming message.
--
-- 'Math.LocalComputation.Algorithm.JunctionTree.queryAt' 's counterpart, and
-- __not__ a marginal of the whole combination: on a graph there is no
-- Theorem 4.5, and this is the cluster's belief after the rounds it was given.
queryAtG :: ValuationAlgebra v => JoinGraph v -> Map (Int, Int) v -> Int -> Maybe v
queryAtG g = queryOverG (adjacencyG g) g

-- | 'queryAtG', over an index the caller already has.
queryOverG :: ValuationAlgebra v
           => Map Int [Int] -> JoinGraph v -> Map (Int, Int) v -> Int
           -> Maybe v
queryOverG adj g msgs v = combineAllOf
  (bagValue (bagAt g v)
    : [ Map.lookup (u, v) msgs | u <- Map.findWithDefault [] v adj ])

-- | __Every variable's marginal__, from @n@ rounds over a given
-- decomposition.
--
-- A cluster reports only the variables its own valuation carries, exactly as
-- 'Math.LocalComputation.Algorithm.JunctionTree.allMarginalsWith' does.
--
-- __A variable generally sits in several clusters, and on a graph they need
-- not agree__ — that disagreement /is/ the approximation, and it is why the
-- answer is not a marginal of anything.  The last cluster to mention a
-- variable is the one reported, which is the tree version's convention applied
-- unchanged; no cluster is a better answer than another and choosing between
-- them would be a claim this algorithm cannot support.
allMarginalsIter :: ValuationAlgebra v
                 => Int -> JoinGraphDecomp -> [v] -> Map VarId v
allMarginalsIter rounds jgd fs = Map.fromList
  [ (c, marginalise (domSingleton c) q)
  | (n, b) <- Map.toList (jgBags g)
  , Just q <- [queryOverG adj g msgs n]
  , c <- domElems (bagLabel b `domMeet` vDomain q) ]
  where
    g    = buildJoinGraphWith jgd fs
    adj  = adjacencyG g
    msgs = propagateIter rounds g
