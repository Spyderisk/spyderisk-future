-- | __The lifted causal network__, and the structural layer over it:
-- everything a solver needs that is a property of the causal model's graph
-- alone, with no mention of how valuations are represented.
--
-- A 'Network' is a "Math.Graph" graph plus, per node, either a prior (an
-- exogenous 'Input') or a gate ('Gated').  Everything else here reads that
-- structure: 'parentsOf', 'childrenOf', 'ancestors', and 'separates'.
--
-- A node is a __class__, which abbreviates a population of exchangeable
-- instances ("Spyderisk.Vocab.Population").  A node's value is therefore a
-- count over that population rather than a single event, and how a parent's
-- count spreads over the child instances follows from each edge's arity
-- ('Spyderisk.Likelihood.Impl.Carrier.driven').  A gate is the logic at one node
-- ("Spyderisk.Likelihood.API.Gate"): a combinator, a quantifier and a polarity per
-- edge.  The graph may contain cycles; "Spyderisk.Infer.Solver.Solve" condenses them.
--
-- Counting over exchangeable instances rather than grounding them is __lifted__
-- inference (D. Poole, /First-order probabilistic inference/, IJCAI 2003,
-- <https://www.ijcai.org/Proceedings/03/Papers/141.pdf>).  "Test.Oracle" is
-- the ground network the lifted answer is checked against.
--
-- __Parent order is the gate's edge order.__  'parentsOf' returns parents in
-- the order the graph recorded the incoming edges, and a gate's list of
-- 'Spyderisk.Likelihood.API.Gate.EdgeSpec's is given in exactly that order.  Nothing
-- re-sorts it.
--
-- __A node's in-degree must equal its gate's arity.__  'mkNetwork' checks this
-- once, for every 'Gated' node, when the network is assembled — so nothing
-- downstream (@'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.gateFactor'@,
-- @'Spyderisk.Infer.Solver.Enumerate.weightOf'@) re-checks it per call.
-- Checked by @solve\/the-arity-bridge-rejects-a-mismatched-gate@ in
-- "Test.Infer.SolveSpec".
--
-- 'separates' decides d-separation.  No algorithm here depends on it — the
-- junction tree discharges the same obligation structurally, through the
-- running intersection property — but it is a fact about the model worth
-- being able to state and test.  Checked in "Test.Infer.NetworkSpec".
module Spyderisk.Infer.Solver.Network
  ( -- * Networks
    NodeSpec(..)
  , Network(..)
  , mkNetwork
  , specOf
  , allClasses
  , parentsOf
  , childrenOf
  , isInput
    -- * Ancestry
  , ancestors
  , ancestorsIncl
    -- * Topological order
  , topologicalOrder
    -- * d-separation
  , separates
  ) where

import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.List (foldl')
import Data.Maybe (mapMaybe)

import Math.Graph (NodeId(..), Graph, parentEdgesOf, srcOf, allNodeIds)
import Math.LocalComputation.Algorithm.Condense (Component(..), condense)
import Spyderisk.Likelihood.API.Gate (Index, Gate, gateArity)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics

-- ---------------------------------------------------------------------------
-- Networks

-- | What a node is: an exogenous input carrying a prior, or an endogenous node
-- carrying a gate.
-- | A node's specification.
--
-- @Input@ carries the population as well as the prior, because a prior over a
-- /count/ frame is a binomial and needs to know how many instances there are.
-- A gate carries its populations already, on itself and on its edges.
data NodeSpec val pop
  = Input pop val
    -- ^ Exogenous: the class's population, and the per-instance prior.
  | Gated (Gate pop)
    -- ^ Endogenous: computed from its parents by the gate.
  deriving (Show)

-- | The graph plus each node's specification.
data Network val pop = Network
  { netTopology :: Graph
    -- ^ Which classes exist and which edges join them.
  , netNodes    :: IntMap (NodeSpec val pop)
    -- ^ What each class is, keyed by node identifier.
  }

-- | Assemble a network from a graph and a specification per class, checking
-- that every 'Gated' node's in-degree matches its gate's arity.
-- \(O(n \log n)\).  A class absent from the list has no specification, and
-- 'specOf' will error on it.
--
-- __The one place the check is made.__  Past this, every consumer —
-- @'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.gateFactor'@,
-- @'Spyderisk.Infer.Solver.Enumerate.weightOf'@ — may assume @length
-- (parentsOf net a) == gateArity g@ for every @('Gated' g)@ node @a@, and
-- none of them re-checks it.  Checked by
-- @solve\/the-arity-bridge-rejects-a-mismatched-gate@ in "Test.Infer.SolveSpec".
mkNetwork :: Graph -> [(ClassId, NodeSpec val pop)] -> Network val pop
mkNetwork topo ns = foldl' checkArity () (allClasses net) `seq` net
  where
    net = Network topo (IntMap.fromList [ (n, v) | (NodeId n, v) <- ns ])

    checkArity () c = case specOf net c of
      Gated g
        | d /= gateArity g -> error $
            "Spyderisk.Infer.Solver.Network.mkNetwork: class " ++ show c
              ++ " has " ++ show d ++ " parent(s) but its gate has "
              ++ show (gateArity g) ++ " edge(s)"
        | otherwise -> ()
        where d = length (parentsOf net c)
      Input _ _ -> ()

-- | A class's specification.  \(O(\log n)\).  Errors rather than returning
-- 'Maybe': a class in the graph with no specification is a construction
-- bug, and every caller is downstream of 'Spyderisk.Infer.Solver.Translate.toNetwork',
-- which supplies one for every node.
specOf :: Network val pop -> ClassId -> NodeSpec val pop
specOf net (NodeId n) =
  case IntMap.lookup n (netNodes net) of
    Just v  -> v
    Nothing -> error ("Spyderisk.Infer.Solver.Network: no spec for node " ++ show n)

-- | Every class in the network, in node order.
allClasses :: Network val pop -> Index
allClasses = allNodeIds . netTopology

-- | Parents of a node, in the order the gate's
-- 'Spyderisk.Likelihood.API.Gate.EdgeSpec's are given.  \(O(d \log n)\).
parentsOf :: Network val pop -> ClassId -> Index
parentsOf net n = mapMaybe (`srcOf` netTopology net) (parentEdgesOf n (netTopology net))

-- | Children of a node.  \(O(n \cdot d)\) for \(n\) classes of in-degree
-- \(d\): the reverse edges are not indexed, so this scans every node's
-- parents.
childrenOf :: Network val pop -> ClassId -> Index
childrenOf net n =
  [ c | c <- allNodeIds (netTopology net), n `elem` parentsOf net c ]

-- | Is this class exogenous — carrying a prior rather than a gate?
-- \(O(\log n)\).
isInput :: Network val pop -> ClassId -> Bool
isInput net n = case specOf net n of
  Input _ _ -> True
  Gated _   -> False

-- ---------------------------------------------------------------------------
-- Ancestry

-- | Proper ancestors of a node: every class from which a directed path
-- reaches it.  \(O(e \log n)\) — a breadth-first sweep that inserts each
-- reachable node into a 'Set' once and follows each edge at most once.
ancestors :: Network val pop -> ClassId -> Set ClassId
ancestors net start = go (Set.fromList (parentsOf net start)) Set.empty
  where
    go frontier seen
      | Set.null frontier = seen
      | otherwise =
          let n       = Set.findMin frontier
              rest    = Set.delete n frontier
              seen'   = Set.insert n seen
              newOnes = [ p | p <- parentsOf net n, not (Set.member p seen') ]
          in  go (foldr Set.insert rest newOnes) seen'

-- | 'ancestors' together with the node itself.
ancestorsIncl :: Network val pop -> ClassId -> Set ClassId
ancestorsIncl net n = Set.insert n (ancestors net n)

-- ---------------------------------------------------------------------------
-- Topological order

-- | Every class, parents before children — the order a forward sweep
-- follows, and 'Math.LocalComputation.Policy.OrderPolicy'\'s
-- 'Math.LocalComputation.Policy.GivenOrder' turns it into an elimination
-- order for "Math.LocalComputation.Algorithm.JunctionTree" or
-- "Math.LocalComputation.Algorithm.Eliminate".
--
-- Defined only on an acyclic network: errors if 'condense' finds a genuine
-- cycle, which every caller here avoids by calling this on the network
-- 'Spyderisk.Infer.Solver.Unroll.unroll' has already produced.
-- \(O(e \log n)\), the cost of 'condense'.
topologicalOrder :: Network val pop -> Index
topologicalOrder net =
  [ case c of
      AcyclicComp a -> a
      CyclicComp  _ -> error
        "Spyderisk.Infer.Solver.Network.topologicalOrder: the network has a \
        \cycle.  Call this on an unrolled network."
  | c <- condense (allClasses net) (parentsOf net) ]

-- ---------------------------------------------------------------------------
-- d-separation

-- | Does @cond@ render every class of @as@ independent of every class of @bs@?
--
-- Computed by the standard moralised-ancestral-graph construction (J. Pearl,
-- /Probabilistic Reasoning in Intelligent Systems: Networks of Plausible
-- Inference/, Morgan Kaufmann 1988, §3.3,
-- <https://archive.org/details/probabilisticrea00pear>; S. Lauritzen et al.,
-- /Independence properties of directed Markov
-- fields/, Networks 20(5), 1990,
-- <https://doi.org/10.1002/net.3230200503>):
--
--   1. restrict the graph to the ancestral closure of everything involved;
--   2. moralise --- marry the parents of each remaining node;
--   3. drop directions, delete @cond@;
--   4. separated iff no path survives.
--
-- Classes already in @cond@ are known, so they are separated from everything.
separates :: Network val pop -> Index -> Index -> Index -> Bool
separates net cond as bs =
  and [ sep a b | a <- as, b <- bs ]
  where
    condS = Set.fromList cond

    sep a b
      | a == b                = False
      | Set.member a condS    = True
      | Set.member b condS    = True
      | otherwise             = not (reaches a b)

    -- 1. the ancestral closure of {a,b} u cond, for this pair
    keepFor a b = Set.unions (map (ancestorsIncl net) (a : b : cond))

    -- 2 & 3.  Undirected adjacency after moralising and deleting cond.
    adjacency a b =
      Map.fromListWith Set.union
        [ (x, Set.singleton y)
        | (x, y) <- edgesOf (keepFor a b) >>= \(p, q) -> [(p, q), (q, p)]
        , not (Set.member x condS), not (Set.member y condS) ]

    edgesOf keep =
      [ (p, n) | n <- Set.toList keep, p <- parentsOf net n, Set.member p keep ]
        ++ marriages keep

    marriages keep =
      [ (p, q)
      | n <- Set.toList keep
      , let ps = [ p | p <- parentsOf net n, Set.member p keep ]
      , (p : rest) <- tails' ps, q <- rest ]

    reaches a b = go (Set.singleton a) [a]
      where
        adj = adjacency a b
        go _    []       = False
        go seen (x : xs)
          | x == b    = True
          | otherwise =
              let ns  = maybe [] Set.toList (Map.lookup x adj)
                  new = [ n | n <- ns, not (Set.member n seen) ]
              in  go (foldr Set.insert seen new) (new ++ xs)

    tails' []         = []
    tails' zs@(_ : r) = zs : tails' r
