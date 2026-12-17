-- | __Model generators, parametric in size.__
--
-- Standard graph shapes built on the fly at whatever @n@ is asked for, so that
-- cost can be watched as a /curve/ rather than sampled at one point.  Each is
-- chosen to isolate one thing that could drive the cost:
--
-- @
--   chain n        n classes, treewidth 1     size alone
--   diamonds k     3k+1 classes, treewidth 2  size at constant treewidth
--   ring n         n classes, one cycle       unrolling
--   binTree d      2^d-1 classes              branching, arity 2
--   layered l w    l*w classes, treewidth w   TREEWIDTH
--   fanIn k        k+1 classes, arity k       gate arity
--   population n   2 classes, frame n+1       FRAME SIZE
-- @
--
-- The last three are the ones that should grow badly, and knowing /which/ of
-- them a slowdown follows is the whole point of having them separately: a cost
-- that tracks @layered@ is the algorithm working as designed, and a cost that
-- tracks @chain@ is a data structure that should be replaced.
--
-- Everything here is population 1 and probability-valued unless the name says
-- otherwise, so the shapes stay comparable.
module Test.Infer.Shapes
  ( ProbNet
  , chain
  , diamonds
  , ring
  , binTree
  , layered
  , fanIn
  , population
  , populationChain
  , shapeSize
  ) where

import Math.Graph (NodeId, Graph, emptyGraph)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API.Gate
import Test.Build (addNodes, edge)

-- | The network type every shape here produces: probability values, and
-- populations as @Int@ counts.
type ProbNet = Network Double Int

posEdge :: EdgeSpec Int
posEdge = EdgeSpec OneToOne 1 Existential Positive

-- | A disjunctive gate of the given arity.
orOf :: Int -> NodeSpec Double Int
orOf k = Gated (mkGate 1 Disjunctive (replicate k posEdge))

-- | A conjunctive gate of the given arity.
andOf :: Int -> NodeSpec Double Int
andOf k = Gated (mkGate 1 Conjunctive (replicate k posEdge))

root :: NodeSpec Double Int
root = Input 1 0.5

-- | How many classes a network has — for labelling a benchmark row.
shapeSize :: ProbNet -> Int
shapeSize = length . allClasses

-- | Wire a list of (parent, child) pairs, in order.
wire :: [(NodeId, NodeId)] -> Graph -> Graph
wire es t0 = foldl (\t (p, c) -> edge p c t) t0 es

-- ---------------------------------------------------------------------------

-- | @A₀ → A₁ → … → Aₙ₋₁@.  Treewidth 1, so any growth beyond linear is
-- bookkeeping rather than inference.
chain :: Int -> ProbNet
chain n = mkNetwork (wire (zip ns (drop 1 ns)) t0)
                    (zip ns (root : repeat (orOf 1)))
  where (ns, t0) = addNodes (max 1 n) emptyGraph

-- | @k@ stacked diamonds.  Treewidth stays 2 however large @k@ is, so this
-- separates \"cost follows the size\" from \"cost follows the graph\".
diamonds :: Int -> ProbNet
diamonds k = mkNetwork (wire es t0) specs
  where
    (ns, t0) = addNodes (3 * k + 1) emptyGraph
    at i     = ns !! i
    lvl i    = (at (3*i), at (3*i+1), at (3*i+2), at (3*i+3))
    es       = concat [ [(a, b), (a, c), (b, d), (c, d)]
                      | i <- [0 .. k - 1], let (a, b, c, d) = lvl i ]
    specs    = (at 0, root)
                 : concat [ [(b, orOf 1), (c, orOf 1), (d, andOf 2)]
                          | i <- [0 .. k - 1], let (_, b, c, d) = lvl i ]

-- | One exogenous class feeding a ring of @n@: @E → A₀ → A₁ → … → A₀@.
--
-- The shape "Spyderisk.Infer.Solver.Unroll" exists for, and the one where the
-- feedback-vertex search and the unrolling itself are on the critical path.
ring :: Int -> ProbNet
ring n = mkNetwork (wire ((e, r0) : cyc) t0) specs
  where
    m         = max 2 n
    (ns, t0)  = addNodes (m + 1) emptyGraph
    e         = ns !! 0
    rs        = drop 1 ns
    r0        = rs !! 0
    cyc       = zip rs (drop 1 rs) ++ [(rs !! (m - 1), r0)]
    specs     = (e, root)
                  : (r0, orOf 2)                      -- from E and from the ring
                  : [ (r, orOf 1) | r <- drop 1 rs ]

-- | A complete binary in-tree of depth @d@: @2^d − 1@ classes, each internal
-- node a conjunction of its two children.  Leaves are exogenous.
binTree :: Int -> ProbNet
binTree d = mkNetwork (wire es t0) specs
  where
    n        = 2 ^ max 1 d - 1
    (ns, t0) = addNodes n emptyGraph
    at i     = ns !! i
    kids i   = [ 2*i + 1, 2*i + 2 ]
    internal = [ i | i <- [0 .. n - 1], all (< n) (kids i) ]
    es       = [ (at c, at i) | i <- internal, c <- kids i ]
    specs    = [ (at i, if i `elem` internal then andOf 2 else root)
               | i <- [0 .. n - 1] ]

-- | @l@ layers of @w@ classes, every class parented by the whole previous
-- layer.  __Treewidth grows with @w@__, so this is the shape whose cost is
-- /supposed/ to grow exponentially — the control against which the others are
-- read.
layered :: Int -> Int -> ProbNet
layered l w = mkNetwork (wire es t0) specs
  where
    ls       = max 1 l
    ws       = max 1 w
    (ns, t0) = addNodes (ls * ws) emptyGraph
    layer i  = take ws (drop (i * ws) ns)
    es       = [ (p, c) | i <- [1 .. ls - 1], p <- layer (i - 1), c <- layer i ]
    specs    = [ (c, root)     | c <- layer 0 ]
                 ++ [ (c, orOf ws) | i <- [1 .. ls - 1], c <- layer i ]

-- | One class with @k@ parents.  Isolates __gate arity__, which costs
-- @2^(k+1)@ in a dense carrier however small the model is.
fanIn :: Int -> ProbNet
fanIn k = mkNetwork (wire [ (p, c) | p <- ps ] t0) specs
  where
    n         = max 1 k + 1
    (ns, t0)  = addNodes n emptyGraph
    ps        = take (n - 1) ns
    c         = ns !! (n - 1)
    specs     = [ (p, root) | p <- ps ] ++ [ (c, andOf (length ps)) ]

-- | One class of population @n@ feeding a unit.  Isolates __frame
-- size__: the class holds a count in @{0..n}@, so its frame is @n+1@ wide
-- where every other shape here is 2.
population :: Int -> ProbNet
population n = mkNetwork (wire [(a, b)] t0)
  [ (a, Input n 0.3)
  , (b, Gated (mkGate 1 Disjunctive [EdgeSpec AnyAny n Existential Positive])) ]
  where
    (ns, t0) = addNodes 2 emptyGraph
    a        = ns !! 0
    b        = ns !! 1

-- | __A chain of five classes whose populations all scale with @n@__, and
-- differ from one another.
--
-- 'population' above varies one class's frame with everything around it a
-- singleton, so it isolates frame size and says nothing about what happens
-- when populations meet.  This one grows @n, 2n, n, 3n, n@ down a chain, so
-- every edge relates two /different/ populations and the arity arithmetic —
-- @ManyToOne@'s tiling, @fanIn@, @fanOut@ — is exercised at every step.
--
-- __Why the populations differ.__  A model where every class shares one
-- population cannot distinguish a correct arity rule from one that ignores
-- its arguments, because @share ar n n@ is the same for several rules.  The
-- The populations here therefore differ from one another.
--
-- Cost is \(\prod_c (\text{pop}_c + 1)\) per bag, so this grows fast: at
-- @n = 4@ the five frames are 5, 9, 5, 13, 5.
populationChain :: Int -> ProbNet
populationChain n = case (ns, pops) of
  (root : rest, p0 : ps) -> mkNetwork (wire (zip ns (drop 1 ns)) t0)
    ( (root, Input p0 0.3)
    : [ (c, Gated (mkGate pc Disjunctive
                     [EdgeSpec ManyToOne pp Existential Positive]))
      | (c, pp, pc) <- zip3 rest (p0 : ps) ps ] )
  _ -> error "Test.Infer.Shapes.populationChain: impossible"
  where
    (ns, t0) = addNodes 5 emptyGraph
    pops     = [ max 1 (k * n) | k <- [1, 2, 1, 3, 1] ]
