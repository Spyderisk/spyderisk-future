-- | __The choices an algorithm exposes, as data.__
--
-- A policy is a /choice/ — an elimination order, a width bound, an iteration
-- budget — and not a property of a type.  It is built here, from the factors'
-- domains alone, and passed at the call site.  Which algorithm accepts which
-- policy is "Math.LocalComputation.Algorithm".
--
-- __No algebra is involved.__  Everything in this module is a graph operation
-- over 'Domain's: nothing here combines or marginalises, so nothing here can
-- change an answer that V1--V5 pin down — see
-- @policy\/THE-ORDER-DOES-NOT-CHANGE-THE-ANSWER@.
--
-- == The two decompositions
--
-- @
--   'WidthDecomp'   elimination order ≅ join tree      bounded by treewidth
--   'DepDecomp'     strongly connected components      bounded by dependency
-- @
--
-- A 'WidthDecomp' is one object with several views — an elimination order, the
-- cliques that order induces, and a tree over those cliques with the running
-- intersection property — so min-fill is computed __once__ and both variable
-- elimination and the junction tree read it, each through the view it wants.
-- A 'DepDecomp' decomposes by strong connectivity, and is what the fixpoint
-- family consumes.  Handing one where the other is wanted is a type error.
--
-- == The knobs
--
-- @
--   'Width'    how wide an intermediate factor may get     mini-bucket
--   'Budget'   how many sweeps a fixpoint may take         Kleene
-- @
--
-- 'Budget' is a safety limit on an iteration that converges, and not an
-- approximation knob.
--
-- 'Width' appears in the policy of the approximate algorithms and nowhere
-- else: an algorithm meant to be exact has no room for one in its
-- 'Math.LocalComputation.Algorithm.Pol'.
module Math.LocalComputation.Policy
  ( -- * Bounded by treewidth
    WidthDecomp(..)
  , wdWidth
  , OrderPolicy(..)
  , widthDecomp
  , orderFor
    -- * Reshaping a tree
  , TreeShape(..)
  , binaryJoinTree
  , shapeTree
  , maxDegree
    -- * Bounded by a width, but not a tree
  , JoinGraphDecomp(..)
  , jgdWidth
  , ConnectPolicy(..)
  , joinGraphDecomp
    -- * Bounded by dependency
  , DepDecomp(..)
  , depDecomp
  , flatDep
    -- * The knobs
  , Width(..)
  , Budget(..)
    -- * Triangulation, which is all a 'WidthDecomp' is
  , moralGraph
  , minFillOrder
  , minFillOrderRescoring
  , cliquesOf
  , maximalOnly
  , overlappingPairs
  , allPairs
  , spanningTree
  ) where

import Data.List (sort, sortOn, tails)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set

import Math.ValuationAlgebra
import Math.LocalComputation.Algorithm.Condense (Component(..), condense)

-- ---------------------------------------------------------------------------
-- Bounded by treewidth

-- | An elimination order, the cliques it induces, and a tree over them.
--
-- The three fields are __one decision seen three ways__, not three decisions:
-- 'wdCliques' is determined by 'wdOrder' and the factors' domains, and
-- 'wdEdges' is determined by 'wdCliques'.  'widthDecomp' is the only sanctioned
-- way to build one, so the consistency holds by construction; a hand-built
-- value with mismatched fields is a caller's bug and nothing checks it.
--
-- Factors do not appear.  A decomposition is a fact about the /shape/ of a
-- model, so it can be computed once and reused across carriers, across
-- queries, and — this is the point — across algorithms.
data WidthDecomp = WidthDecomp
  { wdOrder   :: [VarId]
    -- ^ The elimination order, covering every variable the domains mention.
  , wdCliques :: [Domain]
    -- ^ The maximal cliques that order induces, indexed by position.
  , wdEdges   :: [(Int, Int)]
    -- ^ A spanning tree over 'wdCliques', by index, with the running
    -- intersection property.
  } deriving (Eq, Show)

-- | The largest clique's __size__ — the number of variables in it.
--
-- Note the convention, which is
-- 'Math.LocalComputation.Algorithm.JunctionTree.treeWidth' 's and one more than the
-- treewidth proper: it is the quantity a 'Width' bounds and the exponent in
-- every exact carrier's cost, so it is the one worth naming.  Zero for a
-- decomposition with no cliques.
--
-- \(O(c)\) for \(c\) cliques.
wdWidth :: WidthDecomp -> Int
wdWidth wd = case wdCliques wd of
  [] -> 0
  cs -> maximum (map length cs)

-- | How to choose an elimination order.
--
-- The order is the whole of a 'WidthDecomp'\'s freedom, and by V5 it changes
-- the __cost__ and not the answer: a bad order here is slow, never wrong.
data OrderPolicy
  = MinFill
    -- ^ Greedy min-fill.  The default everywhere, and the only one that tries
    -- to be cheap.
  | ReverseMinFill
    -- ^ Min-fill, reversed: about as blunt a variation as an order admits, and
    -- so the instrument for schedule-invariance checks.
  | GivenOrder [VarId]
    -- ^ Exactly this order.  Variables the domains mention but the list omits
    -- are appended, in min-fill order, and variables the list names but no
    -- factor mentions are dropped — so a partial order is completed rather
    -- than refused.  See @policy\/a-partial-order-is-completed@.
  deriving (Eq, Show)

-- | The order a policy names, over the variables these domains mention.
orderFor :: OrderPolicy -> [Domain] -> [VarId]
orderFor MinFill        doms = minFillOrder doms
orderFor ReverseMinFill doms = reverse (minFillOrder doms)
orderFor (GivenOrder vs) doms = kept ++ missing
  where
    all'    = domUnions doms
    kept    = [ v | v <- vs, v `elem` all' ]
    missing = [ v | v <- minFillOrder doms, v `notElem` kept ]

-- | Triangulate the factors' domains under an order policy.
--
-- Moralise, eliminate in the chosen order, keep the maximal cliques, and
-- connect them by a maximum-weight spanning tree on separator size — the
-- standard construction, and the one that gives the running intersection
-- property.
--
-- == Cost
--
-- \(O(n^2)\) for \(n\) variables under 'MinFill' (a minimum per round over
-- the remaining variables), which is quadratic __by definition of the
-- search__ rather than by implementation, plus \(O(m \log m)\) for the
-- \(m\) clique pairs that share a variable — see 'overlappingPairs'.
widthDecomp :: OrderPolicy -> [Domain] -> WidthDecomp
widthDecomp op doms = WidthDecomp
  { wdOrder   = order
  , wdCliques = cliques
  , wdEdges   = spanningTree (length cliques) (overlappingPairs cliques)
  }
  where
    order   = orderFor op doms
    cliques = maximalOnly (cliquesOf doms order)

-- | Every pair of cliques that shares a variable, weighted by how many they
-- share, in ascending pair order.
--
-- __The pairs that share nothing are not here, and 'spanningTree' supplies
-- them.__  A pair's weight is the size of its separator, so a pair sharing no
-- variable weighs zero and is the last thing Kruskal would ever accept; the
-- tree is therefore the same whether they are enumerated or added at the end,
-- and there are \(\Theta(c^2)\) of them.
--
-- \(O(\sum_v k_v^2)\) for a variable in \(k_v\) cliques, against
-- \(\Theta(c^2)\) separator computations for the enumeration of all pairs.
-- On a chain, where each variable is in two cliques, that is \(O(c)\).
overlappingPairs :: [Domain] -> [(Int, (Int, Int))]
overlappingPairs cliques = [ (k, p) | (p, k) <- Map.toAscList shared ]
  where
    byVar  = Map.fromListWith (++)
               [ (x, [i]) | (i, c) <- zip [0 :: Int ..] cliques, x <- domElems c ]
    shared = Map.fromListWith (+)
               [ ((a, b), 1 :: Int)
               | is <- Map.elems byVar
               , (a : rest) <- tails (sort is)
               , b <- rest ]

-- ---------------------------------------------------------------------------
-- Triangulation

-- | Connect two variables whenever they occur together in some factor's
-- domain.  For a Bayesian network's families this is exactly moralisation:
-- forgetting the direction and keeping the family.
moralGraph :: [Domain] -> Map VarId (Set VarId)
moralGraph doms = Map.fromListWith Set.union
  [ e | d <- doms, (x, y) <- domPairs d
      , e <- [(x, Set.singleton y), (y, Set.singleton x)] ]

-- | Greedy min-fill elimination order: at each step take the variable whose
-- elimination adds the fewest edges.
--
-- == The scores are kept, not recomputed
--
-- Eliminating \(v\) deletes it and makes its neighbourhood a clique, so the
-- only variables whose fill count can move are \(N(v)\), whose neighbourhoods
-- change outright, and any \(w\) with two neighbours in \(N(v)\), where a
-- pair that was counted as missing may now be joined.  Every such \(w\) is a
-- neighbour of a neighbour, so rescoring the two-step neighbourhood of \(v\)
-- is enough and everything further away keeps the score it had.
--
-- The variable taken is still the first minimum of the same list under the
-- same scores, so the order is not merely as good — it is the same order.
-- 'minFillOrderRescoring' is that statement written out, and
-- @policy\/THE-KEPT-FILL-SCORES-GIVE-THE-SAME-ORDER@ holds this to it.
--
-- == And the minimum is taken, not searched for
--
-- Scanning the remaining variables for the least score is \(O(n)\) a round,
-- and the variable that scan returns is the __first__ minimum of a list in
-- ascending variable order — which is to say the least \((\mathit{score},
-- \mathit{variable})\) pair.  A set ordered on exactly that pair therefore has
-- the same variable at its minimum, and gives it up in \(O(\log n)\).
--
-- \(O(n \log n + n d^4)\) for \(n\) variables of maximum degree \(d\),
-- against \(O(n^2 d^2)\) for the search that rescores and rescans everything.
minFillOrder :: [Domain] -> [VarId]
minFillOrder doms =
    go g0 scores0 (Set.fromList [ (k, v) | (v, k) <- Map.toList scores0 ])
  where
    g0      = moralGraph doms
    scores0 = Map.fromList [ (v, fillCount g0 v) | v <- domElems (domUnions doms) ]

    go g sc q = case Set.minView q of
      Nothing              -> []
      Just ((_, best), q1) -> best : go g' sc' q'
        where
          g'        = elimAt g best
          ns        = Set.toList (nbrsOf g best)
          dirty     = Set.toList (Set.unions (Set.fromList ns
                                               : [ nbrsOf g' x | x <- ns ]))
          (sc', q') = foldl' rescore (Map.delete best sc, q1) dirty

          rescore (m, qq) x = ( Map.insert x new m
                              , Set.insert (new, x) (Set.delete (old, x) qq) )
            where old = Map.findWithDefault 0 x m
                  new = fillCount g' x

-- | The same order, with every remaining variable rescored every round.
--
-- The definition of the heuristic, kept because it is the one that can be read
-- off the description: take the variable whose elimination adds the fewest
-- edges.  Nothing calls it but the test that holds 'minFillOrder' to it.
minFillOrderRescoring :: [Domain] -> [VarId]
minFillOrderRescoring doms = go (moralGraph doms) (domElems (domUnions doms))
  where
    go _ [] = []
    go g vs =
      let best = minimumOn (fillCount g) vs
      in  best : go (elimAt g best) (filter (/= best) vs)

    -- the first minimum, matching what a stable sort on the score would give
    minimumOn f = foldl1 (\a b -> if f b < f a then b else a)

-- | A variable's neighbours in a moral graph.
nbrsOf :: Map VarId (Set VarId) -> VarId -> Set VarId
nbrsOf g v = Map.findWithDefault Set.empty v g

-- | How many edges eliminating this variable would add: the pairs of its
-- neighbours that are not already joined.  \(O(d^2 \log d)\).
fillCount :: Map VarId (Set VarId) -> VarId -> Int
fillCount g v =
  let ns = Set.toList (nbrsOf g v)
  in  length [ () | x <- ns, y <- ns, x < y
                  , not (Set.member y (nbrsOf g x)) ]

-- | Delete a variable and join what was around it.
--
-- Only a NEIGHBOUR of v can mention v, the graph being symmetric, so the
-- deletion touches the neighbourhood and not the whole map.
elimAt :: Map VarId (Set VarId) -> VarId -> Map VarId (Set VarId)
elimAt g v =
  let ns   = Set.toList (nbrsOf g v)
      g'   = foldl' (flip (Map.adjust (Set.delete v))) (Map.delete v g) ns
      adds = [ (x, Set.fromList [y]) | x <- ns, y <- ns, x /= y ]
  in  foldl' (\m (k, s) -> Map.insertWith Set.union k s m) g' adds

-- | The cliques produced by eliminating in the given order.
cliquesOf :: [Domain] -> [VarId] -> [Domain]
cliquesOf doms order = go (moralGraph doms) order
  where
    go _ []       = []
    go g (v : vs) =
      let ns = Set.toList (Map.findWithDefault Set.empty v g)
          c  = domain (v : ns)
          g' = let base = foldl' (flip (Map.adjust (Set.delete v)))
                                 (Map.delete v g) ns
                   adds = [ (x, Set.fromList [y]) | x <- ns, y <- ns, x /= y ]
               in  foldl' (\m (k, s) -> Map.insertWith Set.union k s m) base adds
      in  c : go g' vs

-- | Drop any clique contained in a later one.
--
-- A superset of \(c\) contains every variable of \(c\), so only the cliques
-- holding \(c\)'s first variable can be one, and those are what the index
-- offers.  \(O(\sum_v k_v)\) containments for a variable in \(k_v\) cliques,
-- against \(\Theta(c^2)\) for the comparison of every clique with every
-- other.
maximalOnly :: [Domain] -> [Domain]
maximalOnly cs =
  [ c | (i, c) <- indexed
      , not (any (\(j, d) -> j /= i && c `domSubset` d
                             && (length c < length d || j < i))
                 (candidates c)) ]
  where
    indexed = zip [0 :: Int ..] cs
    byVar   = Map.fromListWith (++)
                [ (x, [ic]) | ic@(_, c) <- indexed, x <- domElems c ]

    -- The empty clique is under every other one, and has no variable to look
    -- itself up by.
    candidates c = case domLookupMin c of
      Nothing -> indexed
      Just x  -> Map.findWithDefault [] x byVar

-- | Every pair of cliques with the size of its separator, the obvious way.
--
-- This is what 'overlappingPairs' means: the same weights, with the pairs
-- weighing zero written out.  Nothing calls it but
-- @policy\/THE-INDEXED-CLIQUE-PAIRS-BUILD-THE-SAME-TREE@, which is the point
-- — the definition stays readable and the index has to keep meeting it.
--
-- \(\Theta(c^2)\) separator computations for \(c\) cliques.
allPairs :: [Domain] -> [(Int, (Int, Int))]
allPairs cliques =
  [ (length (domMeet ca cb), (a, b))
  | ((a, ca) : rest) <- tails (zip [0 ..] cliques)
  , (b, cb) <- rest ]

-- | Maximum-weight spanning tree by Kruskal, over the given weighted edges,
-- with any cliques left disconnected joined to the first one.
--
-- __The caller passes only the pairs that share a variable__ ('overlappingPairs').
-- A pair that shares none has an empty separator, on which the running
-- intersection property says nothing, so which of them closes the tree is
-- arbitrary and they are added last — which is where Kruskal would have taken
-- them anyway, being of weight zero.
--
-- The disjoint-set forest merges the __smaller__ tree into the larger, which
-- bounds a root walk to @O(log n)@.  Attaching arbitrarily --- as this did ---
-- lets the forest degenerate into a path, and with @O(cliques²)@ edges to test
-- that was __62% of the total time__ under @-prof@.
--
-- Which root a set ends up with is not observable: an edge is accepted exactly
-- when its ends are not already connected, and connectivity does not depend on
-- the representative.  So the tree built is identical, edge for edge.
spanningTree :: Int -> [(Int, (Int, Int))] -> [(Int, Int)]
spanningTree n ws = uncurry closeUp
                      (go (Map.fromList [ (i, (i, 1)) | i <- [0 .. n-1] ])
                          (sortOn (negate . fst) ws) [])
  where
    go uf [] acc = (uf, acc)
    go uf ((_, (a, b)) : rest) acc
      | ra == rb  = go uf rest acc
      | otherwise = go (link ra sa rb sb uf) rest ((a, b) : acc)
      where (ra, sa) = root uf a
            (rb, sb) = root uf b

    -- Whatever the shared variables did not connect, joined to clique 0.
    closeUp uf acc = snd (foldl' step (uf, acc) [1 .. n - 1])
      where
        step (u, es) x
          | ra == rb  = (u, es)
          | otherwise = (link ra sa rb sb u, (0, x) : es)
          where (ra, sa) = root u 0
                (rb, sb) = root u x

    -- the smaller tree gains a level, the larger keeps its depth
    link ra sa rb sb uf
      | sa <= sb  = Map.insert ra (rb, sa) (Map.insert rb (rb, sa + sb) uf)
      | otherwise = Map.insert rb (ra, sb) (Map.insert ra (ra, sa + sb) uf)

    -- the root of i's set, and that set's size
    root :: Map Int (Int, Int) -> Int -> (Int, Int)
    root uf i = case Map.findWithDefault (i, 1) i uf of
      (p, sz) | p == i    -> (i, sz)
              | otherwise -> root uf p

-- ---------------------------------------------------------------------------
-- Reshaping a tree

-- | __How wide a bag is allowed to be in the tree, as opposed to in the
-- model.__
--
-- A knob on the /shape/ of a 'WidthDecomp' and not on its width: both shapes
-- have the same cliques, so both cost the same at a bag, and what changes is
-- how many neighbours a bag has.  By V5 it therefore changes cost and not
-- answers, which is 'Math.LocalComputation.Policy' 's standing claim and
-- @binary\/A-BINARY-TREE-IS-THE-SAME-ANSWER@ for this knob in particular.
data TreeShape
  = AsTriangulated
    -- ^ The tree triangulation produced.  A bag has as many neighbours as the
    -- spanning tree gave it.
  | Binary
    -- ^ 'binaryJoinTree': no bag has more than three neighbours.
  deriving (Eq, Show)

-- | The largest number of neighbours any clique has.  \(O(c \cdot e)\).
--
-- The number that decides whether 'binaryJoinTree' is worth applying: at 3 or
-- below it has nothing to do, and the shape is already binary.
maxDegree :: WidthDecomp -> Int
maxDegree wd = maximum (0 : Map.elems degrees)
  where
    degrees = Map.fromListWith (+)
      (concat [ [(a, 1 :: Int), (b, 1)] | (a, b) <- wdEdges wd ])

-- | __A binary join tree__: the same cliques, reconnected so that no bag has
-- more than three neighbours.
--
-- P. P. Shenoy, /Binary join trees for computing marginals in the
-- Shenoy--Shafer architecture/, International Journal of Approximate Reasoning
-- 17(2--3), 1997, 239--263,
-- <https://doi.org/10.1016/S0888-613X(97)89135-9>.
--
-- == What it is for
--
-- Shenoy--Shafer sends, from a bag of degree \(k\), one message per edge, each
-- the combination of the \(k-1\) messages arriving on the others: \(k\)
-- products of \(k-1\) terms, so \(O(k^2)\) combinations at that bag, and the
-- partial products of one message are recomputed for the next.  Splitting the
-- bag into a chain of copies, each with at most three neighbours, makes those
-- partial products /messages/ — computed once and read by both sides — so the
-- same propagation costs \(O(k)\).
--
-- __This is HUGIN's saving without HUGIN's requirement.__  Division buys the
-- same drop by removing what an edge last delivered, and is available to one
-- carrier here; this buys it by changing the graph, and needs no algebra at
-- all.
--
-- == How
--
-- A bag of degree \(k > 3\) becomes a chain of \(k-2\) copies of itself.  The
-- first copy keeps two of the original neighbours, the last keeps two, and each
-- copy between them keeps one; consecutive copies are joined to each other.
-- Every copy therefore has degree 3 or less, and the neighbours are distributed
-- exactly once.
--
-- __The copies carry the whole clique as their label__, so the separator
-- between two copies is that clique.  That is the coarsest binary join tree and
-- not Shenoy's narrowest one, which labels an intermediate node with the union
-- of the separators it must carry; the sharing this exists for is obtained
-- either way, and the narrower labels are a further improvement not made here.
-- Nothing is lost against the unsplit tree: a message between copies is over a
-- domain the bag was going to hold anyway.
--
-- == Why it is still a join tree
--
-- The running intersection property survives because the copies are joined in a
-- path and carry identical labels: the subgraph induced by a variable was
-- connected before, and replacing a node by a path of nodes all containing that
-- variable leaves it connected.  The width is unchanged, the cliques are
-- unchanged, and no variable moves — so every algorithm reading the
-- decomposition sees the same problem, differently wired.
--
-- __Factor assignment is unaffected.__
-- 'Math.LocalComputation.Algorithm.JunctionTree.buildJoinTreeWith' gives each
-- factor to the /first/ covering clique, and the copies are appended after the
-- originals, so factors land where they landed before and the copies start
-- empty.
--
-- \(O(c + e)\) for \(c\) cliques and \(e\) edges, plus at most \(e\) new bags.
binaryJoinTree :: WidthDecomp -> WidthDecomp
binaryJoinTree wd = wd { wdCliques = wdCliques wd ++ map snd extras
                       , wdEdges   = map orient (rewired ++ chains) }
  where
    n    = length (wdCliques wd)
    nbrs = Map.fromListWith (++)
             (concat [ [(a, [b]), (b, [a])] | (a, b) <- wdEdges wd ])

    -- One chain of copies per over-connected bag, numbered after the
    -- originals: a bag of degree k becomes k-2 copies, so k-3 are new.
    plan :: [(Int, [Int])]
    plan = snd (foldl assign (n, []) (Map.toList nbrs))
      where
        assign (next, acc) (v, us)
          | length us <= 3 = (next, acc)
          | otherwise      = ( next + fresh
                             , acc ++ [(v, v : [next .. next + fresh - 1])] )
          where fresh = length us - 3

    copiesOf = Map.fromList plan
    extras   = [ (c, wdCliques wd !! v) | (v, cs) <- plan, c <- drop 1 cs ]

    -- Which copy of v handles the edge to u.  The first copy takes two
    -- neighbours, the last takes two, each copy between them takes one --- so
    -- every copy has degree 3 counting its links along the chain.
    ownerOf v u = case Map.lookup v copiesOf of
      Nothing -> v
      Just cs -> Map.findWithDefault v u
                   (Map.fromList (zip (Map.findWithDefault [] v nbrs) (owners cs)))

    owners []           = []
    owners cs@(c0 : _)  = [c0, c0] ++ take (length cs - 2) (drop 1 cs) ++ [cn, cn]
      where cn = case reverse cs of (c : _) -> c
                                    []      -> c0

    rewired = [ (ownerOf a b, ownerOf b a) | (a, b) <- wdEdges wd ]
    chains  = concat [ zip cs (drop 1 cs) | (_, cs) <- plan ]

    orient (a, b) = (min a b, max a b)

-- | 'binaryJoinTree' under a 'TreeShape', or 'id'.
shapeTree :: TreeShape -> WidthDecomp -> WidthDecomp
shapeTree AsTriangulated = id
shapeTree Binary         = binaryJoinTree

-- ---------------------------------------------------------------------------
-- Bounded by a width, but not a tree

-- | __Clusters bounded by a width, connected as a graph rather than a tree.__
--
-- A 'WidthDecomp' pays whatever the model's treewidth demands: it triangulates
-- and the largest clique is what it is.  This bounds the clusters instead, at
-- the cost of the running intersection property — what is left is a /join
-- graph/, with cycles, over which propagation has to iterate rather than
-- settle in two passes.  It is what
-- "Math.LocalComputation.Algorithm.JoinGraph" consumes.
--
-- Same shape as 'WidthDecomp' minus the order: 'jgdEdges' indexes into
-- 'jgdClusters', each edge once as @(u, v)@ with @u < v@.  Factors do not
-- appear, for the reason they do not appear there — a decomposition is a fact
-- about the shape of a model.
--
-- __The width is a bound and the tree property is the price.__  At an i-bound
-- at or above the model's treewidth nothing is ever split, the graph /is/ a
-- tree, and iterating it converges to the exact answer; below it the graph has
-- cycles and the answer is approximate.  That interpolation is the whole point
-- and is pinned by
-- @joingraph\/AN-I-BOUND-AT-THE-TREEWIDTH-IS-THE-JUNCTION-TREE@.
data JoinGraphDecomp = JoinGraphDecomp
  { jgdClusters :: [Domain]
    -- ^ The mini-bucket scopes, indexed by position.
  , jgdEdges    :: [(Int, Int)]
    -- ^ The join graph's edges, by index; each once, as @(u, v)@ with @u < v@.
  , jgdAssign   :: [Int]
    -- ^ Which cluster each input domain belongs to, positionally: the
    -- \(i\)th entry is the cluster the \(i\)th domain handed to
    -- 'joinGraphDecomp' was grouped into.
    --
    -- __This is not derivable from the clusters and must not be re-derived.__
    -- Several clusters may cover a factor, and on a /tree/ it does not matter
    -- which one holds it — the running intersection property makes them
    -- equivalent.  On a graph it matters: a factor placed anywhere but the
    -- mini-bucket that was built for it can have its own content routed back
    -- to it around a cycle and counted again.  So the assignment the
    -- construction made is carried rather than reconstructed.
  } deriving (Eq, Show)

-- | The largest cluster's __size__, in 'wdWidth' \'s convention.
--
-- Bounded by the i-bound 'joinGraphDecomp' was given, __except__ where a single
-- factor is wider than it: a factor cannot be split, so it sits alone in a
-- cluster of its own size.  A caller comparing this against the bound it asked
-- for is asking whether that happened.
--
-- \(O(c)\) for \(c\) clusters.
jgdWidth :: JoinGraphDecomp -> Int
jgdWidth jgd = case jgdClusters jgd of
  [] -> 0
  cs -> maximum (map length cs)

-- | __How the mini-buckets of one variable are reconnected.__
--
-- Splitting a bucket into mini-buckets is forced by the i-bound; joining them
-- back up is not, and __which reconnection is chosen changes the answer__.
-- That is a modelling decision, so it is data passed at the call site rather
-- than a constant buried in the construction.
--
-- Both rules below keep the mini-buckets of one variable connected, which is
-- what lets information about that variable circulate at all.  They differ in
-- how far it has to travel: a chain of \(k\) mini-buckets has diameter
-- \(k - 1\), a star has diameter 2.
data ConnectPolicy
  = ChainSiblings
    -- ^ A path through the mini-buckets, in the order the bucket produced
    -- them.  Dechter, Kask and Mateescu's scheme, and the default.
  | StarSiblings
    -- ^ Every mini-bucket joined to the first.  Shorter paths, so information
    -- circulates in fewer rounds, at the cost of a higher-degree cluster.
  deriving (Eq, Show)

-- | __The bounded join-graph construction.__  Bucket elimination under the
-- given order, with each bucket split to the i-bound and the pieces
-- reconnected.
--
-- @
--   1.  each factor's domain enters the bucket of its EARLIEST variable
--   2.  a bucket is split into mini-buckets of scope at most the i-bound
--   3.  each mini-bucket's scope minus the bucket's variable is passed on,
--       entering the bucket of ITS earliest variable
--   4.  a mini-bucket is joined to whatever passed a scope into it, and to
--       its siblings by the 'ConnectPolicy'
-- @
--
-- Step 3 terminates because the passed-on scope excludes the variable whose
-- bucket produced it, and every scope in a bucket has that variable earliest —
-- so what is passed on lands strictly later in the order, and the fold runs
-- once over it.
--
-- __This is mini-bucket elimination's partition, kept rather than summed
-- away.__  The same split that
-- 'Math.LocalComputation.Algorithm.Eliminate.marginalsBounded' makes and
-- discards is here retained as a graph, which is what turns a one-pass bound
-- into something that can be iterated.  See R. Dechter, K. Kask and
-- R. Mateescu, /Iterative join-graph propagation/, UAI 18, 2002, 128--136,
-- <https://arxiv.org/abs/1301.0564>.
--
-- __The order is where a caller puts what it knows.__  Under
-- @'GivenOrder' xs@ the buckets follow @xs@, so a caller holding a causal
-- order can have the graph built along it; that is what
-- 'Spyderisk.Infer.ijgp' does.
--
-- \(O(n \cdot f)\) for \(n\) variables and \(f\) scopes, plus the order's own
-- cost.
joinGraphDecomp :: ConnectPolicy -> OrderPolicy -> Width -> [Domain]
                -> JoinGraphDecomp
joinGraphDecomp cp op (Width w) doms =
    JoinGraphDecomp (reverse cls) edges assign
  where
    -- positional: the cluster each input domain was grouped into
    assign = [ Map.findWithDefault 0 i placed | i <- [0 .. length doms - 1] ]
    order = orderFor op doms
    rank  = Map.fromList (zip order [0 :: Int ..])
    posOf v = Map.findWithDefault maxBound v rank

    -- The variable of a scope that this order eliminates first.
    earliest = domMinimumOn posOf

    -- Each scope waits in a bucket, remembering where it came from: an input
    -- domain by its position, or the cluster that passed it on.
    initial = Map.fromListWith (++)
      [ (v, [(d, FromFactor i)])
      | (i, d) <- zip [0 ..] doms, Just v <- [earliest d] ]

    (cls, es, placed, _, _) =
      foldl' step ([], [], Map.empty, initial, 0 :: Int) order

    edges = nubOrd [ (min a b, max a b) | (a, b) <- es, a /= b ]

    step (acc, eacc, asg, bks, next) v = case Map.findWithDefault [] v bks of
      []    -> (acc, eacc, asg, bks, next)
      items ->
        ( reverse scopes ++ acc
        , msgEdges ++ sibEdges ++ eacc
        , Map.union asg (Map.fromList assigned)
        , foldl' place (Map.insert v [] bks) outgoing
        , next + length gs )
        where
          gs     = groupBounded w items
          idxs   = [ next .. next + length gs - 1 ]
          scopes = [ domUnions (map fst g) | g <- gs ]

          -- an edge to whoever passed a scope into this mini-bucket, and the
          -- record of which mini-bucket each original factor landed in
          msgEdges = [ (src, i)
                     | (g, i) <- zip gs idxs, (_, FromCluster src) <- g ]
          assigned = [ (f, i)
                     | (g, i) <- zip gs idxs, (_, FromFactor f) <- g ]
          sibEdges = siblings cp idxs

          outgoing = [ (msg, i)
                     | (sc, i) <- zip scopes idxs
                     , let msg = sc `domMinus` domSingleton v
                     , not (null msg) ]

          place m (msg, i) = case earliest msg of
            Just u  -> Map.insertWith (++) u [(msg, FromCluster i)] m
            Nothing -> m

    siblings ChainSiblings is       = zip is (drop 1 is)
    siblings StarSiblings  (i : is) = [ (i, j) | j <- is ]
    siblings StarSiblings  []       = []

-- | Where a scope waiting in a bucket came from.
data Prov = FromFactor Int | FromCluster Int

-- | Greedily group scopes so that each group's union fits the width.
--
-- A scope already at or above the width sits alone: a factor cannot be split,
-- so the i-bound bounds what is /combined/ and never refuses an input.  Same
-- greedy first-fit as
-- 'Math.LocalComputation.Carrier.Factored' \'s grouping, and deliberately —
-- the two are the same decision about the same partition.
groupBounded :: Int -> [(Domain, Prov)] -> [[(Domain, Prov)]]
groupBounded _ [] = []
groupBounded w (x : xs) = go [x] (fst x) xs
  where
    go acc _ [] = [reverse acc]
    go acc d (y : ys)
      | length d' <= max 1 w = go (y : acc) d' ys
      | otherwise            = reverse acc : groupBounded w (y : ys)
      where d' = d `domUnion` fst y

-- | 'Data.List.nub' through a 'Set': the edge list is quadratic in the
-- clusters and 'Data.List.nub' on it is not affordable.
nubOrd :: Ord a => [a] -> [a]
nubOrd = go Set.empty
  where
    go _ []       = []
    go seen (x : xs)
      | Set.member x seen = go seen xs
      | otherwise         = x : go (Set.insert x seen) xs

-- ---------------------------------------------------------------------------
-- Bounded by dependency

-- | The model's strongly connected components, in topological order.
--
-- A newtype rather than a bare @['Component']@ so that the two decompositions
-- cannot be confused: this is what the fixpoint family consumes and what
-- "Math.LocalComputation.Algorithm.Condense" produces, and it is not a 'WidthDecomp'.
newtype DepDecomp = DepDecomp { ddComponents :: [Component] }
  deriving (Eq, Show)

-- | Condense a graph, given as each node's parents.  The components come out
-- parents-first, which is the order a forward sweep wants.
depDecomp :: [VarId] -> (VarId -> [VarId]) -> DepDecomp
depDecomp vs parents = DepDecomp (condense vs parents)

-- | The __degenerate__ decomposition: one component holding everything.
--
-- Declining to condense is a policy like any other, and this is it.  Under it
-- a fixpoint solver iterates over the whole model; the difference from
-- 'depDecomp' is a factor of the model's depth and no difference at all in
-- the answer.  See @policy\/DECLINING-TO-CONDENSE-IS-A-POLICY@.
--
-- __Remark.__ This is what the Java Spyderisk does; see
-- 'Spyderisk.Infer.Solver.Solve.kleeneAll'.
flatDep :: [VarId] -> DepDecomp
flatDep vs = DepDecomp [CyclicComp (domain vs)]

-- ---------------------------------------------------------------------------
-- The knobs

-- | How wide an intermediate factor an algorithm may form.
--
-- The i-bound of Dechter \& Rish's mini-bucket scheme, in the convention
-- 'wdWidth' uses: a count of variables, not one less.  __Only an approximate
-- algorithm's policy mentions it.__
newtype Width = Width { unWidth :: Int }
  deriving (Eq, Ord, Show)

-- | __Two widths meet at the larger.__  A width is an upper bound that can only
-- rise, never a promise about what a valuation holds: the wider operand's
-- parts are already wider than the narrower budget, so taking the minimum would
-- break the invariant on the spot and re-splitting would make combination
-- lossy.  @max@ is commutative and associative, so V1 and V2 are undisturbed.
--
-- This is the 'Math.LocalComputation.Approx.Budget' of the two width-bounded
-- carriers, and giving it a 'Semigroup' is what lets
-- 'Math.LocalComputation.Approx.Via' derive their algebra rather than each
-- writing its own rule.  See
-- @approx\/two-widths-meet-at-the-wider-one@.
instance Semigroup Width where
  (<>) = max

-- | How many sweeps a fixpoint iteration may take before it gives up.
--
-- On a finite lattice the ascending chain condition guarantees convergence, so
-- exhausting a budget means the step function is not monotone — a carrier bug,
-- not a slow model.  See "Math.LocalComputation.Algorithm.Kleene".
newtype Budget = Budget { unBudget :: Int }
  deriving (Eq, Ord, Show)
