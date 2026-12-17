-- | __The DAG solver.__  Shenoy--Shafer propagation (P. P. Shenoy and
-- G. Shafer, /Axioms for probability and belief-function propagation/,
-- UAI 4, 1990, <https://doi.org/10.1016/B978-0-444-88650-7.50019-6>),
-- written against 'ValuationAlgebra' and nothing else.
--
-- Two passes give the marginal at __every__ node for roughly the cost of one elimination,
-- which is what a caller wanting an answer at every variable — rather than at
-- one — needs.
--
-- __What this needs and does not need.__  Only 'combine' and 'marginalise'.
-- No values, no direction, no separator, and __no conditional-independence
-- obligation__: combination multiplies factors, and the factorisation
-- @P(V) = ∏ P(a | pa(a))@ is a property of the model rather than an assumption
-- of the algorithm.  Conditional independence is discharged structurally, by
-- the running intersection property of the join tree.
--
-- Note that \"DAG solver\" names a /role/, not a restriction: the algorithm
-- never looks at an edge's direction.  It is the /caller/ that must hand it an
-- acyclic collection of factors, because a cyclic model has no finite
-- factorisation to propagate over.
--
-- Correctness is Theorem 4.5 of Shenoy and Shafer (1990, cited above), which holds given V1--V5 and
-- (J1)--(J2).  An instance that only approximates V5 still runs, but its
-- answer may then depend on the tree.
--
-- __Which tree is a policy.__  Moralisation, the elimination order, the
-- cliques and the spanning tree over them are all in
-- "Math.LocalComputation.Policy" — they need no algebra, and separating them is what
-- lets one 'Math.LocalComputation.Policy.WidthDecomp' be computed once and consumed
-- by this module and by "Math.LocalComputation.Algorithm.Eliminate" alike.  What is left
-- here is the assignment of factors to bags and the propagation itself.
module Math.LocalComputation.Algorithm.JunctionTree
  ( -- * Join trees
    JoinTree(..)
  , Bag(..)
  , buildJoinTreeWith
  , buildJoinTree
  , treeWidth
  , bagAt
  , neighbours
  , adjacency
  , separator
    -- * Propagation
  , propagate
  , queryAt
  , allMarginalsWith
  , allMarginals
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Lazy as LMap
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)

import Math.ValuationAlgebra
import Math.LocalComputation.Policy

-- ---------------------------------------------------------------------------
-- Join trees

-- | One node of the tree: the variables it covers, and the factors assigned to
-- it.
data Bag v = Bag
  { bagLabel   :: Domain
  , bagFactors :: [v]
  }

-- | A join tree: bags, and an adjacency relation on their indices.
data JoinTree v = JoinTree
  { jtBags  :: Map Int (Bag v)
    -- ^ The bags, by index.
  , jtEdges :: [(Int, Int)]
    -- ^ Each edge once, as @(u, v)@ with @u < v@.
  }

-- | The size of the largest bag — one more than the tree width proper.
-- This is the exponent in the cost of every exact carrier, so it is the
-- number to watch.  \\(O(b)\\) for \\(b\\) bags.
treeWidth :: JoinTree v -> Int
treeWidth t
  | Map.null (jtBags t) = 0
  | otherwise = maximum [ length (bagLabel b) | b <- Map.elems (jtBags t) ]

-- | The far ends of a bag's edges: outgoing first, then incoming.
--
-- Exported because the two architectures beside this one
-- ("Math.LocalComputation.Algorithm.Lazy" and
-- "Math.LocalComputation.Algorithm.Idempotent") walk the same tree, and a
-- second copy of a traversal is a second place for it to be wrong.
--
-- This scans 'jtEdges', so it is @O(bags)@ per call.  A traversal that asks
-- for every bag's neighbours therefore builds an 'adjacency' index once
-- instead; this is what that index means, and what
-- @jointree\/THE-ADJACENCY-INDEX-IS-THE-SCAN@ holds it to.
neighbours :: JoinTree v -> Int -> [Int]
neighbours t n =
  [ b | (a, b) <- jtEdges t, a == n ] ++ [ a | (a, b) <- jtEdges t, b == n ]

-- | Every bag's neighbours at once, in 'neighbours' order: the bags it points
-- at, in 'jtEdges' order, then the bags that point at it.
--
-- __The order is part of the answer, not a detail of the index.__  It is the
-- order the incoming messages are combined in, and a carrier that is only lax
-- about associativity answers differently if it changes — see
-- "Test.Infer.ScheduleSpec".
--
-- \(O(E \log E)\) once, against \(O(E)\) per bag for the scan.
adjacency :: JoinTree v -> Map Int [Int]
adjacency t = Map.unionWith (++) (from (jtEdges t))
                                 (from [ (b, a) | (a, b) <- jtEdges t ])
  where
    from es = Map.fromListWith (flip (++)) [ (a, [b]) | (a, b) <- es ]

separator :: JoinTree v -> Int -> Int -> Domain
separator t u w =
  domMeet (bagLabel (bagAt t u)) (bagLabel (bagAt t w))

bagAt :: JoinTree v -> Int -> Bag v
bagAt t n = fromMaybe (error "JunctionTree: no such bag") (Map.lookup n (jtBags t))

-- ---------------------------------------------------------------------------
-- Building the tree

-- | Build a join tree over a given decomposition, by assigning each factor to
-- a bag that covers it.
--
-- __The tree's shape is the policy's, not this module's.__  The cliques and
-- their connections come from 'Math.LocalComputation.Policy.widthDecomp'; all that
-- happens here is the assignment of factors to bags, which is where the
-- algebra first appears.  So one decomposition can be built once and shared by
-- every carrier and every algorithm that wants it.
--
-- A factor whose domain no clique covers is put in bag @0@.  That cannot arise
-- for a decomposition built from these factors' own domains — every variable's
-- family is a clique of the moral graph — and it is a fallback for a caller
-- who supplied a decomposition of something else.
--
-- A bag covering a factor holds every variable the factor mentions, so only
-- the bags holding its first one are candidates, and the index offers those in
-- ascending order --- the first of them is the first covering bag.
--
-- \(O(\sum_f k_f)\) containments for a factor whose first variable is in
-- \(k_f\) bags, against \(O(f \cdot c)\) for a scan of every bag per factor.
buildJoinTreeWith :: ValuationAlgebra v => WidthDecomp -> [v] -> JoinTree v
buildJoinTreeWith wd fs = JoinTree bags (wdEdges wd)
  where
    indexed = zip [0 ..] (wdCliques wd)
    byVar   = Map.fromListWith (flip (++))
                [ (x, [(n, c)]) | (n, c) <- indexed, x <- domElems c ]

    -- Assign each factor to the first bag covering it --- ONCE per factor,
    -- grouped by a Map.
    bagFor f = case [ n | (n, c) <- candidates, vDomain f `domSubset` c ] of
                 (n : _) -> n
                 []      -> 0
      where candidates = case domLookupMin (vDomain f) of
              Nothing -> indexed
              Just x  -> Map.findWithDefault [] x byVar
    byBag = Map.fromListWith (flip (++)) [ (bagFor f, [f]) | f <- fs ]
    bags  = Map.fromList
      [ (n, Bag c (Map.findWithDefault [] n byBag)) | (n, c) <- indexed ]

-- | 'buildJoinTreeWith' under min-fill: the decomposition these factors would
-- choose for themselves.
buildJoinTree :: ValuationAlgebra v => [v] -> JoinTree v
buildJoinTree fs = buildJoinTreeWith (widthDecomp MinFill (map vDomain fs)) fs

-- ---------------------------------------------------------------------------
-- Propagation

-- | The combination of a bag's own factors, or 'Nothing' if it has none.
bagValue :: ValuationAlgebra v => Bag v -> Maybe v
bagValue b = case bagFactors b of
  []       -> Nothing
  (f : fs) -> Just (foldl' combine f fs)

-- | All messages, both directions on every edge.
--
-- @μ_{v→w} = ( ψ_v ⊗ ⊗_{u ∈ ne(v)∖{w}} μ_{u→v} )^↓(λ(v) ∩ λ(w))@
--
-- __The separator is intersected with what is actually there.__  A bag's label
-- may mention a variable that neither its own factors nor its other incoming
-- messages do — a clique of the triangulated graph is not obliged to be some
-- factor's domain, and under an arbitrary elimination order it often is not.
-- The valuation at @v@ is then vacuous on that variable, and Shenoy--Shafer
-- would extend it by the neutral element @e@ before projecting.  Doing so and
-- then dropping the extension again is what @λ(v) ∩ λ(w) ∩ dom@ computes:
-- @(φ↑x)↓s = (φ↓(s ∩ dom φ))↑(s ∖ dom φ)@, and the extension is the unit of
-- 'combine', so the receiving bag cannot tell the difference.  Without the
-- intersection the projection is onto a domain the value does not have, and
-- every carrier here rejects that — which is a __crash__ on a legitimate
-- policy, not a wrong answer.  This is pinned by
-- @schedule\/AN-ARBITRARY-ORDER-STILL-RUNS-AND-STILL-AGREES@.
--
-- __The map must be lazy.__  Each message is defined in terms of the others,
-- so building it with a strict 'Data.Map.Strict.fromList' --- which forces
-- every value as it inserts --- makes the definition deadlock on itself.  The
-- recursion is well founded because the tree is a tree; it is the /container/
-- that has to be persuaded not to force it eagerly.
propagate :: ValuationAlgebra v => JoinTree v -> Map (Int, Int) v
propagate t = propagateWith (adjacency t) t

-- | 'propagate', over an index the caller already has.
propagateWith :: ValuationAlgebra v
              => Map Int [Int] -> JoinTree v -> Map (Int, Int) v
propagateWith adj t = msgs
  where
    msgs = LMap.fromList
      [ ((v, w), message v w)
      | (a, b) <- jtEdges t, (v, w) <- [(a, b), (b, a)] ]

    message v w = marginalise (domMeet (separator t v w) (vDomain val)) val
      where val = combineHere v w

    combineHere v w = combineAllOf
      (bagValue (bagAt t v) : [ Map.lookup (u, v) msgs
                              | u <- Map.findWithDefault [] v adj, u /= w ])

-- | The valuation at one bag: its own factors combined with every incoming
-- message.  By Theorem 4.5 this is the marginal of the whole combination on
-- that bag's label.
queryAt :: ValuationAlgebra v => JoinTree v -> Map (Int, Int) v -> Int -> v
queryAt t = queryWith (adjacency t) t

-- | 'queryAt', over an index the caller already has.
queryWith :: ValuationAlgebra v
          => Map Int [Int] -> JoinTree v -> Map (Int, Int) v -> Int -> v
queryWith adj t msgs v = combineAllOf
  (bagValue (bagAt t v)
    : [ Map.lookup (u, v) msgs | u <- Map.findWithDefault [] v adj ])

-- | Combine everything present.  A bag with neither factors nor messages
-- cannot arise: 'buildJoinTree' assigns every factor, and a tree with more
-- than one bag gives every bag a neighbour.
combineAllOf :: ValuationAlgebra v => [Maybe v] -> v
combineAllOf ms = case [ m | Just m <- ms ] of
  []  -> error "Math.LocalComputation.Algorithm.JunctionTree: bag with no factors and \
               \no incoming messages"
  fs  -> combineAll fs

-- | Every class's marginal, from one propagation over a given decomposition.
--
-- A bag reports only the variables its own valuation carries, for the reason
-- 'propagate' gives: a label may name a variable nothing at that bag mentions,
-- and the marginal on it is then vacuous rather than an answer.  Every
-- variable is mentioned by some factor, so every variable is still reported by
-- the bag that factor was assigned to.
allMarginalsWith :: ValuationAlgebra v => WidthDecomp -> [v] -> Map VarId v
allMarginalsWith wd fs = Map.fromList
  [ (c, marginalise (domSingleton c) q)
  | (n, b) <- Map.toList (jtBags t)
  , let q = queryWith adj t msgs n
  , c <- domElems (bagLabel b `domMeet` vDomain q) ]
  where
    t    = buildJoinTreeWith wd fs
    adj  = adjacency t
    msgs = propagateWith adj t

-- | 'allMarginalsWith' under min-fill.
allMarginals :: ValuationAlgebra v => [v] -> Map VarId v
allMarginals fs = allMarginalsWith (widthDecomp MinFill (map vDomain fs)) fs
