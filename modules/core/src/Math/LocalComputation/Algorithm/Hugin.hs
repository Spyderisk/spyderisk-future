-- | __The HUGIN architecture__: junction-tree propagation by division.
--
-- S. L. Lauritzen and D. J. Spiegelhalter, /Local computations with
-- probabilities on graphical structures and their application to expert
-- systems/, JRSS B 50(2), 1988, 157--224,
-- <https://doi.org/10.1111/j.2517-6161.1988.tb01721.x>.
--
-- == The same answer as Shenoy--Shafer, stored differently
--
-- @
--   'Math.LocalComputation.Algorithm.JunctionTree'   messages kept apart,   any carrier
--                                                    products recomputed
--   here                                             potentials updated in  DIVISIBLE
--                                                    place, separators      carriers only
--                                                    divided back out
-- @
--
-- Both compute every clique's marginal in two passes over the same tree, and
-- @hugin\/HUGIN-AND-SHENOY-SHAFER-AGREE@ holds them to the same numbers.  The
-- difference is what a pass does at a clique with \(k\) neighbours.
-- Shenoy--Shafer builds, for each outgoing edge, the product of everything
-- /except/ that edge — \(k\) products of \(k-1\) terms, so \(O(k^2)\)
-- combinations at that clique.  HUGIN keeps one potential per clique, and to
-- send along an edge divides out what that edge last delivered — \(O(k)\).
-- On a tree whose clique degree stays small the two are much of a muchness;
-- where a variable is shared by many factors, the quadratic is the one that
-- shows.
--
-- == The cost of that, and why it is not the default
--
-- Division is not available on most carriers here, and its absence is
-- structural: an idempotent semiring's @⊗@ collapses a repeated argument, so
-- there is nothing to divide back out — see 'Math.Semiring.DivisibleSemiring'
-- and @semiring\/MIN-HAS-NO-INVERSE@.  @P@ is the only scalar in this library
-- that supports it, so @'Math.LocalComputation.Carrier.Table.Tab' P@ is the
-- only carrier this algorithm accepts, where the junction tree accepts every
-- one.  That is why Shenoy--Shafer is the default and this is the opt-in.
--
-- == What propagation leaves behind
--
-- __Every clique potential is that clique's marginal of the whole
-- combination__, and every separator's is the marginal on its own domain.
-- That is the property the architecture is named for: the tree is left
-- /consistent/, and a query is a marginalisation of whichever clique covers
-- it, with no further message passing. Shenoy--Shafer leaves the inputs
-- untouched and the messages beside them, so the same query is a product.
module Math.LocalComputation.Algorithm.Hugin
  ( -- * Rooting
    rootedEdges
    -- * Propagation
  , huginPotentials
  , huginMarginals
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)
import Data.Set (Set)
import qualified Data.Set as Set

import Math.LocalComputation.Algorithm.JunctionTree
       (Bag(..), JoinTree(..), buildJoinTreeWith)
import Math.LocalComputation.Divisible
import Math.LocalComputation.Policy (WidthDecomp)
import Math.ValuationAlgebra

-- ---------------------------------------------------------------------------
-- Rooting

-- | __The tree rooted, as @(child, parent)@ pairs with every parent before its
-- children.__
--
-- HUGIN is two passes in opposite directions, so unlike Shenoy--Shafer — where
-- a message is defined by recursion and the tree's shape does the ordering — it
-- needs the traversal written down.  This is that order: the /distribute/ pass
-- reads it forwards and the /collect/ pass reads it backwards.
--
-- __A forest is rooted once per component__, so a model whose factors fall into
-- unconnected groups propagates within each and never between them, which is
-- the right answer rather than a special case.
--
-- \(O(b^2)\) for \(b\) bags, the adjacency being read off 'jtEdges'.
rootedEdges :: JoinTree v -> [(Int, Int)]
rootedEdges jt = go Set.empty (Map.keys (jtBags jt))
  where
    adj = Map.fromListWith (++)
            (concat [ [(a, [b]), (b, [a])] | (a, b) <- jtEdges jt ])
    nbrs v = Map.findWithDefault [] v adj

    go _ [] = []
    go seen (r : rs)
      | Set.member r seen = go seen rs
      | otherwise =
          let (es, seen') = bfs (Set.insert r seen) [r]
          in  es ++ go seen' rs

    bfs :: Set Int -> [Int] -> ([(Int, Int)], Set Int)
    bfs seen [] = ([], seen)
    bfs seen (v : q) =
      let ns             = [ u | u <- nbrs v, not (Set.member u seen) ]
          seen'          = foldr Set.insert seen ns
          (rest, seen'') = bfs seen' (q ++ ns)
      in  ([ (u, v) | u <- ns ] ++ rest, seen'')

-- ---------------------------------------------------------------------------
-- Propagation

bagAt :: JoinTree v -> Int -> Bag v
bagAt t n = fromMaybe (error "Hugin: no such bag") (Map.lookup n (jtBags t))

bagValue :: ValuationAlgebra v => Bag v -> Maybe v
bagValue b = case bagFactors b of
  []       -> Nothing
  (f : fs) -> Just (foldl' combine f fs)

-- | __The consistent potentials__: after both passes, each bag's marginal of
-- the whole combination.
--
-- @
--   collect     ψ_p ⊗= ψ_c↓S            and remember σ = ψ_c↓S
--   distribute  ψ_c ⊗= (ψ_p↓S ⊘ σ)      the division, and the only one
-- @
--
-- __The collect pass does not divide__, and does not need to: a separator
-- starts carrying nothing, so there is nothing yet to remove.  Only the
-- outward pass divides, and what it removes is precisely the message the
-- inward pass delivered along that edge — which is what stops a clique being
-- told its own contribution back.
--
-- __A bag with no factors has no potential__ until something reaches it, which
-- is why the potentials are a partial map rather than an array of neutral
-- elements: 'Math.ValuationAlgebra.ValuationAlgebra' has no identity to build
-- one from, being a semigroup and not a monoid.  A bag still empty at the end
-- reports nothing, exactly as it does under Shenoy--Shafer.
--
-- The separator domain is intersected with the domain actually present, for
-- the reason 'Math.LocalComputation.Algorithm.JunctionTree.propagate' gives:
-- a bag's label may name a variable none of its factors mention, and
-- projecting onto a domain a value does not have is a crash rather than a
-- wrong answer.
--
-- \(O(b)\) combinations and \(O(b)\) divisions for \(b\) bags — one of each per
-- edge per pass, where Shenoy--Shafer pays a product per neighbour per edge.
huginPotentials :: DivisibleValuation v => JoinTree v -> Map Int v
huginPotentials jt = fst (foldl' distribute collected es)
  where
    es    = rootedEdges jt
    label = bagLabel . bagAt jt

    start = Map.fromList
      [ (n, p) | (n, b) <- Map.toList (jtBags jt), Just p <- [bagValue b] ]

    sepOf c p v = domMeet (domMeet (label c) (label p)) (vDomain v)

    collected = foldl' collect (start, Map.empty) (reverse es)

    collect (pots, seps) (c, p) = case Map.lookup c pots of
      Nothing -> (pots, seps)
      Just pc ->
        let m = marginalise (sepOf c p pc) pc
        in  ( Map.insertWith (flip combine) p m pots
            , Map.insert (c, p) m seps )

    distribute (pots, seps) (c, p) = case Map.lookup p pots of
      Nothing -> (pots, seps)
      Just pp ->
        let m   = marginalise (sepOf c p pp) pp
            upd = maybe m (vDivide m) (Map.lookup (c, p) seps)
        in  ( Map.insertWith (flip combine) c upd pots
            , Map.insert (c, p) m seps )

-- | __Every variable's marginal__, from one HUGIN propagation over a given
-- decomposition.
--
-- 'Math.LocalComputation.Algorithm.JunctionTree.allMarginalsWith' 's
-- counterpart, and deliberately the same convention: a bag reports only the
-- variables its own potential carries, and a variable in several bags is
-- reported by the last of them.  Here that last clause is a formality rather
-- than a choice — the tree is consistent when this runs, so every bag holding
-- a variable agrees about it, which
-- @hugin\/PROPAGATION-LEAVES-THE-TREE-CONSISTENT@ checks.  Under
-- Shenoy--Shafer the same is true of the queried values; the difference is
-- that here it is true of what is /stored/.
huginMarginals :: DivisibleValuation v => WidthDecomp -> [v] -> Map VarId v
huginMarginals wd fs = Map.fromList
  [ (x, marginalise (domSingleton x) p)
  | (n, b) <- Map.toList (jtBags jt)
  , Just p <- [Map.lookup n pots]
  , x <- domElems (bagLabel b `domMeet` vDomain p) ]
  where
    jt   = buildJoinTreeWith wd fs
    pots = huginPotentials jt
