-- | __Lazy propagation__: Shenoy--Shafer's message schedule over bag
-- potentials that are never multiplied out.
--
-- A. L. Madsen and F. V. Jensen, /LAZY propagation: a junction tree inference
-- algorithm based on lazy evaluation/, Artificial Intelligence 113(1--2),
-- 1999, 203--245, <https://doi.org/10.1016/S0004-3702(99)00062-4>.
--
-- == What changes, and what does not
--
-- @
--   "Math.LocalComputation.Algorithm.JunctionTree"   ψ_v = ⊗ factors        one value per bag
--                                                    μ = (ψ_v ⊗ ⊗μ)↓S       one value per message
--   here                                             ψ_v = { factors }      a SET per bag
--                                                    μ = eliminate(S̄)       a SET per message
-- @
--
-- The tree, the schedule and the answer are Shenoy--Shafer's;
-- 'Math.LocalComputation.Algorithm.JunctionTree.propagate' and 'lazyPropagate'
-- pass messages along the same edges in the same order and
-- @lazy\/LAZY-AND-SHENOY-SHAFER-AGREE@ holds them to the same numbers.  What
-- differs is that a bag holds the factors it was given rather than their
-- product, and a message is produced by eliminating — from that set — only the
-- variables leaving the separator, combining at each step only the factors that
-- mention the variable being eliminated.  That is variable elimination inside
-- the clique, and it is why 'Math.LocalComputation.Algorithm.Eliminate.eliminate'
-- is what does the work here.
--
-- == Why it is worth having
--
-- __A bag of width \(w\) never has to hold \(|\Omega_w|\) cells.__  The
-- junction tree's cost is set by the widest /clique/; this one's by the widest
-- /intermediate factor produced inside a clique/, which is at most as large and
-- for a structured model is very much smaller.  A clique of a gate's family is
-- the case in point: the gate's factors mention few variables each, and their
-- product mentions all of them.
--
-- __It asks the carrier for nothing new.__  @⊗@ and @↓@, exactly as
-- Shenoy--Shafer, so it runs over every carrier here — unlike
-- "Math.LocalComputation.Algorithm.Hugin", which needs division and gets one.
--
-- == What is deliberately not here
--
-- The published algorithm's other half is /evidence/: an observation makes
-- factors independent that were not, and lets barren variables be dropped
-- unread.  Nothing here observes anything — this library computes every
-- marginal from priors — so that half has no work to do and is not implemented.
-- Its absence is why the gain claimed above is a claim about width and not
-- about the published speed-ups.
--
-- == Cost
--
-- Same worst case as the junction tree, \(O(n \cdot |\Omega_w|)\): a bag whose
-- factors genuinely couple every variable is multiplied out after all, one
-- elimination at a time.  The best case is linear in the bag's factors.  The
-- elimination order inside a bag is the caller's, and by V5 it changes that
-- cost and not the answer.
module Math.LocalComputation.Algorithm.Lazy
  ( -- * Propagation
    lazyPropagate
  , lazyPropagateWith
  , lazyQueryAt
    -- * Marginals
  , lazyMarginalsWith
  , lazyMarginalsOrderedBy
    -- * The projection
  , project
  ) where

import Data.List (sortOn)
import Data.Map.Strict (Map)
import qualified Data.Map.Lazy as LMap
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)

import Math.LocalComputation.Algorithm.Eliminate (eliminateAll)
import Math.LocalComputation.Algorithm.JunctionTree
       (Bag(..), JoinTree(..), adjacency, bagAt, buildJoinTreeWith, separator)
import Math.LocalComputation.Policy (WidthDecomp, wdOrder)
import Math.ValuationAlgebra

-- | __Eliminate everything outside a domain, without combining what is left.__
--
-- @project s Φ@ removes from @Φ@ every variable it mentions that @s@ does not,
-- one at a time, and returns the factors that remain.  Their combination is
-- @(⊗Φ)↓s@ — that is V5, applied once per eliminated variable — but the
-- combination is never formed.
--
-- The order is the caller's, restricted to the variables actually present; any
-- variable of @Φ@ the order does not mention is eliminated last, so a partial
-- order is a cost decision and never a correctness one.
--
-- \(O(k \cdot |\Omega_j|)\) for \(k\) eliminated variables and largest
-- intermediate \(j\) — the same bound 'eliminateAll' carries, over the bag's
-- factors rather than the model's.
project :: ValuationAlgebra v => [VarId] -> Domain -> [v] -> [v]
project order s fs = eliminateAll (sortOn rank (domElems out)) fs
  where
    here = domUnions (map vDomain fs)
    out  = here `domMinus` s
    rank x = fromMaybe (length order) (lookup x (zip order [0 :: Int ..]))

-- | __All messages, both directions on every edge, each kept decomposed.__
--
-- @
--   μ_{v→w} = project (λ(v) ∩ λ(w))  ( Φ_v ∪ ⋃_{u ∈ ne(v)∖{w}} μ_{u→v} )
-- @
--
-- The union of factor sets is where Shenoy--Shafer combines, and the whole
-- difference between the two architectures is that this one does not.
--
-- __The separator needs no intersection with the domain present__, unlike
-- 'Math.LocalComputation.Algorithm.JunctionTree.propagate': 'project' works
-- from the variables the factors actually mention and removes those outside the
-- separator, so a label naming a variable nothing mentions simply never comes
-- up.  The crash that intersection avoids there cannot arise here.
--
-- __The map must be lazy__, for the reason the junction tree's is: each message
-- is defined in terms of the others, and the recursion is well founded because
-- the tree is a tree.
lazyPropagateWith :: ValuationAlgebra v
                  => [VarId] -> JoinTree v -> Map (Int, Int) [v]
lazyPropagateWith order t = lazyPropagateOver (adjacency t) order t

-- | 'lazyPropagateWith', over an index the caller already has.
lazyPropagateOver :: ValuationAlgebra v
                  => Map Int [Int] -> [VarId] -> JoinTree v -> Map (Int, Int) [v]
lazyPropagateOver adj order t = msgs
  where
    msgs = LMap.fromList
      [ ((v, w), message v w)
      | (a, b) <- jtEdges t, (v, w) <- [(a, b), (b, a)] ]

    message v w = project order (separator t v w) (gather v w)

    gather v w =
      bagFactors (bagAt t v)
        ++ concat [ Map.findWithDefault [] (u, v) msgs
                  | u <- Map.findWithDefault [] v adj, u /= w ]

-- | 'lazyPropagateWith' with no preferred order inside a bag.
lazyPropagate :: ValuationAlgebra v => JoinTree v -> Map (Int, Int) [v]
lazyPropagate = lazyPropagateWith []

-- | __The decomposed valuation at one bag__: its own factors together with
-- every incoming message, still unmultiplied.
--
-- Its combination is that bag's marginal of the whole model — the junction
-- tree's Theorem 4.5, which says nothing about whether the product has been
-- formed.
lazyQueryAt :: ValuationAlgebra v => JoinTree v -> Map (Int, Int) [v] -> Int -> [v]
lazyQueryAt t = lazyQueryOver (adjacency t) t

-- | 'lazyQueryAt', over an index the caller already has.
lazyQueryOver :: ValuationAlgebra v
              => Map Int [Int] -> JoinTree v -> Map (Int, Int) [v] -> Int -> [v]
lazyQueryOver adj t msgs v =
  bagFactors (bagAt t v)
    ++ concat [ Map.findWithDefault [] (u, v) msgs
              | u <- Map.findWithDefault [] v adj ]

-- | __Every variable's marginal__, from one lazy propagation over a given
-- decomposition.
--
-- 'Math.LocalComputation.Algorithm.JunctionTree.allMarginalsWith' 's
-- counterpart, and the same convention: a bag reports the variables its own
-- valuation carries, and a variable in several bags is reported once, all of
-- them agreeing.
--
-- __The last elimination is the only place a product is forced.__  Reading the
-- marginal on @x@ off a bag means eliminating that bag's other variables and
-- combining what is left, and what is left mentions @x@ alone.  So even here
-- the widest thing built is an intermediate of the local elimination, not the
-- bag potential.
--
-- A bag holding neither factors nor messages reports nothing rather than
-- failing: 'Math.ValuationAlgebra.combineAll' has no empty case, and an empty
-- bag has no marginal to give.
lazyMarginalsOrderedBy :: ValuationAlgebra v
                       => [VarId] -> WidthDecomp -> [v] -> Map VarId v
lazyMarginalsOrderedBy order wd fs = Map.fromList
  [ (x, marginalise (domSingleton x) (combineAll (project order (domSingleton x) here)))
  | (n, _) <- Map.toList (jtBags t)
  , let here = lazyQueryOver adj t msgs n
  , not (null here)
  , x <- domElems (domUnions (map vDomain here)) ]
  where
    t    = buildJoinTreeWith wd fs
    adj  = adjacency t
    msgs = lazyPropagateOver adj order t

-- | 'lazyMarginalsOrderedBy' under the decomposition's own elimination order,
-- which is the one that chose the cliques and so the natural one to eliminate
-- within them.
lazyMarginalsWith :: ValuationAlgebra v => WidthDecomp -> [v] -> Map VarId v
lazyMarginalsWith wd = lazyMarginalsOrderedBy (wdOrder wd) wd
