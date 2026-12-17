-- | __Variable elimination__: the one-query member of the elimination family.
--
-- @
--   eliminate x from Φ  =  ( ⨂ { φ ∈ Φ | x ∈ dom φ } )↓(dom ∖ x)   :  Φ'
-- @
--
-- Gather every factor mentioning the variable, combine them, sum it out, and
-- put the result back.  Repeat down an elimination order until only the query
-- remains.
--
-- __Needs 'ValuationAlgebra' and nothing else.__  Same interface as
-- "Math.LocalComputation.Algorithm.JunctionTree", and the same law does the work: V5 is
-- what licenses summing @x@ out of the /local/ product rather than the global
-- one, and is therefore the whole reason this is cheaper than enumeration.
--
-- == Alongside the junction tree
--
-- An __independent implementation of the same answer__: the junction tree
-- builds a tree and passes messages, this folds down a list, and the two share
-- no code beyond the algebra.  See @eliminate\/agrees-with-the-junction-tree@.
-- For more than one query the junction tree is cheaper, and is the default.
--
-- == Cost
--
-- \(O(n \cdot |\Omega_w|)\) for \(n\) variables and largest intermediate
-- factor of width \(w\) — the treewidth ceiling every exact algorithm here
-- pays.  The order decides \(w\), and is a __policy__
-- ("Math.LocalComputation.Policy").
module Math.LocalComputation.Algorithm.Eliminate
  ( -- * Exact
    eliminate
  , eliminateAll
  , query
  , marginalsBy
    -- * Bounded — mini-bucket
  , eliminateBounded
  , queryBounded
  , marginalsBounded
  , buckets
  ) where

import Data.List (partition)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.ValuationAlgebra
import Math.LocalComputation.Policy

-- | Eliminate one variable from a collection of factors.
--
-- The factors not mentioning @x@ are untouched — that is the locality V5
-- buys, and the reason this is not exponential in the whole model.
eliminate :: ValuationAlgebra v => VarId -> [v] -> [v]
eliminate x fs = case touching of
  [] -> rest
  _  -> marginalise (vDomain prod `domMinus` domSingleton x) prod : rest
  where
    (touching, rest) = partition ((x `elem`) . vDomain) fs
    prod             = combineAll touching

-- | Eliminate a whole order, in sequence.
eliminateAll :: ValuationAlgebra v => [VarId] -> [v] -> [v]
eliminateAll order fs = foldl (flip eliminate) fs order

-- | The marginal on one variable: eliminate everything else, then combine
-- what is left.
--
-- The order comes from the __policy__ — a
-- 'Math.LocalComputation.Policy.WidthDecomp', which decides the cost and, by V5, not
-- the answer.  @'widthDecomp' 'MinFill'@ over the factors' domains is the
-- decomposition that tries to be cheap.
--
-- Errors rather than guessing if the variable is mentioned by no factor: a
-- query about a class the model does not contain is a caller's bug.
query :: ValuationAlgebra v => WidthDecomp -> VarId -> [v] -> v
query wd x fs
  | not (any ((x `elem`) . vDomain) fs) = error $
      "Math.LocalComputation.Algorithm.Eliminate.query: no factor mentions " ++ show x
  | otherwise = marginalise (domSingleton x) (combineAll (eliminateAll order' fs))
  where order' = filter (/= x) (wdOrder wd)

-- | Every variable's marginal, by one 'query' each.
--
-- Elimination is the one-query algorithm: it re-eliminates the whole model per
-- variable, so this costs \(n\) times
-- 'Math.LocalComputation.Algorithm.JunctionTree.allMarginalsWith', which gets
-- the same map from two passes.  The two are compared at the same interface,
-- sharing only the algebra and the decomposition — see
-- @eliminate\/AGREES-WITH-THE-JUNCTION-TREE@.
marginalsBy :: ValuationAlgebra v => WidthDecomp -> [v] -> Map VarId v
marginalsBy wd fs = Map.fromList
  [ (x, query wd x fs) | x <- domElems (domUnions (map vDomain fs)) ]

-- ---------------------------------------------------------------------------
-- Bounded elimination: mini-bucket

-- | Group factors so that each group's combined domain has at most @i@
-- variables.
--
-- Greedy and first-fit: a factor already at the bound sits alone, which is
-- what makes @i = 1@ degenerate into \"every factor separately\".  Which
-- grouping is chosen changes the answer, so it is part of the /policy/ and
-- stated here rather than buried.
buckets :: ValuationAlgebra v => Int -> [v] -> [[v]]
buckets _ [] = []
buckets i (f : fs) = go [f] (vDomain f) fs
  where
    go acc _ []       = [reverse acc]
    go acc d (g : gs)
      | length d' <= max 1 i = go (g : acc) d' gs
      | otherwise            = reverse acc : buckets i (g : gs)
      where d' = d `domUnion` vDomain g

-- | __Mini-bucket elimination__ (R. Dechter and I. Rish, /Mini-buckets: a
-- general scheme for bounded inference/, Journal of the ACM 50(2), 2003,
-- 107--153, <https://doi.org/10.1145/636865.636866>): eliminate a variable,
-- but never form an intermediate factor wider than @i@.
--
-- Where 'eliminate' combines every factor mentioning @x@ and then sums @x@
-- out, this __partitions__ them into groups within the bound and sums @x@ out
-- of each group separately.  At @i@ at least the induced width no group is
-- ever split and this /is/ 'eliminate'; below it, the answer is approximate
-- and the bound is the knob.
--
-- == The approximation is in the algorithm, not in the carrier
--
-- The factors stay exact — ordinary tables, satisfying V1–V5 on the nose — and
-- what changes is __which factors get combined before the sum__.  So @⊗@
-- remains associative; only the /schedule/ is approximate, and its bound is a
-- number the caller passes.
--
-- A carrier that retracts inside 'Math.ValuationAlgebra.combine' loses
-- associativity instead; see
-- @valuation\/hybrid-stops-being-a-valuation-algebra-once-the-width-binds@.
eliminateBounded :: ValuationAlgebra v => Int -> VarId -> [v] -> [v]
eliminateBounded i x fs = case touching of
  [] -> rest
  _  -> map out (buckets i touching) ++ rest
  where
    (touching, rest) = partition ((x `elem`) . vDomain) fs
    out grp = marginalise (vDomain prod `domMinus` domSingleton x) prod
      where prod = combineAll grp

-- | 'query' under a width bound.  At a 'Width' no bucket ever reaches this is
-- 'query' exactly — see
-- @eliminate\/MINI-BUCKET-AT-A-WIDE-BOUND-IS-EXACT-ELIMINATION@.
--
-- The pair @('WidthDecomp', 'Width')@ is this algorithm's whole policy, and
-- the 'Width' half is what 'query' has no room for: an exact algorithm cannot
-- be handed an approximation knob.
queryBounded :: ValuationAlgebra v => Width -> WidthDecomp -> VarId -> [v] -> v
queryBounded (Width i) wd x fs
  | not (any ((x `elem`) . vDomain) fs) = error $
      "Math.LocalComputation.Algorithm.Eliminate.queryBounded: no factor mentions " ++ show x
  | otherwise = marginalise (domSingleton x) (combineAll (foldl step fs order'))
  where
    order' = filter (/= x) (wdOrder wd)
    step gs v = eliminateBounded i v gs

-- | 'marginalsBy' under a width bound: every variable's answer, each by its
-- own bounded elimination.
marginalsBounded :: ValuationAlgebra v
                 => Width -> WidthDecomp -> [v] -> Map VarId v
marginalsBounded w wd fs = Map.fromList
  [ (x, queryBounded w wd x fs) | x <- domElems (domUnions (map vDomain fs)) ]
