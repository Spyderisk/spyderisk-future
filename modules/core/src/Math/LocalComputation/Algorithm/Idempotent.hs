-- | __The idempotent architecture__: junction-tree propagation with neither a
-- division nor a stored message.
--
-- The fourth architecture of the local-computation family, beside
-- Shenoy--Shafer, Lauritzen--Spiegelhalter and HUGIN; see M. Pouly and
-- J. Kohlas, /Generic Inference: A Unifying Theory for Automated Reasoning/,
-- Wiley, 2011, ch. 4.
--
-- == The one line that distinguishes it
--
-- @
--   "Math.LocalComputation.Algorithm.Hugin"   distribute  ψ_c ⊗= (ψ_p↓S ⊘ σ)   needs ⊘
--   here                                      distribute  ψ_c ⊗= ψ_p↓S         needs absorption
-- @
--
-- HUGIN divides out what the collect pass sent along that edge, so that the
-- clique is not told its own contribution back.  Where combination absorbs
-- there is nothing to divide: the clique already contains that contribution, and
-- @ψ_c ⊗ (ψ_c↓S) = ψ_c@ says re-delivering it changes nothing.  So the
-- separator memory HUGIN keeps is not kept, and the update is a plain
-- combination.
--
-- __Correctness.__  After the collect pass @ψ_r@ at the root is the root's
-- marginal, by the same induction that justifies HUGIN's.  The distribute pass
-- sends @ψ_p↓S@ down each edge; writing @ψ_p↓S = (ψ_c↓S) ⊗ m@ for the part @m@
-- coming from outside @c@, absorption (I2) gives
-- @ψ_c ⊗ ψ_p↓S = ψ_c ⊗ (ψ_c↓S) ⊗ m = ψ_c ⊗ m@, which is exactly what HUGIN's
-- division computes.  The two architectures therefore agree wherever both run —
-- and no carrier here lets both run, which is why that statement is a proof and
-- not a test.  What is tested is agreement with Shenoy--Shafer, over the
-- carriers this one accepts: @idempotent\/IDEMPOTENT-AND-SHENOY-SHAFER-AGREE@.
--
-- == What it costs the carrier, and what it saves
--
-- It asks for 'Math.LocalComputation.Idempotence.IdempotentCombination', which
-- is the ordinal carriers' half of the division/absorption split — @Tab P@ is
-- refused here exactly as @Tab Poss@ is refused by
-- "Math.LocalComputation.Algorithm.Hugin", and for the complementary reason.
-- At a clique of degree \(k\) it pays \(O(k)\) combinations where
-- Shenoy--Shafer pays \(O(k^2)\), which is HUGIN's saving obtained without
-- HUGIN's requirement.  It also stores one potential per bag and nothing per
-- edge, where HUGIN stores a separator too.
module Math.LocalComputation.Algorithm.Idempotent
  ( idempotentPotentials
  , idempotentMarginals
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.LocalComputation.Algorithm.Hugin (rootedEdges)
import Math.LocalComputation.Algorithm.JunctionTree
       (Bag(..), JoinTree(..), bagAt, buildJoinTreeWith)
import Math.LocalComputation.Idempotence (IdempotentCombination)
import Math.LocalComputation.Policy (WidthDecomp)
import Math.ValuationAlgebra

-- | The combination of a bag's own factors, or 'Nothing' if it has none.
bagValue :: ValuationAlgebra v => Bag v -> Maybe v
bagValue b = case bagFactors b of
  []       -> Nothing
  (f : fs) -> Just (foldl' combine f fs)

-- | __The consistent potentials__: after both passes, each bag's marginal of
-- the whole combination.
--
-- @
--   collect     ψ_p ⊗= ψ_c↓S
--   distribute  ψ_c ⊗= ψ_p↓S
-- @
--
-- Two passes over 'rootedEdges', which is HUGIN's traversal reused rather than
-- rewritten — the architectures differ in what a pass does, not in which order
-- it visits.  Reading it backwards is the collect pass, forwards the
-- distribute.
--
-- The separator domain is intersected with the domain actually present, for the
-- reason 'Math.LocalComputation.Algorithm.JunctionTree.propagate' gives: a
-- bag's label may name a variable none of its factors mention, and projecting
-- onto a domain a value does not have is a crash rather than a wrong answer.
--
-- A bag with no factors has no potential until something reaches it, so the
-- result is a partial map: 'Math.ValuationAlgebra.ValuationAlgebra' is a
-- semigroup and has no neutral element to prefill one with.
--
-- \(O(b)\) combinations for \(b\) bags — one per edge per pass, and no
-- division.
idempotentPotentials :: IdempotentCombination v => JoinTree v -> Map Int v
idempotentPotentials jt = foldl' distribute collected es
  where
    es    = rootedEdges jt
    label = bagLabel . bagAt jt

    start = Map.fromList
      [ (n, p) | (n, b) <- Map.toList (jtBags jt), Just p <- [bagValue b] ]

    sepOf c p v = domMeet (domMeet (label c) (label p)) (vDomain v)

    collected = foldl' collect start (reverse es)

    collect pots (c, p) = case Map.lookup c pots of
      Nothing -> pots
      Just pc -> Map.insertWith (flip combine) p (marginalise (sepOf c p pc) pc) pots

    distribute pots (c, p) = case Map.lookup p pots of
      Nothing -> pots
      Just pp -> Map.insertWith (flip combine) c (marginalise (sepOf c p pp) pp) pots

-- | __Every variable's marginal__, from one idempotent propagation over a given
-- decomposition.
--
-- 'Math.LocalComputation.Algorithm.Hugin.huginMarginals' 's counterpart, same
-- convention and same consistency: every bag holding a variable agrees about
-- it, so which bag reports it is a formality.
idempotentMarginals :: IdempotentCombination v
                    => WidthDecomp -> [v] -> Map VarId v
idempotentMarginals wd fs = Map.fromList
  [ (x, marginalise (domSingleton x) p)
  | (n, b) <- Map.toList (jtBags jt)
  , Just p <- [Map.lookup n pots]
  , x <- domElems (bagLabel b `domMeet` vDomain p) ]
  where
    jt   = buildJoinTreeWith wd fs
    pots = idempotentPotentials jt
