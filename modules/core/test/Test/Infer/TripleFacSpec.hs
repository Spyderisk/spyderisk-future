{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __'Spyderisk.Likelihood.Impl.Carrier.TripleFac' agrees with the old Java
-- algorithm.__
--
-- 'Spyderisk.Likelihood.Impl.Carrier.TripleFac' repackages
-- 'Spyderisk.Likelihood.Impl.Value.Triple.gateEvalTriple' as a
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics' instance, so that
-- the generic "Math.LocalComputation.Algorithm.Kleene" solver can drive it
-- instead of the bespoke sweep in 'Spyderisk.Infer.Solver.Solve.tripleAll'.
-- These tests are the check that repackaging changed nothing: run the same
-- network through both routes and compare, on every class, the full triple —
-- not only its typical level.
module Test.Infer.TripleFacSpec (tests) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.Graph (emptyGraph)
import Math.LocalComputation.Algorithm (runAlg, Kleene)
import Math.LocalComputation.Algorithm.Kleene (Beliefs)
import Math.LocalComputation.Policy (flatDep)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.Impl.Carrier.TripleFac
import Spyderisk.Likelihood.Impl.Value.Triple
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..), Spread, Invertible, DeMorganLik(..))
import Test.Build (addNodes, edge)
import Spyderisk.Infer
import Test.Harness

-- | A positive, one-to-one edge at the given quantifier — the same shape
-- "Test.Infer.TripleSpec" builds its networks from.
posE :: Quantifier -> Opop -> EdgeSpec Opop
posE q k = EdgeSpec OneToOne k q Positive

-- | @A → B → C@: a prior, and two classes that read it through @q@.
chainL :: Quantifier -> Opop -> v -> ([ClassId], Network v Opop)
chainL q k p = (ns, mkNetwork t
  [ (a, Input k p)
  , (b, Gated (mkGate k Disjunctive [posE q k]))
  , (c, Gated (mkGate k Disjunctive [posE q k])) ])
  where
    (ns@[a, b, c], t0) = addNodes 3 emptyGraph
    t = edge b c (edge a b t0)

-- | @E → A@, @A ⇄ B@: a two-parent disjunctive cycle, driven from outside.
cycleL :: v -> ([ClassId], Network v Opop)
cycleL p = (ns, mkNetwork t
  [ (e, Input PSingleton p)
  , (a, Gated (mkGate PSingleton Disjunctive
                 [posE Existential PSingleton, posE Existential PSingleton]))
  , (b, Gated (mkGate PSingleton Disjunctive [posE Existential PSingleton])) ])
  where
    (ns@[e, a, b], t0) = addNodes 3 emptyGraph
    t = edge a b (edge b a (edge e a t0))

-- | The old route: 'Spyderisk.Infer.Solver.Solve.tripleAll', by way of the
-- 'triples' solver.
oldRoute :: forall v. (Spread v Opop, Invertible v, Ord v, Bounded v)
         => Int -> Network v Opop -> Map ClassId (Triple v)
oldRoute budget net = mustConverge (runSolverOn (triples budget) net)

-- | __The new route.__ Assemble the network's factors through
-- 'LikelihoodCalculationModelSemantics' — exactly as
-- 'Spyderisk.Infer.Solver.Solve.kleeneWith' does — fixed at the
-- 'TripleFac' carrier, drive it with the generic
-- 'Math.LocalComputation.Algorithm.Kleene' solver under the Java's own
-- schedule ('flatDep', declining to condense), and read back the /whole/
-- triple each class settled on rather than going through 'readAt', which
-- would keep only 'tTypical'.
newRoute :: forall v. (Spread v Opop, Invertible v, Ord v, Bounded v)
         => Int -> Network v Opop -> Map ClassId (Triple v)
newRoute budget net =
  either (const failed) (Map.map extract)
         (runAlg @Kleene @(TripleFac v)
                 (flatDep (allClasses net), Budget budget) (factorsOf, start))
  where
    factorsOf :: ClassId -> [TripleFac v]
    factorsOf a = case specOf net a of
      Input k p -> [ priorOf a k p ]
      Gated g   -> [ gateFactor (parentsOf net a) a g ]

    popOfNode :: ClassId -> Opop
    popOfNode a = case specOf net a of
      Input k _ -> k
      Gated g   -> gatePop g

    start :: Beliefs (TripleFac v)
    start = Map.fromList
      [ (a, priorOf a (popOfNode a) (minBound :: v)) | a <- allClasses net ]

    extract (Prior _ t) = t
    extract v            = error $
      "Test.Infer.TripleFacSpec.newRoute: " ++ show a ++ " never collapsed"
      where GateF _ a _ _ = v

    failed = error "Test.Infer.TripleFacSpec.newRoute: budget exhausted"

-- | The two routes, compared class by class, full triple and all.
agree :: (Spread v Opop, Invertible v, Ord v, Bounded v, Show v)
      => Int -> Network v Opop -> IO ()
agree budget net =
  assertEqual "old route vs. new route" (oldRoute budget net) (newRoute budget net)

-- | Runs the same chain and cycle shapes "Test.Infer.TripleSpec" builds its
-- networks from through both routes, checks the full triple agrees on every
-- class, then checks the same thing once more through the public
-- 'kleeneFlat' solver.
tests :: [Test]
tests =
  [ ("triplefac/AGREES-WITH-THE-OLD-JAVA-ALGORITHM-on-a-chain", do
      -- A chain, at both quantifiers and a spread of populations: the case
      -- 'gateFactor' has to fold in exactly one parent.
      sequence_
        [ agree 100 (snd (chainL q k (DeMorganLik p)))
        | q <- [Existential, Universal]
        , k <- [minBound .. maxBound]
        , p <- [LLow, LMedium, LHigh] ])

  , ("triplefac/AGREES-WITH-THE-OLD-JAVA-ALGORITHM-on-a-cycle", do
      -- A cycle, so agreement holds under Kleene ascent and not only for a
      -- single acyclic sweep — and 'gateFactor' has to fold in two parents
      -- for class A.
      sequence_
        [ agree 100 (snd (cycleL (DeMorganLik p)))
        | p <- [LNegligible, LLow, LMedium, LHigh, LVeryHigh] ])

  , ("triplefac/THE-PUBLIC-SOLVER-AGREES-TOO", do
      -- The same check through the real entry point,
      -- 'Spyderisk.Infer.kleeneFlat', rather than by hand-assembling
      -- 'runAlg' calls: this is what a caller actually runs.
      sequence_
        [ do let (ns@[_, _, c], net) = chainL q k (DeMorganLik p)
             old <- pure (oldRoute 100 net)
             let new = mustConverge (runSolverOn (kleeneFlat @(TripleFac DeMorganLik) 100) net)
             assertEqual (show (q, k, p))
                         (unDeMorganLik (tTypical (old Map.! c)))
                         (unDeMorganLik (new Map.! c))
             seq ns (pure ())
        | q <- [Existential, Universal]
        , k <- [PFew, PSome]
        , p <- [LLow, LMedium, LHigh] ])
  ]
