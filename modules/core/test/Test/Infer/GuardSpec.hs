{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __The two guards of a (model, carrier) pair__, and what each one is
-- worth.
--
-- @
--   approximates         the carrier's own claim about itself, true of every
--                        run at it and needing no model to read
--   widthExceeded        a width against the width the model actually needs
-- @
--
-- A carrier that reports an approximation is not thereby wrong —
-- 'Spyderisk.Likelihood.Impl.Value.SemiBool' has no population content and says
-- so, honestly, through
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.approximates'.
-- What the report buys is that the coarsening is __stated__ rather than
-- silent.
--
-- __The approximation is a property of the carrier, not of a pairing.__  It is
-- read from
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.approximates'
-- alone: no network is inspected and no population arithmetic is done, so it
-- cannot mislabel a class.  'WidthExceeded' is the one that still needs the
-- model.
--
-- Whether a carrier's frame is even large enough to be a sufficient statistic
-- for a population (M3, in the design record) is a fact about the carrier's
-- 'Spyderisk.Likelihood.Impl.Carrier.frameSize' alone, true or false for every
-- population it will ever be asked about — not about any particular model —
-- so it belongs to that carrier's own tests
-- (@Test.Infer.TabularModelSpec@'s @model\/frame-sufficiency@) and not to a
-- check run against a network here.
--
-- 'widthExceeded' is worth having because it is answerable __before the
-- run__: 'Spyderisk.Infer.Solver.Solve.solveWidth' is a triangulation, so it
-- is affordable on a model far too large to solve — which is the only time
-- the answer matters.
module Test.Infer.GuardSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.LocalComputation.Algorithm.JunctionTree (buildJoinTree, treeWidth)
import Math.LocalComputation.Policy (Width(..))
import Math.ValuationAlgebra (vDomain)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer
import Spyderisk.Infer.Solver.Solve
import Spyderisk.Infer.Solver.Unroll (unroll)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.API.Gate (mapGatePop)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop, opopOf)
import Test.Harness
import Test.Infer.Models (Prob, diamond, nestedDiamond, cyclic)
import Test.Infer.TranslateSpec (netOf)
import Test.Spyderisk.CaseStudy (smallCase)
import qualified Test.Infer.Shapes as S

-- | The same model on the ordinal population scale, where a count becomes a
-- __rank__ ('opopOf'), every class's prior fixed at @v@.
asOpopAt :: v -> Prob -> Network v Opop
asOpopAt v net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input n _ -> Input (opopOf n) v
          Gated g   -> Gated (mapGatePop opopOf g))
  | c <- allClasses net ]

-- | 'asOpopAt' at 'LHigh'.
asOpop :: Prob -> Network Olik Opop
asOpop = asOpopAt LHigh

-- | The width the junction tree actually builds, along
-- 'Spyderisk.Infer.junctionTree' 's own route.
builtWidth :: Prob -> Int
builtWidth g = treeWidth (buildJoinTree fs)
  where
    (g', _) = unroll (vNoFire @(Tab P)) g
    fs      = Map.elems (factorsOfNetwork g') :: [Tab P]

-- | The two guards.
--
-- Checks: that 'solveWidth' predicts exactly the tree that is subsequently
-- built, cycles included; that 'widthExceeded' fires below the model's own
-- width and not at or above it; and that when it says a width binds, the
-- answer really does move.  What M3 used to check here — whether a carrier's
-- frame is a sufficient statistic — is now a property of the carrier alone,
-- checked in @Test.Infer.TabularModelSpec@.
tests :: [Test]
tests =
  [ ("guard/THE-PREDICTION-IS-THE-TREE-THAT-GETS-BUILT", do
      -- What makes the width guard trustworthy: the number it reports is the
      -- number the junction tree turns out to have, not an estimate of it.
      -- It is computed from the factors' DOMAINS, which are read off the
      -- graph -- so no factor is constructed and the answer is affordable on a
      -- model far too large to run.
      --
      -- The cyclic shape is the one that could disagree: solveWidth unrolls
      -- first, exactly as the DAG solvers do, so it describes the model that is
      -- actually solved rather than the one that was written.
      sequence_
        [ assertEqual (nm ++ ": predicted is built")
                      (builtWidth g) (solveWidth @(Tab P) defaultPolicy g)
        | (nm, g) <- [ ("diamond",    snd (diamond 0.3))
                     , ("nested",     snd (nestedDiamond 0.3))
                     , ("cyclic",     snd (cyclic 0.3))
                     , ("layered-3x3", S.layered 3 3)
                     , ("binTree-4",  S.binTree 4) ] ]
      -- and the domains it reads are the domains the factors have
      let g = snd (nestedDiamond 0.3)
      assertEqual "the domains are the factors' own"
                  (map vDomain (Map.elems (factorsOfNetwork g) :: [Tab P]))
                  (modelDomains g))

  , ("guard/A-WIDTH-THAT-DOES-NOT-BIND-IS-THE-EXACT-ANSWER", do
      -- The guard against the thing it predicts, in the direction it promises.
      -- At the model's own width nothing is ever split, so the approximate
      -- algorithm IS the exact one and 'Nothing' is a guarantee.
      --
      -- The converse is NOT promised, and layered-3x3 is why: the guard says
      -- the width binds, buckets really are split, and the answer comes out
      -- exact anyway -- every gate there is a disjunction over the whole
      -- previous layer, and splitting a bucket of those loses nothing.  So
      -- 'Just' means "this run approximates", never "this answer is wrong",
      -- and a caller wanting the second has to compare two runs.
      let shapes = [ ("diamond", snd (diamond 0.3))
                   , ("nested",  snd (nestedDiamond 0.3))
                   , ("layered-3x3", S.layered 3 3) ]
          moves nm = nm /= "layered-3x3"
          answers w g = Map.elems
            (resValues (runSolverOn (miniBucket @(Tab P) (Width w)) g))
          exact g = Map.elems (resValues (runSolverOn (junctionTree @(Tab P)) g))
      sequence_
        [ do let need = solveWidth @(Tab P) defaultPolicy g
             assertEqual (nm ++ ": at its own width nothing binds")
                         Nothing (widthExceeded @(Tab P) (Width need)
                                                defaultPolicy g)
             assertEqual (nm ++ ": above it, still nothing")
                         Nothing (widthExceeded @(Tab P) (Width (need + 1))
                                                defaultPolicy g)
             assertEqual (nm ++ ": at 1 it binds, and by how much")
                         (Just (1, need))
                         (widthExceeded @(Tab P) (Width 1) defaultPolicy g)
             -- Nothing is a guarantee
             sequence_ [ assertApproxWith 1e-9 (nm ++ ": exact at its own width")
                                          a b
                       | (a, b) <- zip (exact g) (answers need g) ]
             -- Just is not: it says the run approximates, and whether that
             -- costs anything is a separate question with a separate answer
             assertEqual (nm ++ ": and whether it costs anything")
                         (moves nm)
                         (or [ abs (a - b) > 1e-9
                             | (a, b) <- zip (exact g) (answers 1 g) ])
        | (nm, g) <- shapes ])

  , ("guard/THE-REFERENCE-MODEL-ANSWERS-BOTH", do
      -- The two guards on the model they exist for, as numbers.  This is the
      -- whole of what a caller can be told about a run before making it.
      let net = netOf smallCase
      -- What each carrier says of itself, which is the whole of the population
      -- report and is the same answer for every model.
      assertEqual "the count frame is the full frame the population determines"
                  FullFrame     (approximates @(Tab P))
      assertEqual "the ordinal frame answers every population as one"
                  PopulationBlind (approximates @(Tab Poss))
      -- The model still has the populations; it is the carrier that cannot
      -- hold them, and that is now said once rather than counted per class.
      assertBool "and the model does declare some"
                 (not (null [ n | c <- allClasses net
                                , Input n _ <- [specOf net c], n > 1 ]))
      -- and the width, which is what says the dense carriers cannot run it.
      --
      -- __It went UP when the model got smaller.__  Removing 14 duplicate
      -- classes and the width rose from 20 to 21, because a width is a
      -- property of the triangulated graph under an elimination order and not
      -- a count of anything: dropping a class changes what min-fill does next.
      -- So "smaller model" and "cheaper model" are independent, and this is
      -- the guard earning its keep --- the cost has to be computed, and now
      -- can be, without building a factor.
      --
      -- It is 22 because a control strategy is derived from its controls
      -- ("Spyderisk.Model.System.derivedClasses"), so each strategy is now a
      -- gated class with a factor over itself and its controls.
      --
      -- It is 23 now that a control strategy is one for each asset and kind: a
      -- strategy shared by several threats ties them together through one node,
      -- where one copy for each threat left them apart, so the same facts need
      -- a wider clique.
      --
      -- It is 22 again now that the accessible private space induces the
      -- accessibility of its exits: a width is not a count of anything.
      let need = solveWidth @(Tab P) defaultPolicy net
      assertEqual "the width the model needs" 22 need
      assertEqual "so Fac 4 approximates it" (Just (4, need))
                  (widthExceeded @(Tab P) (Width 4) defaultPolicy net))
  ]
