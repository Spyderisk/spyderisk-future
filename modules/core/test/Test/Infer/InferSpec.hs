{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __The boundary.__  "Spyderisk.Infer" is what a caller sees, and this is
-- where it is held to agreeing with the machinery underneath it.
--
-- __Only what the facade adds is checked here.__  Each solver constant is a
-- one-line delegation to "Spyderisk.Infer.Solver.Solve", so asserting that it
-- agrees with the call it delegates to asserts nothing: the two expressions
-- are the same expression.  What is not free is the reporting built around
-- them — a 'Status' in place of an @Either@, the width, and the guards run as
-- part of the solve rather than offered separately — and that is what these
-- check.  The answers themselves are the business of
-- "Test.Infer.SolveSpec" and "Test.Infer.PolicySpec".
module Test.Infer.InferSpec (tests) where

import qualified Data.Map.Strict as Map

import Spyderisk.Infer
import Spyderisk.Infer.Solver.Solve (defaultPolicy, droppedCauses, solveWidth)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Infer.Solver.Network
import qualified Spyderisk.Infer.Solver.Solve as S
import Math.LocalComputation.Policy (OrderPolicy(..))
import Spyderisk.Likelihood.API.Gate (mapGatePop)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Test.Harness
import Test.Infer.Models

-- | Re-type a probability model onto the ordinal scale, where the fixpoint
-- route is available.  The same helper as "Test.Infer.PolicySpec" 's.
asOrdinal :: Prob -> Network Olik Opop
asOrdinal net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input _ _ -> Input PSingleton LHigh
          Gated g   -> Gated (mapGatePop (const PSingleton) g))
  | c <- allClasses net ]

nets :: [(String, Prob)]
nets = [ ("chain",          snd (chain 0.3))
       , ("diamond",        snd (diamond 0.4))
       , ("nested-diamond", snd (nestedDiamond 0.25))
       , ("collider",       snd (collider 0.3 0.6))
       ]

tests :: [Test]
tests =
  [ ("infer/A-BUDGET-THAT-RUNS-OUT-IS-A-STATUS-AND-NOT-A-LOSS", do
      -- The Either becomes a field, and the values survive it.  A truncated
      -- ascent is a lower bound on the least fixpoint, so throwing it away
      -- (which is what an unexamined Left does) discards a usable answer.
      let l = asOrdinal (snd (cyclic 0.5))
          r = runSolverOn (kleeneCondensed @(Tab Poss) 1) l
      assertEqual "status" (BudgetExhausted 1) (resStatus r)
      assertBool  "values are still reported"  (not (Map.null (resValues r)))
      assertBool  "and converged says no"      (not (converged r))
      let r' = runSolverOn (kleeneCondensed @(Tab Poss) 200) l
      assertEqual "converges with room" Converged (resStatus r'))

  , ("infer/THE-WIDTH-IS-REPORTED-AND-IS-THE-ONE-THAT-BINDS", do
      -- resWidth is Solve.solveWidth, and it is Nothing exactly where no
      -- triangulation happens.
      sequence_
        [ assertEqual (nm ++ ": width")
            (Just (S.solveWidth @(Tab P) S.defaultPolicy net))
            (resWidth (runSolverOn (junctionTree @(Tab P)) net))
        | (nm, net) <- nets ]
      assertEqual "no width for the fixpoint route" Nothing
        (resWidth (runSolverOn (kleeneCondensed @(Tab Poss) 200)
                               (asOrdinal (snd (diamond 0.4))))))

  , ("infer/A-NARROW-MINI-BUCKET-SAYS-SO", do
      -- The width guard, as a warning rather than as a separate call the
      -- caller has to know to make.  Below the model's width it warns; at or
      -- above it, the absence of the warning is a guarantee of exactness.
      let net    = snd (nestedDiamond 0.25)
          needed = S.solveWidth @(Tab P) S.defaultPolicy net
          narrow = runSolverOn (miniBucket @(Tab P) (Width 1)) net
          wide   = runSolverOn (miniBucket @(Tab P) (Width (needed + 1))) net
      assertBool "narrow warns"
        (WidthExceeded 1 needed `elem` resWarnings narrow)
      assertBool "wide does not"
        (null [ () | WidthExceeded _ _ <- resWarnings wide ])
      assertEqual "and wide is the exact answer"
        (resValues (runSolverOn (junctionTree @(Tab P)) net))
        (resValues wide))

  , ("infer/THE-GUARDS-RUN-AS-PART-OF-THE-SOLVE", do
      -- droppedCauses, reported without being asked for.  The model is an
      -- exogenous class that also has a parent: the edge is mentioned by no
      -- factor, so the answer is exact for a model that is not the one
      -- written down, and saying nothing would be the defect.
      let (ns, net0) = chain 0.3
          [a, b, _]  = ns
          -- make b exogenous while it still has a as a parent
          net = mkNetwork (netTopology net0)
                  [ (c, if c == b then Input 1 0.5 else specOf net0 c)
                  | c <- allClasses net0 ]
          r = runSolverOn (junctionTree @(Tab P)) net
      assertBool "a is still a parent of b" (a `elem` parentsOf net b)
      assertBool "and the run says the edge is dropped"
        (DroppedCauses [b] `elem` resWarnings r)
      -- A warning is not a failure to converge.  The algorithm answered the
      -- question exactly; what it answered exactly is a model missing an edge
      -- the caller wrote down, and those are two separate reports.
      assertBool "while the run itself converged" (converged r)
      -- A model with nothing wrong warns about nothing.
      assertEqual "a clean model is clean" []
        (resWarnings (runSolverOn (junctionTree @(Tab P)) (snd (chain 0.3)))))
  ]
