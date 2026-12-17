{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | Worked examples, for showing at a terminal.
--
-- Each scenario runs one model through several carriers and semirings, beside
-- the exact ground-network oracle, so the differences are visible rather than
-- argued about.
module Main (main) where

import qualified Data.Map.Strict as Map
import Text.Printf (printf)

import Math.Graph (NodeId, Graph, emptyGraph)
import Math.LocalComputation.Algorithm.Condense
import Math.LocalComputation.Algorithm.JunctionTree (buildJoinTree, treeWidth)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Spyderisk.Likelihood.Impl.Value.SemiBool (B)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Catalogue (facSolver)
import Test.Build (addNodes, edge)
import Test.Oracle

main :: IO ()
main = do
  rule "1.  THE DIAMOND         A -> B,  A -> C,  D = B and C"
  diamondExample
  rule "2.  THE SAME MODEL, FOUR SEMIRINGS"
  semiringExample
  rule "3.  WIDTH: WHAT A NARROWER CARRIER ACTUALLY LOSES"
  widthExample
  rule "4.  A CYCLE, RESOLVED BY UNROLLING"
  cycleExample
  rule "5.  CONDENSATION AND TREEWIDTH"
  structureExample
  putStrLn ""

rule :: String -> IO ()
rule s = putStrLn ("\n" ++ s ++ "\n" ++ replicate 68 '-')

row :: String -> String -> String -> IO ()
row = printf "  %-22s %-22s %s\n"

showD :: Double -> String
showD = printf "%.4f"

-- ---------------------------------------------------------------------------
-- The models

pE, pU :: EdgeSpec Int
pE = EdgeSpec OneToOne 1 Existential Positive
pU = EdgeSpec OneToOne 1 Universal   Positive

-- | @A -> B@, @A -> C@, @D = B and C@.
diamondTopo :: ([NodeId], Graph)
diamondTopo = (ns, t)
  where
    (ns@[a, b, c, d], t0) = addNodes 4 emptyGraph
    t = edge c d (edge b d (edge a c (edge a b t0)))

diamondNet :: Double -> Network Double Int
diamondNet q = mkNetwork t
  [ (a, Input 1 q)
  , (b, Gated (mkGate 1 Disjunctive [pE]))
  , (c, Gated (mkGate 1 Disjunctive [pE]))
  , (d, Gated (mkGate 1 Conjunctive [pU, pU])) ]
  where ([a, b, c, d], t) = diamondTopo

diamondGround :: Double -> [GNode]
diamondGround q =
  [ GExo q
  , GGate GOr  [(0, True)], GGate GOr [(0, True)]
  , GGate GAnd [(1, True), (2, True)] ]

-- | Re-type a model for another value type.  Only the priors and the
-- population scalars move.
reType :: (Double -> v) -> (Int -> p)
       -> Network Double Int -> Network v p
reType prior pop net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input n v -> Input (pop n) (prior v)
          Gated g   -> Gated (mapGatePop pop g))
  | c <- allClasses net ]

-- ---------------------------------------------------------------------------

diamondExample :: IO ()
diamondExample = do
  let ([_, _, _, d], _) = diamondTopo
      q   = 0.5
      net = diamondNet q
      truth = exactAt 3 (diamondGround q)
  putStrLn "  B and C are both copies of A, so they are perfectly correlated."
  putStrLn "  D = B and C is therefore just A -- NOT A squared."
  putStrLn ""
  row "carrier" "P(D)" "note"
  row "----" "----" "----"
  row "ground truth" (showD truth) "one node per instance"
  row "Tab P (exact)"
       (showD ((resValues . runSolverOn (junctionTree @(Tab P))) net Map.! d))
       "2^|domain| per factor"
  row "Fac, width 3"
       (showD ((resValues . runSolverOn (facSolver @P (Width 3))) net Map.! d))
       "width 3 >= the gate's family"
  row "Fac, width 1"
       (showD ((resValues . runSolverOn (facSolver @P (Width 1))) net Map.! d))
       "rank one: the gate is gone"

-- ---------------------------------------------------------------------------

semiringExample :: IO ()
semiringExample = do
  let ([_, _, _, d], _) = diamondTopo
      net  = diamondNet 0.5
      nB   = reType (> 0.4) fromIntegral net      :: Network Bool Double
      nL   = reType toOlik (const PSingleton) net :: Network Olik Opop
  putStrLn "  The solver mentions no values.  Change the semiring and the"
  putStrLn "  identical code answers a different question."
  putStrLn ""
  row "semiring" "answers" "P(D) / D"
  row "----" "----" "----"
  row "(R>=0, +, x)" "marginal probability"
       (showD ((resValues . runSolverOn (junctionTree @(Tab P))) net Map.! d))
  row "({0,1}, or, and)" "can D fire at all?"
       (show ((resValues . runSolverOn (junctionTree @(Tab B))) nB Map.! d))
  row "(Olik, max, min)" "possibility"
       (show ((resValues . runSolverOn (junctionTree @(Tab Poss))) nL Map.! d))
  putStrLn ""
  putStrLn "  Only the last is idempotent, and only the last therefore has a"
  putStrLn "  Lattice instance -- hence a fixpoint solver for cycles."
  where
    toOlik p | p >= 0.9  = LVeryHigh
             | p >= 0.7  = LHigh
             | p >= 0.4  = LMedium
             | p >= 0.15 = LLow
             | otherwise = LNegligible

-- ---------------------------------------------------------------------------

widthExample :: IO ()
widthExample = do
  let ([_, _, _, d], _) = diamondTopo
  putStrLn "  A gate's factor couples its parents to its child.  Retracting it"
  putStrLn "  below that width does not blur the model -- it deletes it."
  putStrLn ""
  row "prior P(A)" "Fac w=1 P(D)" "Tab P(D)"
  row "----" "----" "----"
  sequence_
    [ row (showD q)
          (showD ((resValues . runSolverOn (facSolver @P (Width 1))) net Map.! d))
          (showD ((resValues . runSolverOn (junctionTree @(Tab P))) net Map.! d))
    | q <- [0.0, 0.3, 0.6, 0.9], let net = diamondNet q ]
  putStrLn ""
  putStrLn "  The width-1 column does not move: D has been disconnected from A."

-- ---------------------------------------------------------------------------

cycleExample :: IO ()
cycleExample = do
  let ([a, b, c], t0) = addNodes 3 emptyGraph
      t   = edge c b (edge b c (edge a b t0))
      net q = mkNetwork t
        [ (a, Input 1 q)
        , (b, Gated (mkGate 1 Disjunctive [pE, pE]))
        , (c, Gated (mkGate 1 Disjunctive [pE])) ] :: Network Double Int
      nL q = reType (\p -> if p > 0.5 then LHigh else LNegligible)
                    (const PSingleton) (net q)
  putStrLn "  A -> B -> A is not a way for A to happen twice, so the loop is"
  putStrLn "  resolved by unrolling to its least fixpoint -- by two independent"
  putStrLn "  routes that must agree."
  putStrLn ""
  row "A" "unrolled (Tab P)" "Kleene (Poss)"
  row "----" "----" "----"
  sequence_
    [ row (showD q)
          (showD ((resValues . runSolverOn (junctionTree @(Tab P))) (net q) Map.! b))
          (let r = runSolverOn (kleeneFlat @(Tab Poss) 100) (nL q)
           in case resStatus r of
                BudgetExhausted _ -> "diverged"
                Converged         -> show (resValues r Map.! b))
    | q <- [0.0, 1.0] ]
  putStrLn ""
  putStrLn "  At A = 0 nothing supports the loop, so B is negligible; at A = 1"
  putStrLn "  it propagates fully -- the same answer either route."

-- ---------------------------------------------------------------------------

structureExample :: IO ()
structureExample = do
  let net = diamondNet 0.5
      fs  = Map.elems (factorsOfNetwork net) :: [Tab P]
  putStrLn "  Condensation splits the model; the join tree bounds the cost by"
  putStrLn "  treewidth rather than by depth."
  putStrLn ""
  row "components" (show (length (condense (allClasses net) (parentsOf net)))) ""
  row "cyclic ones"
      (show (length (filter isCyclic (condense (allClasses net) (parentsOf net)))))
      ""
  row "join tree width" (show (treeWidth (buildJoinTree fs)))
      "constant as diamonds are added"
