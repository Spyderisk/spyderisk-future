{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __Where each carrier stops, and what the cost follows.__
--
-- Every carrier here is a reference implementation: written to be read and to
-- be obviously correct, not to be fast.  The point is to find where each stops
-- being usable, so a future fast implementation has a number to beat.
--
-- == How to read it
--
-- Each shape in "Test.Infer.Shapes" isolates one thing that could drive the
-- cost, and each row reports the __growth ratio__ against the previous size
-- alongside the absolute figures.  That ratio is the instrument:
--
-- @
--   ~2  per doubling of n     linear      as it should be
--   ~4  per doubling of n     quadratic   a data structure to look at
--   more                      worse, or the algorithm doing its job
-- @
--
-- A cost that tracks @layered@, where treewidth genuinely grows, is the
-- algorithm working as designed.  A cost that tracks @chain@, where treewidth
-- is 1, is bookkeeping — and bookkeeping is the only thing this benchmark is
-- licensed to send anyone to change.
--
-- == Bounded on purpose
--
-- These carriers do not degrade gracefully: 'Tab' is a dense map over the whole
-- frame product, so an over-ambitious row exhausts memory rather than running
-- slowly.  Sizes are kept small, and where a configuration is known to be out
-- of reach the cost is __computed rather than measured__.  Keep it that way.
--
-- Run: @cabal run spyderisk-bench@.
module Main (main) where

import Control.Exception (SomeException, evaluate, try)
import qualified Data.Map.Strict as Map
import GHC.Stats (getRTSStats, RTSStats(..))
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.IO (hSetBuffering, stdout, BufferMode(..))
import System.Mem (performMajorGC)
import Text.Printf (printf)

import Math.LocalComputation.Algorithm.Condense
import Math.LocalComputation.Algorithm.JunctionTree
  (JoinTree(..), Bag(..), allMarginals, buildJoinTree, propagate, treeWidth)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork)
import Spyderisk.Infer.Solver.Unroll
import Math.LocalComputation.Carrier.Factored (Fac, facAt)
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate (mapGatePop, gatePop)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..), DeMorganLik(..))
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Math.LocalComputation.Policy (WidthDecomp(..), widthDecomp)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.Impl.Value.Multiset (Ms)
import Spyderisk.Likelihood.Impl.Value.Conc (Cn)
import Test.Infer.Shapes
import Test.Infer.Nets (netOf, ordinalNetOf)
import Test.Spyderisk.CaseStudy
  (allCaseStudies, CaseStudy(..))
import qualified Data.Set as Set
import Math.TypedGraph (qObjects, qArrows, tgBase)
import Math.TypedGraph.Rewrite (applyRules, closure)
import Spyderisk.Model.Domain (getCausalRule)
import Spyderisk.Model.System (TangibleModel, applyStructuralRules)
import Spyderisk.Catalogue (facSolver, hybSolver)
import Test.Spyderisk.Pipeline (spacesDomainFull)
import Spyderisk.Model.Generate (widenToSystem)
import Test.Spyderisk.Shapes
import Test.Spyderisk.Spaces.Rules.AssetProperty (assetPropertyRules)
import Test.Spyderisk.Spaces.Rules.ThreatRules (threatCausalRules)

-- ---------------------------------------------------------------------------
-- Measuring

-- | Seconds of CPU, and bytes allocated, for forcing one thing.
--
-- Allocation rather than peak residency: it is stable across runs, it does not
-- depend on when the collector happened to fire, and it is the number a
-- quadratic bookkeeping cost shows up in first.  Needs @-with-rtsopts=-T@.
measure :: IO a -> IO (Double, Integer)
measure act = do
  performMajorGC
  a0 <- allocated_bytes <$> getRTSStats
  t0 <- getCPUTime
  _  <- act
  t1 <- getCPUTime
  a1 <- allocated_bytes <$> getRTSStats
  pure ( fromIntegral (t1 - t0) / 1e12
       , fromIntegral a1 - fromIntegral a0 )

-- | Run one shape at increasing sizes and print the curve, with the growth
-- ratio against the previous row.
curve :: String -> (Int -> ProbNet) -> [Int] -> (ProbNet -> Int) -> IO ()
curve lbl mk sizes runOne = do
  printf "\n  %s\n" lbl
  printf "    %6s %8s %10s %13s %7s %7s\n"
         ("n" :: String) ("classes" :: String) ("secs" :: String)
         ("bytes" :: String) ("t x" :: String) ("b x" :: String)
  go Nothing sizes
  where
    go _ [] = pure ()
    go prev (n : rest) = do
      let net = mk n
      r <- try (measure (evaluate (runOne net)))
             :: IO (Either SomeException (Double, Integer))
      case r of
        Left e -> do
          printf "    %6d   failed: %s\n" n (takeWhile (/= '\n') (show e))
          go Nothing rest
        Right (s, b) -> do
          printf "    %6d %8d %10.4f %13d %7s %7s\n"
                 n (shapeSize net) s b
                 (ratio (fmap fst prev) s)
                 (ratio (fmap (fromIntegral . snd) prev) (fromIntegral b))
          go (Just (s, b)) rest

    ratio :: Maybe Double -> Double -> String
    ratio Nothing  _ = "-"
    ratio (Just a) b
      | a <= 0    = "-"
      | otherwise = printf "%.1f" (b / a)

-- | Force a join tree completely: edges, labels, and the factors assigned to
-- each bag.
forceTree :: JoinTree v -> Int
forceTree t = length (jtEdges t)
                + sum [ length (bagLabel b) + length (bagFactors b)
                      | b <- Map.elems (jtBags t) ]

rule :: String -> IO ()
rule s = putStrLn ("\n" ++ s ++ "\n" ++ replicate 70 '-')

force :: Show v => Map.Map k v -> Int
force = length . show . Map.elems

caseNamed :: String -> CaseStudy
caseNamed nm = maybe (error ("no case study " ++ nm)) id (lookup nm allCaseStudies)

-- | The same model with every asset a singleton.
--
-- __Why this exists.__  The reference model carries populations, so a bag costs the /product/ of its classes' frames rather than
-- @2^w@: the largest goes from 1.05M entries to 16.7M.  A carrier that stores
-- a whole bag cannot take that, and measuring it would only report how long a
-- machine takes to run out of memory.
--
-- So the dense carriers are measured here instead, on the same /graph/ with
-- every population reset to one — which is also the model every figure
-- recorded before 2026-08-16 was taken on, so those numbers stay comparable.
-- The fact that they cannot take the populated model is the finding, and it
-- is printed rather than hidden.
singletonised :: CaseStudy -> CaseStudy
singletonised cs =
  cs { csPopulations     = Map.map (const 1) (csPopulations cs)
     , csNodePopulations = Map.empty }

-- ---------------------------------------------------------------------------

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  args <- getArgs

  -- A single-purpose entry point for a profiling build, so the profile is
  -- of one thing and not of the whole benchmark:
  --   cabal build spyderisk-bench --enable-profiling
  --   <bin> --only-propagate 160 +RTS -p
  case args of
    ("--only-propagate" : nStr : _) -> onlyPropagate (read nStr)
    ("--only-generate"  : nStr : _) -> onlyGenerate  (read nStr)
    ("--generation"     : _)        -> generation
    ("--only-alg" : _)              -> algorithms
    ("--only-solve" : nStr : _)     -> onlySolve (read nStr)
    ("--only-decomp" : nStr : _)    -> onlyDecomp (read nStr)
    _                               -> full args >> algorithms >> generation

-- | Force every message of the join tree of a chain of @n@, and nothing else.
onlyPropagate :: Int -> IO ()
onlyPropagate n = do
  let net       = chain n
      (net', _) = unroll (0 :: Double) net
      fs        = Map.elems (factorsOfNetwork net') :: [Tab P]
      jt        = buildJoinTree fs
  (s, b) <- measure (evaluate (length (show (Map.elems (propagate jt)))))
  printf "propagate, chain of %d: %.4f s, %d bytes\n" n s b

-- | One whole junction-tree solve of a chain of @n@ and nothing else, so a
-- profiling build profiles the default route end to end:
--   cabal build spyderisk-bench --enable-profiling
--   <bin> --only-solve 320 +RTS -p
onlySolve :: Int -> IO ()
onlySolve n = do
  (s, b) <- measure (evaluate (run (junctionTree @(Tab P)) (chain n)))
  printf "junction tree, chain of %d: %.4f s, %d bytes\n" n s b

-- | The decomposition of a chain of @n@ and nothing else --- min-fill, the
-- cliques, and the spanning tree, with no carrier involved.
onlyDecomp :: Int -> IO ()
onlyDecomp n = do
  let (net', _) = unroll (0 :: Double) net
      net       = chain n
      fs        = Map.elems (factorsOfNetwork net') :: [Tab P]
  (s, b) <- measure (evaluate (let wd = widthDecomp MinFill (map vDomain fs)
                               in  length (wdOrder wd) + length (wdCliques wd)
                                     + length (wdEdges wd)))
  printf "decomposition, chain of %d: %.4f s, %d bytes\n" n s b

-- | Run the generation rules over one corridor and nothing else, so a
-- profiling build profiles the rewriting engine alone:
--   cabal build spyderisk-bench --enable-profiling
--   <bin> --only-generate 24 +RTS -p
onlyGenerate :: Int -> IO ()
onlyGenerate n = do
  (s, b) <- measure (evaluate (generateSize (corridor n)))
  printf "generate, corridor of %d: %.4f s, %d bytes\n" n s b

-- | How big a causal model the rules build from a tangible one.  Forces the
-- whole graph, so the timing measures the rewriting and not a thunk.
generateSize :: TangibleModel -> Int
generateSize tm =
  let sm  = widenToSystem spacesDomainFull (applyStructuralRules spacesDomainFull tm)
      cm0 = either error id (closure   (map getCausalRule assetPropertyRules) sm)
      cm1 = either error id (applyRules (map getCausalRule threatCausalRules) cm0)
  in  Set.size (qObjects (tgBase cm1)) + Map.size (qArrows (tgBase cm1))

-- | __The generation layer.__  Three shapes, each isolating one thing.
generation :: IO ()
generation = do
  rule "5.  GENERATION: the rewriting engine"
  putStrLn "  Growth ratios per step.  A curve, not a number: the exponent is"
  putStrLn "  what says whether the engine scales, and on what."
  putStrLn ""
  gcurve "corridor      FOLD WIDTH grows: one street, n rooms off it"
         [4, 8, 16, 32] corridor
  gcurve "chainOfRooms  HOST SIZE grows, fold width pinned at 2"
         [4, 8, 16, 32] chainOfRooms
  gcurve "grid r x r    both at once; the control"
         [2, 3, 4, 5]   (\k -> grid k k)

gcurve :: String -> [Int] -> (Int -> TangibleModel) -> IO ()
gcurve label ns mkModel = do
  putStrLn ("  " ++ label)
  rows <- mapM one ns
  putStrLn ("      " ++ concatMap fmt rows)
  putStrLn ("      growth" ++ concatMap ratio (zip rows (drop 1 rows)))
  putStrLn ""
  where
    one n = do
      let tm = mkModel n
      (t, _) <- measure (evaluate (generateSize tm))
      pure (n, modelSize tm, t)
    fmt (n, sz, t)  = printf "n=%-3d (%3d nodes) %7.4f s   " n sz t
    ratio ((_, _, a), (_, _, b))
      | a <= 0    = "     --"
      | otherwise = printf "  %.1fx" (b / a)

full :: [String] -> IO ()
full args = do

  rule "0.  THE REFERENCE MODEL: computed before anything is run"
  shape

  rule "1.  THE REFERENCE MODEL, PER CARRIER"
  referenceModel

  rule "2.  SCALING: Tab P, the dense reference carrier"
  let tabP net = force ((resValues . runSolverOn (junctionTree @(Tab P))) net)
  curve "chain       treewidth 1 -- growth here is BOOKKEEPING"
        chain         [20, 40, 80, 160] tabP
  curve "diamonds    treewidth 2, constant"
        diamonds      [4, 8, 16, 32]    tabP
  curve "binTree     arity 2, branching"
        binTree       [4, 5, 6, 7]      tabP
  curve "ring        one cycle -- unrolling on the critical path"
        ring          [8, 16, 32, 64]   tabP
  curve "fanIn       gate arity -- 2^(k+1) by construction"
        fanIn         [4, 6, 8, 10]     tabP
  curve "layered w=2 treewidth 2"
        (`layered` 2) [4, 8, 16, 32]    tabP
  curve "layered l=3 TREEWIDTH GROWS -- the control"
        (layered 3)   [2, 3, 4, 5]      tabP
  curve "population  frame size, not class count"
        population    [2, 4, 8, 16]     tabP
  curve "populationChain  FIVE classes, populations n 2n n 3n n -- they MEET"
        populationChain [1, 2, 3, 4]    tabP

  rule "3.  SCALING: Fac 4 P, width-bounded parts"
  let facP net = force ((resValues . runSolverOn (facSolver @P (Width 4))) net)
  curve "chain"    chain    [20, 40, 80, 160] facP
  curve "diamonds" diamonds [4, 8, 16, 32]    facP
  curve "ring"     ring     [8, 16, 32, 64]   facP

  rule "4.  SCALING: Fac 4 (Lvl DeMorganLik), the ordinal route (frames of 5)"
  let facL net = force (resValues (runSolverOn (facSolver @(Lvl DeMorganLik) (Width 4)) (asDeMorgan (asOrdinal net))))
  curve "chain"    chain    [20, 40, 80] facL
  curve "diamonds" diamonds [4, 8, 16]   facL
  curve "ring"     ring     [8, 16, 32]  facL

  rule "5.  WHERE THE TIME GOES on a chain (treewidth 1)"
  putStrLn "  Splitting the solve into its stages, so a quadratic can be"
  putStrLn "  attributed.  buildJoinTree's min-fill and Kruskal are O(n^2) BY"
  putStrLn "  DESIGN -- that is the algorithm, and changing it would be a new"
  putStrLn "  instance.  Anything quadratic in propagate is bookkeeping."
  stages [20, 40, 80, 160]

  if "--dense-ordinal" `elem` args then denseOrdinal else pure ()
  putStrLn ""

-- | The solve, split into stages, on a chain of @n@.
stages :: [Int] -> IO ()
stages sizes = do
  printf "\n    %6s %9s %9s %9s %9s %9s %9s\n"
         ("n" :: String) ("unroll" :: String) ("factors" :: String)
         ("jointree" :: String) ("propagate" :: String) ("marginals" :: String)
         ("full" :: String)
  mapM_ one sizes
  where
    one n = do
      let net       = chain n
          (net', _) = unroll (0 :: Double) net
          fs        = Map.elems (factorsOfNetwork net') :: [Tab P]
      (t0, _) <- measure (evaluate (length (allClasses net')))
      (t1, _) <- measure (evaluate (length (map vDomain fs)))
      -- Force the WHOLE tree, not just its widths.  `treeWidth` touches only
      -- the bag labels, so measuring it left `jtEdges` and the factor
      -- assignment as thunks --- which were then forced inside the next stage
      -- and mis-attributed to it.  That artefact is what sent the first
      -- profiling attempt to the wrong module.
      (t2, _) <- measure (evaluate (forceTree (buildJoinTree fs)))
      let jt = buildJoinTree fs
      (t3, _) <- measure (evaluate (length (show (Map.elems (propagate jt)))))
      (t4, _) <- measure (evaluate (length (show (Map.elems (allMarginals fs)))))
      (t5, _) <- measure (evaluate (force ((resValues . runSolverOn (junctionTree @(Tab P))) net)))
      printf "    %6d %9.4f %9.4f %9.4f %9.4f %9.4f %9.4f  bags=%d edges=%d w=%d\n"
             n t0 t1 t2 t3 t4 t5
             (Map.size (jtBags jt)) (length (jtEdges jt)) (treeWidth jt)

-- | Re-type a probability shape onto the ordinal scale, so one set of
-- generators serves both.  Every prior at the same level and every population
-- a unit: these shapes are about structure, not values.
asOrdinal :: ProbNet -> Network Olik Opop
asOrdinal net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input _ _ -> Input PSingleton LMedium
          Gated g   -> Gated (mapGatePop (const PSingleton) g))
  | c <- allClasses net ]

-- | Re-type an ordinal network onto the 'DeMorganLik' spread model, so a
-- shape written once against 'Olik' can be run under @Lvl DeMorganLik@.
asDeMorgan :: Network Olik Opop -> Network DeMorganLik Opop
asDeMorgan net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input n v -> Input n (DeMorganLik v)
          Gated g   -> Gated g)
  | c <- allClasses net ]

shape :: IO ()
shape = do
  let net       = netOf (caseNamed "small")
      (net', _) = unroll (0 :: Double) net
      comps     = condense (allClasses net) (parentsOf net)
      fs        = Map.elems (factorsOfNetwork net') :: [Tab P]
      jt        = buildJoinTree fs
      w         = treeWidth jt
      frameOf c = toInteger (max 1 (popAt c) + 1)
      popAt c   = case specOf net' c of
                    Input n _ -> n
                    Gated g   -> gatePop g
      bagCost b = product (map frameOf (domElems (bagLabel b)))
      allCosts  = map bagCost (Map.elems (jtBags jt))
      biggest   = maximum allCosts
      allBags   = sum allCosts
      say k v   = printf "  %-42s %14d\n" (k :: String) (v :: Integer)
  say "classes"                       (fromIntegral (length (allClasses net)))
  say "components"                    (fromIntegral (length comps))
  say "cyclic components"             (fromIntegral (length (filter isCyclic comps)))
  say "classes after unrolling"       (fromIntegral (length (allClasses net')))
  say "join tree width, unrolled"     (fromIntegral w)
  say "  a bag in Boolean frames 2^w" (2 ^ w)
  say "  a bag in level frames   5^w" (5 ^ w)
  say "  THE LARGEST BAG, as framed" biggest
  say "  entries over all bags"      allBags
  putStrLn "  The model carries populations, so a bag costs the PRODUCT of its"
  putStrLn "  classes' frames rather than 2^w -- the last two numbers.  A"
  putStrLn "  carrier that stores a whole bag is past it at 16.7M entries, so"
  putStrLn "  section 1 measures those on a SINGLETONISED copy and says so."
  putStrLn "  Fac bounds the width of its PARTS and never builds a bag at all,"
  putStrLn "  which is why it takes the populated model unchanged."

referenceModel :: IO ()
referenceModel = do
  let small1 = singletonised (caseNamed "small")
      netP   = netOf (caseNamed "small")
      netL   = ordinalNetOf (caseNamed "small")
      netP1  = netOf small1
      netL1  = ordinalNetOf small1
      row lbl act = do
        (s, b) <- measure (evaluate act)
        printf "  %-44s %8.3f s %13d bytes\n" (lbl :: String) s b
  putStrLn "  POPULATED --- the model as the case study states it"
  row "Fac 4 P      width-bounded parts"       (force ((resValues . runSolverOn (facSolver @P (Width 4))) netP))
  row "Fac 4 Lvl    level frames"              (force (resValues (runSolverOn (facSolver @(Lvl DeMorganLik) (Width 4)) (asDeMorgan netL))))
  row "Tab Poss     belief route"
      (force (resValues (runSolverOn (kleeneCondensed @(Tab Poss) 500) netL)))
  putStrLn ""
  putStrLn "  SINGLETONISED --- every population reset to 1.  The carriers that"
  putStrLn "  store a whole bag cannot take the populated model at all (section"
  putStrLn "  0: the largest bag is 16.7M entries against 1.05M here), so they"
  putStrLn "  are measured on the same graph without populations.  That is the"
  putStrLn "  finding, not a workaround."
  putStrLn ""
  putStrLn "  It does not retire them: it relocates them.  On a SMALL populated"
  putStrLn "  model they are exact and cheap -- the bare case study is 12"
  putStrLn "  classes at width 4, whose largest bag is 50 entries even at"
  putStrLn "  population 4 -- so they remain the oracle at that scale, and"
  putStrLn "  translate/THE-DENSE-CARRIER-IS-STILL-AN-ORACLE-ON-A-SMALL-"
  putStrLn "  POPULATED-MODEL is what validates Fac against them there."
  row "Tab P        dense, Boolean frames"     (force ((resValues . runSolverOn (junctionTree @(Tab P))) netP1))
  row "Hyb 4 Rates  exact below width 4"       (force ((resValues . runSolverOn (hybSolver @Rates (Width 4))) netP1))
  row "Tab Poss     factor route (UNFAITHFUL)" (force ((resValues . runSolverOn (junctionTree @(Tab Poss))) netL1))

  putStrLn "  Tab (Lvl DeMorganLik)    not attempted: a bag would be 5^15, see section 0"

-- | Opt-in, and expected to fail.  Kept so section 0's claim can be checked
-- rather than believed — under a memory cap, please.
denseOrdinal :: IO ()
denseOrdinal = do
  rule "5.  Tab (Lvl DeMorganLik) ON THE REFERENCE MODEL (opt-in; expect it to fail)"
  r <- try (evaluate (force ((resValues . runSolverOn (junctionTree @(Tab (Lvl DeMorganLik))))
                               (asDeMorgan (ordinalNetOf (caseNamed "small"))))))
         :: IO (Either SomeException Int)
  putStrLn (either (\e -> "  died: " ++ takeWhile (/= '\n') (show e))
                   (\n -> "  finished: " ++ show n) r)


-- ---------------------------------------------------------------------------
-- The architectures

-- | __Every architecture, on every carrier that admits it.__
--
-- Sections 2--4 measure one algorithm across shapes, which says where a
-- /carrier/ stops.  This says something else: the same shape at the same sizes
-- under each architecture in turn, so an architecture whose cost grows faster
-- than its neighbours' is visible as a row rather than as a number with
-- nothing to compare against.
--
-- The carrier groups are what the constraints allow.  @Tab P@ divides and does
-- not absorb, so it is HUGIN's and not the idempotent architecture's;
-- @Tab Poss@ absorbs and does not divide, so it is the reverse; @Fac 4 P@ has
-- neither and takes only the architectures that ask for the bare algebra.  A
-- row that is absent is absent because it does not compile.
--
-- __What the growth column means here.__  Variable elimination answers one
-- query, so every variable's marginal costs it one elimination each: its
-- quadratic is the algorithm and not its bookkeeping.  The two-pass
-- architectures share a tree, so theirs is the number to read.
algorithms :: IO ()
algorithms = do
  rule "6.  THE ARCHITECTURES, SIDE BY SIDE"
  putStrLn "  The same shape at the same sizes under each architecture.  The"
  putStrLn "  last column is the growth ratio over the last doubling.  Variable"
  putStrLn "  elimination and mini-bucket answer one query at a time, so a"
  putStrLn "  quadratic there is BY DESIGN; the two-pass rows share one tree,"
  putStrLn "  and a quadratic in those is bookkeeping."

  putStrLn "\n  --- Tab P: dense, and it divides ---"
  algTable "chain"    chain    [40, 80, 160] tabPAlgs
  algTable "diamonds" diamonds [8, 16, 32]   tabPAlgs
  algTable "binTree"  binTree  [5, 6, 7]     tabPAlgs
  algTable "layered w=2" (`layered` 2) [8, 16, 32] tabPAlgs

  putStrLn "\n  --- Tab Poss: dense, and it absorbs ---"
  algTable "chain"    (asOrdinal . chain)    [40, 80, 160] tabPossAlgs
  algTable "diamonds" (asOrdinal . diamonds) [8, 16, 32]   tabPossAlgs

  putStrLn "\n  --- Fac 4 P: width-bounded parts, neither division nor absorption ---"
  algTable "chain"    chain    [40, 80, 160] facPAlgs
  algTable "diamonds" diamonds [8, 16, 32]   facPAlgs

  rule "7.  ONE ARCHITECTURE, EVERY VALUE: where a scalar costs"
  putStrLn "  The junction tree over each value type in turn, on one shape."
  putStrLn "  The algorithm is fixed, so a row that is out of line is the"
  putStrLn "  SEMIRING's cost and not the schedule's.  Frame sizes differ ---"
  putStrLn "  Boolean 2, level 5 --- so the columns are not comparable across"
  putStrLn "  rows; the growth ratio is."
  valueTable [40, 80, 160]

  rule "8.  THE REFERENCE MODEL, PER ARCHITECTURE"
  putStrLn "  The bare case study: 12 classes, width 4, populated.  Small"
  putStrLn "  enough that every architecture including the dense ones runs it,"
  putStrLn "  which is what makes the comparison possible at all."
  referenceArchitectures

-- | The architectures @Tab P@ admits.  HUGIN is here and the idempotent
-- architecture is not: @P@ divides and does not absorb.
tabPAlgs :: [(String, ProbNet -> Int)]
tabPAlgs =
  [ ("junction tree", run (junctionTree    @(Tab P)))
  , ("binary tree",   run (binaryJunctionTree @(Tab P)))
  , ("lazy",          run (lazyPropagation @(Tab P)))
  , ("hugin",         run (hugin           @(Tab P)))
  , ("elimination",   run (elimination     @(Tab P)))
  , ("mini-bucket 4", run (miniBucket      @(Tab P) (Width 4)))
  , ("ijgp 4 x3",     run (ijgp            @(Tab P) (Width 4) 3))
  ]

-- | The architectures @Tab Poss@ admits.  The idempotent architecture is here
-- and HUGIN is not, and Kleene is here because @Poss@ is idempotent.
tabPossAlgs :: [(String, Network Olik Opop -> Int)]
tabPossAlgs =
  [ ("junction tree", run (junctionTree    @(Tab Poss)))
  , ("lazy",          run (lazyPropagation @(Tab Poss)))
  , ("idempotent",    run (idempotentArch  @(Tab Poss)))
  , ("elimination",   run (elimination     @(Tab Poss)))
  , ("mini-bucket 4", run (miniBucket      @(Tab Poss) (Width 4)))
  , ("kleene",        run (kleeneCondensed @(Tab Poss) 500))
  ]

-- | Held to width 4 throughout, which is the configuration every other section
-- measures this carrier in.  The width is a carrier policy rather than a
-- solver one, so each row names an architecture and they all share
-- @'facAt' ('Width' 4)@.
facPAlgs :: [(String, ProbNet -> Int)]
facPAlgs =
  [ ("junction tree", at "junction tree" ByJunctionTree)
  , ("lazy",          at "lazy"          (ByLazy Binary))
  , ("elimination",   at "elimination"   ByElimination)
  , ("mini-bucket 4", at "mini-bucket"   (ByMiniBucket (Width 4)))
  ]
  where
    at nm alg = run (dagSolverWith @(Fac P) nm
                       (SolvePolicy MinFill alg) (facAt (Width 4)))

-- | One shape, one carrier: a row per architecture, a column per size.
algTable :: String -> (Int -> net) -> [Int] -> [(String, net -> Int)] -> IO ()
algTable lbl mk sizes algs = do
  printf "\n  %s at %s\n" lbl (show sizes)
  mapM_ one algs
  where
    one (name, f) = do
      ts <- mapM (\n -> timeOf (f (mk n))) sizes
      printf "    %-16s%s  %s\n" name
             (concatMap (printf "%9.4f" :: Double -> String) ts)
             (growth ts)

-- | The junction tree over each value type in turn, on a chain.
valueTable :: [Int] -> IO ()
valueTable sizes = do
  printf "\n  chain at %s, junction tree\n" (show sizes)
  row "Tab P     probability"  (\n -> run (junctionTree @(Tab P))   (chain n))
  row "Tab Poss  possibility"  (\n -> run (junctionTree @(Tab Poss)) (asOrdinal (chain n)))
  row "Tab Lvl   level frames" (\n -> run (junctionTree @(Tab (Lvl DeMorganLik)))
                                          (asDeMorgan (asOrdinal (chain n))))
  row "Tab Ms    multiset"     (\n -> run (junctionTree @(Tab Ms))  (asCounted (chain n)))
  row "Tab Cn    concentration"(\n -> run (junctionTree @(Tab Cn))  (asCounted (chain n)))
  row "Fac 4 P   factored"     (\n -> run (dagSolverWith @(Fac P) "factored"
                                             (SolvePolicy MinFill ByJunctionTree)
                                             (facAt (Width 4))) (chain n))
  where
    row name f = do
      ts <- mapM (timeOf . f) sizes
      printf "    %-24s%s  %s\n" (name :: String)
             (concatMap (printf "%9.4f" :: Double -> String) ts)
             (growth ts)

-- | Every architecture on the bare case study, populated.
referenceArchitectures :: IO ()
referenceArchitectures = do
  let netP = netOf (caseNamed "bare")
      netL = ordinalNetOf (caseNamed "bare")
      row name x = do
        t <- timeOf x
        printf "    %-24s %8.4f s\n" (name :: String) t
  putStrLn ""
  row "Tab P  junction tree" (run (junctionTree    @(Tab P)) netP)
  row "Tab P  binary tree"   (run (binaryJunctionTree @(Tab P)) netP)
  row "Tab P  lazy"          (run (lazyPropagation @(Tab P)) netP)
  row "Tab P  hugin"         (run (hugin           @(Tab P)) netP)
  row "Tab P  elimination"   (run (elimination     @(Tab P)) netP)
  row "Fac 4  junction tree" (run (facSolver @P (Width 4))    netP)
  row "Tab Poss  jtree"      (run (junctionTree    @(Tab Poss)) netL)
  row "Tab Poss  idempotent" (run (idempotentArch  @(Tab Poss)) netL)
  row "Tab Poss  kleene"     (run (kleeneCondensed @(Tab Poss) 500) netL)

-- | Force a solver's whole answer, so the timing is of the run and not of a
-- thunk.
run :: Show o => Solver i o p -> Network i p -> Int
run s = force . resValues . runSolverOn s

-- | Seconds for forcing one thing, or @-1@ if it died.
timeOf :: Int -> IO Double
timeOf x = do
  r <- try (measure (evaluate x)) :: IO (Either SomeException (Double, Integer))
  pure (either (const (-1)) fst r)

-- | The growth ratio over the last step of a row.
growth :: [Double] -> String
growth ts = case reverse ts of
  (b : a : _) | a > 0 -> printf "  x%.1f" (b / a)
  _                   -> ""

-- | Re-type a probability shape onto an ordinal scale whose population is a
-- plain count, which is what 'Ms' and 'Cn' ask for.
asCounted :: ProbNet -> Network Olik Int
asCounted net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input _ _ -> Input 1 LMedium
          Gated g   -> Gated (mapGatePop (const 1) g))
  | c <- allClasses net ]
