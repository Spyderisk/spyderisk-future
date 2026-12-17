{-# LANGUAGE DataKinds #-}

-- | __A configurable run of one case study.__
--
-- Two ways to name a calculation, and they are mutually exclusive.
--
-- @
--   spyderisk-run [--model NAME] --efficient NAME [--budget N] [--timeout SECONDS]
--
--   spyderisk-run [--model NAME] [--impl NAME]
--                 [--algorithm NAME] [--order NAME] [--carrier NAME] [--decomp NAME]
--                 [--width N] [--budget N] [--timeout SECONDS]
--
--   spyderisk-run --read-causal causal_model.ttl
--                 --read-domain structural_domain_model.ttl --read-domain causal_domain_model.ttl
--                 --read-priors priors.txt [--impl NAME] [--algorithm NAME] ...
-- @
--
-- __The last form is the external interface.__  @--read-causal@ and
-- @--read-domain@ name a generated causal model and the domain model it is
-- typed over, both as Turtle ("Spyderisk.Turtle.Causal" says how a graph is
-- read), and @--read-priors@ a priors file ("Spyderisk.Exchange.Priors"): so a
-- modeller that is not this library can hand the calculator a model and have
-- it solved.  The Turtle carries the causal model, the domain graph, the
-- populations and the correlation; the priors file carries the likelihoods,
-- which are required.  Neither carries the carrier or the solver, which stay
-- where they are today, in the flags.
--
-- A priors file states its values on a named __scale__, and one at the wrong
-- scale for the chosen @--impl@ is refused rather than converted: a conversion
-- that happens inside a reader is a conversion nobody wrote down.
--
-- Where @spyderisk-demo@ fixes the solver to the one its @--impl@ implies,
-- the second form picks the model, the value algebra, and the solver
-- independently, and reports the CPU time and bytes allocated the solve took.
-- It reaches every combination the library supports, __including the ones that
-- cannot finish__ and the ones that answer a populated model as though every
-- population were 1.
--
-- @--efficient@ is the first form and names a whole calculation instead:
-- see 'Spyderisk.Catalogue.namedCalculations' for what a name has to earn.
--
-- __A solver is an algorithm plus a policy.__  @--algorithm@ names which one
-- runs — @junction-tree@, @elimination@ or @mini-bucket@ over the unrolled
-- DAG, @kleene@ for the fixpoint route, @triples@ for the deployed system's
-- own value.  The remaining flags are that algorithm's policy: @--order@
-- (min-fill or the network's own topological order) and @--carrier@ (plain,
-- or bounded to @--width@) for the DAG algorithms, @--decomp@ (condensed or
-- flat) and @--budget@ for @kleene@.  This mirrors
-- 'Spyderisk.Infer.solverWith': a name, an 'Spyderisk.Infer.OrderChoice' and
-- a 'Spyderisk.Infer.DagAlg' making up its 'Spyderisk.Infer.SolvePolicy', and
-- a 'Spyderisk.Infer.CarrierPolicy' beside it.
--
-- __Bounded on purpose.__  A model and a solver can be chosen that do not
-- fit: 'Math.LocalComputation.Carrier.Table.Tab' stores a dense frame
-- product, and an oversized one exhausts memory rather than running slowly
-- (see "Test.Bench"). Two guards turn that into a clean failure instead of a
-- frozen machine: @-M4g@ (below, overridable with @+RTS -M8g -RTS@ on the
-- command line) caps the heap so the runtime exits with \"Heap exhausted\"
-- rather than swapping, and @--timeout@ wraps the solve in
-- 'System.Timeout.timeout' so a slow-but-not-memory-bound run is cut off
-- instead of left running. Ctrl-C works regardless: GHC's runtime turns
-- @SIGINT@ into an asynchronous exception by default, and this program
-- installs no handler that would swallow it.
module Main (main) where

import Control.Exception (evaluate)
import qualified Data.Map.Strict as Map
import qualified Data.IntMap.Strict as IntMap
import Data.Maybe (fromMaybe)
import GHC.Stats (getRTSStats, RTSStats(..))
import System.CPUTime (getCPUTime)
import System.Environment (getArgs)
import System.Exit (exitFailure, exitSuccess, exitWith, ExitCode(..))
import System.IO (hPutStrLn, hSetBuffering, stdout, stderr, BufferMode(..))
import System.Mem (performMajorGC)
import System.Timeout (timeout)
import Text.Printf (printf)
import qualified Math.Graph as BT
import Math.TypedGraph (NodeId(..))

import Spyderisk.Model.Sort (Nid(..), Sort(..))

import Spyderisk.Model.System (systemNodeType)
import Spyderisk.Infer.Solver.Translate (toNetwork, toNetworkIndependent)
import Spyderisk.Likelihood.Input.Correlation (Correlation(..))
import Spyderisk.Likelihood.Input.Priors (Priors, priorsByType, groundingOf)
import qualified Spyderisk.Infer.Solver.Network as K
import Spyderisk.Infer
import Spyderisk.Likelihood.Impl.Carrier.Factored (Fac, facAt)
import Spyderisk.Likelihood.Impl.Carrier.Hybrid (Hyb, hybAt)
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates)
import Spyderisk.Likelihood.Impl.Carrier.Pairwise (Pair)
import Spyderisk.Likelihood.Impl.Carrier.Beta (Beta)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Carrier.LevelFac (LevelFac)
import Spyderisk.Likelihood.Impl.Carrier.TripleTot (TripleTot)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.Triple (Triple(..))
import Spyderisk.Likelihood.Impl.Value.Conc (Cn)
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl)
import Spyderisk.Likelihood.Impl.Value.Ordinal (opopOf, olikOfProbability, JavaLik(..), DeMorganLik(..))
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Catalogue
       (facSolver, ImplDoc(..), implementations, CalcDoc(..), namedCalculations)
import Spyderisk.Exchange hiding (Section, section)
import Spyderisk.Likelihood.Input.Grounding (Grounding)
import Spyderisk.Vocab.Population (Population)
import Spyderisk.Model.Arity (CausalArities)
import Spyderisk.Model.System (CausalModel)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik, Opop)

import Spyderisk.Domain.Build (fromDomainModel, renderCausal, renderStructural)
import Spyderisk.Domain.Source (DomainSource(structural, causal))
import Spyderisk.Turtle.Causal (CausalReading, readCausal)
import Spyderisk.Turtle.Graph (readTurtleFile, readTurtleFiles)
import Spyderisk.Turtle.Annotations (Annotations, readAnnotations)
import Spyderisk.Turtle.Input (modelInputOfReadingWith)
import Test.Spyderisk.Pipeline (spacesDomainFull)
import Test.Spyderisk.CaseStudy (CaseStudy(..), Probability(..), allCaseStudies)
import Test.Spyderisk.DemoPipeline (groundedOf)

-- ---------------------------------------------------------------------------
-- Configuration

data Config = Config
  { cfModel     :: String
  , cfEfficient :: Maybe String
    -- ^ A whole calculation, named.  'Nothing' selects the a-la-carte route
    --   through 'cfImpl', 'cfAlgorithm' and the rest.
  , cfImpl      :: String
  , cfAlgorithm :: String
  , cfOrder     :: String
  , cfCarrier   :: String
  , cfDecomp    :: String
  , cfConnect   :: String
  , cfWidth     :: Int
  , cfBudget    :: Int
  , cfTimeout   :: Maybe Int  -- ^ Seconds.
  , cfReadCausal :: Maybe FilePath
    -- ^ @--read-causal@: a generated causal model, as Turtle.  Read with
    --   'cfReadDomain' and 'cfReadPriors'.
  , cfReadDomain :: [FilePath]
    -- ^ @--read-domain@, as often as the domain model has parts: the files of
    --   the domain model the causal model is typed over, read as one graph.
  , cfReadPriors :: Maybe FilePath
  , cfReadAnnotations :: Maybe FilePath
    -- ^ @--read-annotations@: the populations and arities of the causal model,
    -- derived from the tangible model's.
    -- ^ @--read-priors@: the likelihoods, as a priors file — see
    --   'Spyderisk.Exchange.Priors'.  Required alongside @--read-causal@.
  , cfWriteDomain :: Maybe FilePath
    -- ^ @--write-domain@: write the bundled spaces domain into this directory
    --   as @structural.hs@ and @causal.hs@, and stop.
  , cfWriteResult :: Maybe FilePath
    -- ^ @--write-result@: also write the answers as a result file.
  }

defaultConfig :: Config
defaultConfig = Config
  { cfModel     = "bare"
  , cfEfficient = Nothing
  , cfImpl      = "prob"
  , cfAlgorithm = "junction-tree"
  , cfOrder     = "min-fill"
  , cfCarrier   = "plain"
  , cfDecomp    = "condensed"
  , cfConnect   = "chain"
  , cfWidth     = 4
  , cfBudget    = 500
  , cfTimeout   = Nothing
  , cfReadCausal = Nothing
  , cfReadDomain = []
  , cfReadPriors = Nothing
  , cfReadAnnotations = Nothing
  , cfWriteDomain = Nothing
  , cfWriteResult = Nothing
  }

-- | Every model, in the order @--help@ lists them, paired with a one-line
-- description.
modelDescriptions :: [(String, String)]
modelDescriptions =
  [ ("bare", "one space, only the arson threat fires. 5 nodes, the minimal smoke test.")
  , ("small", "the full six-space test system; all eleven threat types fire, \
              \including Fire. 228 causal-model classes.")
  , ("illustrative", "'bare' with priors and populations chosen so the \
                      \ManyToOne population effect is checkable by hand.")
  , ("singletons", "'small' with every per-asset population reset to one: \
                    \the population-off control.")
  , ("populous", "'small' with FireSprinklers population raised to 5 per space.")
  ]

-- ---------------------------------------------------------------------------
-- The named calculations

-- | The names 'namedCalculations' offers, for an error message.
efficientNames :: String
efficientNames = intercalate ", " (map cdName namedCalculations)

algorithmDescriptions :: [(String, String)]
algorithmDescriptions =
  [ ("junction-tree", "exact, two passes over the triangulation --order gives. \
                       \impl prob, ordinal, conc, rates, pairwise or beta.")
  , ("elimination",   "exact, one elimination pass per class. impl prob, \
                       \ordinal or conc.")
  , ("mini-bucket",   "approximate above --width, exact at the model's own \
                       \treewidth. impl prob, ordinal or conc.")
  , ("kleene",        "fixpoint iteration, at most --budget sweeps, \
                       \decomposed per --decomp. impl ordinal, level, triple \
                       \or conc.")
  , ("triples",       "the deployed Java system's own value, iterated to a \
                       \fixpoint in at most --budget sweeps. impl triple only.")
  ]

orderDescriptions :: [(String, String)]
orderDescriptions =
  [ ("min-fill",    "triangulate by min-fill. The default.")
  , ("topological", "triangulate by the unrolled network's own topological order.")
  ]

carrierDescriptions :: [(String, String)]
carrierDescriptions =
  [ ("plain",   "whatever the carrier does by default. The default.")
  , ("bounded", "width-bounded at --width, exact above it. impl prob, \
                 \rates, pairwise or beta only.")
  , ("per-class", "one value per class and no frame product anywhere, so \
                   \nothing here is exponential in a width. impl level or \
                   \triple, --algorithm kleene only: it holds no joint, so a \
                   \gate projected away from its parents would read them as \
                   \not-known-to-fire.")
  ]

connectDescriptions :: [(String, String)]
connectDescriptions =
  [ ("chain", "a path through one variable's mini-buckets. The default. --algorithm ijgp only.")
  , ("star",  "every mini-bucket joined to the first. --algorithm ijgp only.")
  ]

decompDescriptions :: [(String, String)]
decompDescriptions =
  [ ("condensed", "one strongly-connected component at a time. The default.")
  , ("flat",      "the whole model each sweep, declining to condense.")
  ]

parse :: [String] -> Config -> Maybe Config
parse [] acc = Just acc
parse ("--model"     : v : rest) acc = parse rest acc { cfModel     = v }
parse ("--efficient" : v : rest) acc = parse rest acc { cfEfficient = Just v }
parse ("--shape"     : rest) acc = parse rest acc
parse ("--impl"      : v : rest) acc = parse rest acc { cfImpl      = v }
parse ("--algorithm" : v : rest) acc = parse rest acc { cfAlgorithm = v }
parse ("--order"     : v : rest) acc = parse rest acc { cfOrder     = v }
parse ("--carrier"   : v : rest) acc = parse rest acc { cfCarrier   = v }
parse ("--decomp"    : v : rest) acc = parse rest acc { cfDecomp    = v }
parse ("--connect"   : v : rest) acc = parse rest acc { cfConnect   = v }
parse ("--width"     : v : rest) acc = parse rest acc { cfWidth     = read v }
parse ("--budget"    : v : rest) acc = parse rest acc { cfBudget    = read v }
parse ("--timeout"   : v : rest) acc = parse rest acc { cfTimeout   = Just (read v) }
parse ("--read-causal" : v : rest) acc = parse rest acc { cfReadCausal = Just v }
parse ("--read-domain" : v : rest) acc = parse rest acc { cfReadDomain = cfReadDomain acc ++ [v] }
parse ("--read-priors" : v : rest) acc = parse rest acc { cfReadPriors = Just v }
parse ("--read-annotations" : v : rest) acc = parse rest acc { cfReadAnnotations = Just v }
parse ("--write-domain" : v : rest) acc = parse rest acc { cfWriteDomain = Just v }
parse ("--write-result" : v : rest) acc = parse rest acc { cfWriteResult = Just v }
parse _ _ = Nothing

-- | Full usage, with every model's, impl's, algorithm's, order's, carrier's
-- and decomp's description -- printed for @--help@ and for anything 'parse'
-- does not recognise.
help :: IO ()
help = do
  putStrLn "Usage: spyderisk-run [--model NAME] --efficient NAME"
  putStrLn "                     [--budget N] [--timeout SECONDS]"
  putStrLn ""
  putStrLn "   or: spyderisk-run [--model NAME] [--impl NAME]"
  putStrLn "                     [--algorithm NAME] [--order NAME] [--carrier NAME]"
  putStrLn "                     [--decomp NAME] [--connect NAME]"
  putStrLn "                     [--width N] [--budget N] [--timeout SECONDS]"
  putStrLn ""
  putStrLn "   or: spyderisk-run --write-domain DIR    (the bundled domain, as structural.hs and causal.hs)"
  putStrLn "   or: spyderisk-run --read-causal FILE --read-domain FILE --read-priors FILE [--impl NAME] ..."
  putStrLn ""
  putStrLn "--efficient names a whole calculation known to run on the largest"
  putStrLn "bundled model within 8G of RAM and 10 seconds.  The second form"
  putStrLn "reaches every combination the library supports, including ones"
  putStrLn "that do not.  Under --efficient the a-la-carte flags are ignored."
  putStrLn ""
  efficient
  section "models"     modelDescriptions
  section "impls"      [ (idName d, idSummary d ++ ". Population: " ++ idPopulation d
                                     ++ ". Algorithms: " ++ idAlgorithms d ++ ".")
                       | d <- implementations ]
  section "algorithms" algorithmDescriptions
  section "orders"     orderDescriptions
  section "carriers"   carrierDescriptions
  section "decomps"    decompDescriptions
  section "connects"   connectDescriptions
  putStrLn "  --shape prints a model's class count, populations and edge arities."
  putStrLn "  --read-causal FILE --read-domain FILE solve a generated causal model, as"
  putStrLn "                Turtle, typed over the domain model in the --read-domain"
  putStrLn "                files (one, or one for each part of the domain model),"
  putStrLn "                instead of a bundled one. The Turtle carries the model,"
  putStrLn "                the populations and the correlation."
  putStrLn "  --read-annotations FILE gives the populations and arities of the causal"
  putStrLn "                     model, derived from the tangible model's (optional); without it"
  putStrLn "                     a class has its Singleton/NonSingleton bit and an edge its default arity"
  putStrLn "  --read-priors FILE gives the likelihoods, in a priors file, one layer"
  putStrLn "                (default/type/class) at a time -- see"
  putStrLn "                Spyderisk.Exchange.Priors. Required with --read-causal;"
  putStrLn "                a file stating another scale than --impl reads is"
  putStrLn "                refused, not converted."
  putStrLn "  Heap capped at 4g by default; raise it with +RTS -M8g -RTS."
  where
    section title items = do
      putStrLn (title ++ ":")
      mapM_ (\(nm, d) -> putStrLn (fill' 16 ("  " ++ nm) ++ wrap 60 d)) items
      putStrLn ""

    efficient = do
      putStrLn "efficient (--efficient NAME):"
      mapM_ one namedCalculations
      putStrLn ""
      where
        one d = do
          putStrLn ("  " ++ cdName d)
          field "params"     (cdParams d)
          field "population" (cdPop d)
          field "measured"   (cdSeen d)
        field k v = putStrLn (fill' 16 ("    " ++ k) ++ wrap 58 v)

-- | Word-wrap to at most @w@ characters per line, continuation lines indented
-- under the description column.
wrap :: Int -> String -> String
wrap w = intercalate ("\n" ++ replicate 16 ' ') . linesOf . words
  where
    linesOf []       = []
    linesOf (x : xs) = go x xs
      where
        go acc []       = [acc]
        go acc (y : ys)
          | length acc + 1 + length y <= w = go (acc ++ " " ++ y) ys
          | otherwise                      = acc : go y ys

intercalate :: String -> [String] -> String
intercalate _   []       = ""
intercalate sep (x : xs) = foldl (\a b -> a ++ sep ++ b) x xs

usage :: IO a
usage = help >> exitFailure

-- ---------------------------------------------------------------------------
-- Running one solve

-- | Parses @--order@: a fixed 'OrderPolicy', known before any network
-- exists, or 'Topological', deferred to the network 'solverWith' is handed.
orderChoiceOf :: String -> Either String OrderChoice
orderChoiceOf "min-fill"    = Right (Fixed MinFill)
orderChoiceOf "topological" = Right Topological
orderChoiceOf o             = Left ("no order " ++ o)

-- | Parses @--algorithm@ into the 'DagAlg' half of a 'SolvePolicy' -- every
-- value but @kleene@ and @triples@, which are not 'dagSolverWith'-based and
-- so are matched directly in 'solve'.
dagAlgOf :: Config -> String -> Either String DagAlg
dagAlgOf _   "junction-tree" = Right ByJunctionTree
dagAlgOf _   "elimination"   = Right ByElimination
dagAlgOf cfg "mini-bucket"   = Right (ByMiniBucket (Width (cfWidth cfg)))
dagAlgOf cfg "ijgp"          = do
  cp <- connectOf (cfConnect cfg)
  Right (ByJoinGraph (Width (cfWidth cfg)) (Budget (cfBudget cfg)) cp)
dagAlgOf _   a                = Left ("no algorithm " ++ a)

-- | Why a per-class carrier reaches only @--algorithm kleene@.
--
-- A per-class carrier keeps one value per class and the gates not yet applied
-- to them, and a gate whose parent has been projected away reads that parent
-- at \"not known to fire\".  That is exactly the condition under which V5
-- fails for it, and every algorithm here but @kleene@ breaks it by
-- construction: each projects onto separators or buckets chosen by an
-- elimination order, which need not keep a gate's parents beside it.  The
-- result would be a silent under-estimate rather than a slow or failing run,
-- so it is refused.  A fixpoint sweep recomputes a class from its own
-- parents' current beliefs and so never separates the two, which is why
-- @kleene@ is sound on it.
perClassNeedsKleene :: String -> String
perClassNeedsKleene alg =
  "a per-class carrier cannot run algorithm " ++ alg
    ++ ": it holds no joint, so a gate projected away from its own parents \
       \reads them as not-known-to-fire, and an elimination order need not \
       \keep a gate's parents beside it.  Pass --algorithm kleene."

-- | Parses @--connect@: how a split bucket's mini-buckets are rejoined.  Only
-- @--algorithm ijgp@ reads it.
connectOf :: String -> Either String ConnectPolicy
connectOf "chain" = Right ChainSiblings
connectOf "star"  = Right StarSiblings
connectOf c       = Left ("no connect " ++ c)

-- | The values, one line per class, for the chosen impl, algorithm and
-- policy -- or an error naming an unsupported combination.  A solver here is
-- always 'solverWith' at an 'OrderChoice' and a 'DagAlg' (impls prob, ordinal,
-- conc, rates, pairwise, beta), or the separate fixpoint or triple-value
-- architecture (impls ordinal/triple/conc under @kleene@, impl triple under
-- @triples@) -- see the module haddock.
-- ---------------------------------------------------------------------------
-- A model read from Turtle

-- | __A causal model read from Turtle, and a priors file, read at two scales,
-- as the four things a run needs.__
--
-- A priors file declaring another scale is __refused__ and never converted:
-- which scale a value is stated on is a statement of the file, and a
-- conversion that happens inside a reader is a conversion nobody wrote down.
-- The message names both scales, so it says which end to change.
--
-- Correlation travels with the other three: the model's own
-- @population_correlation@ statements and the priors file's @correlated@
-- statements, merged, are what 'Spyderisk.Infer.ModelInput.miCorrelated'
-- already carries, so this hands it straight on rather than defaulting it away.
fromReading :: Population p
            => (Int -> Maybe p) -> Maybe Annotations
            -> Scale i -> Scale p -> Maybe String -> CausalReading
            -> Either String (CausalModel, CausalArities, Nid 'System -> Correlation, Priors i, Grounding p, [Remark])
fromReading convert mAnn si sp mPriors cr = case reading of
  Left  ds       -> Left (renderDefects ds)
  Right (mi, rs) -> Right ( miCausal mi, miArities mi, miCorrelated mi, miPrior mi
                          , miGrounding mi, rs ++ unreadStatements mi vs )
    where
      -- The statements the lift will not read need the lift to find, so they
      -- are asked for here rather than inside the reader.  An asset's
      -- population is the case that matters: it is a natural thing to write
      -- and it does nothing.
      vs = noValues { valPopulations = miGrounding mi }
  where
    reading = case mPriors of
      Just pt -> modelInputOfReadingWith convert mAnn si sp cr pt
      Nothing -> Left [Defect 0 "" "a model read from Turtle states no \
                                   \likelihood: pass --read-priors"]


solve :: Config -> Maybe CausalReading -> Maybe String -> Maybe Annotations -> CaseStudy -> Either String (IO [String])
solve cfg mfile mpriors mann cs = case cfEfficient cfg of
  Just nm -> efficient nm
  Nothing -> alaCarte

  where

  -- A named calculation.  --width does not appear: the width IS the entry,
  -- being the dial that decides how much of the model's coupling it keeps.
  -- --budget does, being a safety limit on an iteration that converges rather
  -- than an approximation knob.
  efficient nm
    | nm `notElem` map cdName namedCalculations
    = Left ("no efficient " ++ nm ++ " -- one of: " ++ efficientNames)
  efficient "ordinal-per-class"     = Right (renderD (runSolverOn (kleeneCondensed @(LevelFac DeMorganLik) (cfBudget cfg))))
  efficient "ordinal-fixpoint"      = Right (renderD (runSolverOn (kleeneCondensed @(Tab (Lvl DeMorganLik)) (cfBudget cfg))))
  efficient "ordinal-fixpoint-flat" = Right (renderD (runSolverOn (kleeneFlat      @(Tab (Lvl DeMorganLik)) (cfBudget cfg))))
  efficient "ordinal-tree"          = Right (renderD (runSolverOn (facSolver @(Lvl DeMorganLik) (Width 4))))
  efficient "ordinal-lazy"          = Right (renderD (runSolverOn (solverWith @(Fac (Lvl DeMorganLik))
                                          "lazy propagation" (Fixed MinFill) (ByLazy Binary)
                                          (facAt (Width 4)))))
  efficient "java-triple"           = Right (renderT (runSolverOn (triples @(Triple JavaLik) (cfBudget cfg))))
  efficient "count-tree"            = Right (renderP (runSolverOn (facSolver @P (Width 4))))
  efficient nm = Left ("efficient " ++ nm ++ " is in Spyderisk.Catalogue.namedCalculations \
                       \and not in solve")

  alaCarte = case cfImpl cfg of
    "prob" -> case cfAlgorithm cfg of
      "kleene"  -> Left "algorithm kleene needs an idempotent value algebra: pass --impl ordinal"
      "triples" -> Left "algorithm triples needs impl triple"
      -- Not a DagAlg: hugin asks the carrier for division, so it is its own
      -- solver rather than a branch of 'solverWith' -- see 'Spyderisk.Infer.hugin'.
      "hugin"   -> case cfCarrier cfg of
        "plain" -> do
          oc <- orderChoiceOf (cfOrder cfg)
          Right (renderP (runSolverOn (huginWith @(Tab P) oc)))
        "bounded" -> Left "algorithm hugin needs a divisible carrier, and the \
                          \factored one has no division: pass --carrier plain"
        c         -> Left ("no carrier " ++ c)
      alg -> case cfCarrier cfg of
        "plain" -> do
          oc <- orderChoiceOf (cfOrder cfg)
          da <- dagAlgOf cfg alg
          Right (renderP (runSolverOn (solverWith @(Tab P) alg oc da id)))
        "bounded" -> do
          oc <- orderChoiceOf (cfOrder cfg)
          da <- dagAlgOf cfg alg
          Right (renderP (runSolverOn (solverWith @(Fac P) alg oc da (facAt (Width (cfWidth cfg))))))
        c -> Left ("no carrier " ++ c)

    "ordinal" -> case cfCarrier cfg of
      "bounded" -> Left "carrier bounded is defined over the probability semiring: pass --impl prob"
      "plain"   -> case cfAlgorithm cfg of
        "kleene" -> case cfDecomp cfg of
          "condensed" -> Right (renderL (runSolverOn (kleeneCondensed @(Tab Poss) (cfBudget cfg))))
          "flat"      -> Right (renderL (runSolverOn (kleeneFlat      @(Tab Poss) (cfBudget cfg))))
          d           -> Left ("no decomp " ++ d)
        "triples" -> Left "algorithm triples needs impl triple"
        "hugin"   -> Left "algorithm hugin needs a divisible value algebra, and \
                          \(max, min) has no inverse: pass --impl prob"
        alg -> do
          oc <- orderChoiceOf (cfOrder cfg)
          da <- dagAlgOf cfg alg
          Right (renderL (runSolverOn (solverWith @(Tab Poss) alg oc da id)))
      c -> Left ("no carrier " ++ c)

      -- The level FRAME: a class's state is its level, and the population is a
    -- shift on the scale rather than a weight in the semiring.  The value type
    -- every `ordinal-*` efficient entry is built on, reachable here so its
    -- width can be varied.
    "level" -> case cfAlgorithm cfg of
      "kleene" -> case cfCarrier cfg of
        "plain" -> case cfDecomp cfg of
          "condensed" -> Right (renderD (runSolverOn (kleeneCondensed @(Tab (Lvl DeMorganLik)) (cfBudget cfg))))
          "flat"      -> Right (renderD (runSolverOn (kleeneFlat      @(Tab (Lvl DeMorganLik)) (cfBudget cfg))))
          d           -> Left ("no decomp " ++ d)
        -- The same reading with no frame product anywhere: one level per
        -- class, and each edge's spread recomputed at its own effective-N.
        "per-class" -> case cfDecomp cfg of
          "condensed" -> Right (renderD (runSolverOn (kleeneCondensed @(LevelFac DeMorganLik) (cfBudget cfg))))
          "flat"      -> Right (renderD (runSolverOn (kleeneFlat      @(LevelFac DeMorganLik) (cfBudget cfg))))
          d           -> Left ("no decomp " ++ d)
        c -> Left ("impl level under kleene has no carrier " ++ c
                     ++ ": pass --carrier plain or --carrier per-class")
      "triples" -> Left "algorithm triples needs impl triple"
      "hugin"   -> Left "algorithm hugin needs a divisible value algebra, and \
                        \a level frame has no inverse: pass --impl prob"
      alg -> do
        oc <- orderChoiceOf (cfOrder cfg)
        da <- dagAlgOf cfg alg
        case cfCarrier cfg of
          "plain"   -> Right (renderD (runSolverOn (solverWith @(Tab (Lvl DeMorganLik)) alg oc da id)))
          "bounded" -> Right (renderD (runSolverOn (solverWith @(Fac (Lvl DeMorganLik)) alg oc da
                                         (facAt (Width (cfWidth cfg))))))
          "per-class" -> Left (perClassNeedsKleene alg)
          c         -> Left ("no carrier " ++ c)

    "conc" -> case cfCarrier cfg of
      "bounded" -> Left "carrier bounded is defined over the probability semiring: pass --impl prob"
      "plain"   -> case cfAlgorithm cfg of
        "kleene" -> case cfDecomp cfg of
          "condensed" -> Right (renderC (runSolverOn (kleeneCondensed @(Tab Cn) (cfBudget cfg))))
          "flat"      -> Right (renderC (runSolverOn (kleeneFlat      @(Tab Cn) (cfBudget cfg))))
          d           -> Left ("no decomp " ++ d)
        "triples" -> Left "algorithm triples needs impl triple"
        "hugin"   -> Left "algorithm hugin needs a divisible value algebra, and \
                          \(max, min) has no inverse: pass --impl prob"
        alg -> do
          oc <- orderChoiceOf (cfOrder cfg)
          da <- dagAlgOf cfg alg
          Right (renderC (runSolverOn (solverWith @(Tab Cn) alg oc da id)))
      c -> Left ("no carrier " ++ c)

    "rates" -> case cfAlgorithm cfg of
      "junction-tree" -> case cfCarrier cfg of
        "bounded" -> do
          oc <- orderChoiceOf (cfOrder cfg)
          Right (renderP (runSolverOn (solverWith @(Hyb Rates) "hybrid" oc ByJunctionTree (hybAt (Width (cfWidth cfg))))))
        "plain" -> Left "impl rates has no plain carrier: pass --carrier bounded"
        c       -> Left ("no carrier " ++ c)
      alg -> Left ("impl rates reaches only algorithm junction-tree, not " ++ alg)

    "pairwise" -> case cfAlgorithm cfg of
      "junction-tree" -> case cfCarrier cfg of
        "bounded" -> do
          oc <- orderChoiceOf (cfOrder cfg)
          Right (renderP (runSolverOn (solverWith @(Hyb Pair) "hybrid" oc ByJunctionTree (hybAt (Width (cfWidth cfg))))))
        "plain" -> Left "impl pairwise has no plain carrier: pass --carrier bounded"
        c       -> Left ("no carrier " ++ c)
      alg -> Left ("impl pairwise reaches only algorithm junction-tree, not " ++ alg)

    "beta" -> case cfAlgorithm cfg of
      "junction-tree" -> case cfCarrier cfg of
        "bounded" -> do
          oc <- orderChoiceOf (cfOrder cfg)
          Right (renderP (runSolverOn (solverWith @(Hyb Beta) "hybrid" oc ByJunctionTree (hybAt (Width (cfWidth cfg))))))
        "plain" -> Left "impl beta has no plain carrier: pass --carrier bounded"
        c       -> Left ("no carrier " ++ c)
      alg -> Left ("impl beta reaches only algorithm junction-tree, not " ++ alg)

    "triple" -> case cfAlgorithm cfg of
      "triples" -> Right (renderT (runSolverOn (triples @(Triple JavaLik) (cfBudget cfg))))
      -- The same triple as a total valuation, so the GENERIC fixpoint solver
      -- drives it in place of the bespoke sweep above.  Only the typical leg
      -- is read back: a valuation reports one value per class, where the
      -- bespoke route hands back the whole triple.
      "kleene" -> case cfCarrier cfg of
        "plain"     -> byDecomp
        "per-class" -> byDecomp
        c           -> Left ("impl triple under kleene has no carrier " ++ c
                               ++ ": pass --carrier per-class")
        where
          byDecomp = case cfDecomp cfg of
            "condensed" -> Right (renderJ (runSolverOn (kleeneCondensed @(TripleTot JavaLik) (cfBudget cfg))))
            "flat"      -> Right (renderJ (runSolverOn (kleeneFlat      @(TripleTot JavaLik) (cfBudget cfg))))
            d           -> Left ("no decomp " ++ d)
      alg -> Left ("impl triple reaches only algorithms triples and kleene, not "
                    ++ alg ++ ": it keeps one value per class and no joint, so \
                       \it has no order and no width to give an elimination \
                       \algorithm")

    impl -> Left ("no impl " ++ impl)

  -- __Grounded.__  The populations a user states are per ASSET, and generation
  -- carries them down to everything the rules create, deriving each causal
  -- edge's arity as it fires.  'Spyderisk.Likelihood.Input.Grounding.groundingByType'
  -- cannot: with no firings to read it derives no arities at all, so every
  -- edge falls back to @OneToOne@ and no @ManyToOne@ or @AnyAny@ can reach a
  -- gate whatever the model says.  See 'Test.Spyderisk.DemoPipeline.groundedOf'.
  (cm, arities, grounding) = groundedOf cs

  -- __Stated once, converted per implementation.__  The case study states one
  -- probability per domain type and a count per asset; each implementation
  -- takes them through its own input method -- 'olikOfProbability' and
  -- 'opopOf' for the ordinal family, none at all for the one that reads
  -- doubles and counts.  'priorsByType' and 'groundingOf' are the plumbing,
  -- and are the same at every implementation.
  stated  = Map.map getProbability (csExogenous cs)
  priorsF f d = priorsByType cm (f d) (Map.map f stated)
  facts   = groundingOf

  -- __Where a run's four inputs come from.__  Either the bundled case study,
  -- converted by the input method the impl names, or a causal model read from
  -- Turtle with a priors file at the two scales that impl reads -- and a file
  -- stating other scales is refused rather than converted, which is the whole
  -- of the policy.
  --
  -- Three providers because the impls use three (likelihood, population) type
  -- pairs between them.  The Java and De Morgan values are newtypes over
  -- 'Olik', so they read the same file as `ordinal` and are wrapped after.
  atProb :: Either String (CausalModel, CausalArities, Nid 'System -> Correlation, Priors Double, Grounding Int, [Remark])
  atProb = case mfile of
    Nothing -> Right (cm, arities, const Independent, priorsF id 0.5, facts id grounding, [])
    Just t  -> fromReading Just mann probability count mpriors t

  atOrdinal :: Either String (CausalModel, CausalArities, Nid 'System -> Correlation, Priors Olik, Grounding Opop, [Remark])
  atOrdinal = case mfile of
    Nothing -> Right ( cm, arities, const Independent, priorsF olikOfProbability 0.5
                     , facts opopOf grounding, [] )
    Just t  -> fromReading (Just . opopOf) mann ordinal5Lik ordinal5Pop mpriors t

  atConc :: Either String (CausalModel, CausalArities, Nid 'System -> Correlation, Priors Olik, Grounding Int, [Remark])
  atConc = case mfile of
    Nothing -> Right (cm, arities, const Independent, priorsF olikOfProbability 0.5, facts id grounding, [])
    Just t  -> fromReading Just mann ordinal5Lik count mpriors t

  renderP run = do
    (cm', ar', co', pr, g', rs) <- either die pure atProb
    mapM_ (hPutStrLn stderr . ("note: " ++) . renderRemark) rs
    let (net, back) = toNetwork cm' ar' co' pr g'
        r = run net
    reportWarnings r
    dumpResult probability back r
    pure (table "Likelihood" back net
            (\n -> printf "%.4f" (Map.findWithDefault 0 n (resValues r) :: Double)))

  renderL run = do
    (cm', ar', co', pr, g', rs) <- either die pure atOrdinal
    mapM_ (hPutStrLn stderr . ("note: " ++) . renderRemark) rs
    let (net, back) = toNetwork cm' ar' co' pr g'
        r = run net
    reportWarnings r
    dumpResult ordinal5Lik back r
    pure (table "Likelihood" back net
            (\n -> show (Map.findWithDefault (olikOfProbability 0) n (resValues r))))

  -- The level-FRAME route: a class's state is its level, so the population
  -- enters as a shift on the scale rather than as a weight in the semiring.
  -- This is the value type every `ordinal-*` efficient entry is built on,
  -- and the one --impl does not reach.
  renderD run = do
    (cm', ar', co', pr, g', rs) <- either die pure atOrdinal
    mapM_ (hPutStrLn stderr . ("note: " ++) . renderRemark) rs
    let (net, back) = toNetwork cm' ar' co' (DeMorganLik . pr) g'
        r = run net
    reportWarnings r
    dumpResult ordinal5Lik back (r { resValues = Map.map unDeMorganLik (resValues r) })
    pure (table "Likelihood" back net
            (\n -> show (unDeMorganLik (Map.findWithDefault (DeMorganLik (olikOfProbability 0)) n (resValues r)))))

  renderC run = do
    (cm', ar', co', pr, g', rs) <- either die pure atConc
    mapM_ (hPutStrLn stderr . ("note: " ++) . renderRemark) rs
    let (net, back) = toNetwork cm' ar' co' pr g'
        r = run net
    reportWarnings r
    dumpResult ordinal5Lik back r
    pure (table "Likelihood" back net
            (\n -> show (Map.findWithDefault (olikOfProbability 0) n (resValues r))))

  renderT run = do
    (cm', ar', co', pr, g', rs) <- either die pure atOrdinal
    mapM_ (hPutStrLn stderr . ("note: " ++) . renderRemark) rs
    let (net, back) = toNetwork cm' ar' co' (JavaLik . pr) g'
        r  = run net
        fl = Triple (JavaLik minBound) (JavaLik minBound) (JavaLik minBound)
    reportWarnings r
    -- A triple is three values per class and no scale writes one, so there is
    -- nothing to refuse quietly: say so.
    case cfWriteResult cfg of
      Just _  -> die "--write-result cannot write --algorithm triples: it \
                     \answers three values per class, and a result file states \
                     \one.  Use --algorithm kleene, which reports the typical \
                     \leg."
      Nothing -> pure ()
    pure (table "all / typical / any" back net (\n ->
            let t = Map.findWithDefault fl n (resValues r)
            in  show (unJavaLik (tAll t)) ++ " / " ++ show (unJavaLik (tTypical t))
                  ++ " / " ++ show (unJavaLik (tAny t))))

  -- The Java's spread model read through a valuation rather than through the
  -- bespoke sweep: one value per class, so the typical leg alone comes back.
  renderJ run = do
    (cm', ar', co', pr, g', rs) <- either die pure atOrdinal
    mapM_ (hPutStrLn stderr . ("note: " ++) . renderRemark) rs
    let (net, back) = toNetwork cm' ar' co' (JavaLik . pr) g'
        r = run net
    reportWarnings r
    dumpResult ordinal5Lik back (r { resValues = Map.map unJavaLik (resValues r) })
    pure (table "typical" back net
            (\n -> show (unJavaLik (Map.findWithDefault (JavaLik (olikOfProbability 0)) n (resValues r)))))

  -- A run that cannot get its inputs stops with a message, which is what a
  -- command-line tool should do with a file it was handed and cannot read.
  die msg = hPutStrLn stderr ("spyderisk-run: " ++ msg) >> exitFailure

  -- __What ran, for the result file.__  Not in the input by design, so this
  -- is the only place it is recorded.  The names are the flags' own, which
  -- is what makes a result reproducible from it.
  runRecord = RunRecord
    { rrAbout   = Just (maybe ("the " ++ csName cs ++ " case study") id
                          (cfReadCausal cfg))
    , rrSolver  = maybe (cfAlgorithm cfg) id (cfEfficient cfg)
    , rrCarrier = maybe (cfImpl cfg ++ "/" ++ cfCarrier cfg) (const "-")
                    (cfEfficient cfg)
    }

  -- __--write-result.__  Takes the scale the values came back on, and the map
  -- from network nodes to the classes a caller named them by; synthetic OR
  -- nodes have no name and are not written.
  dumpResult so back r = case cfWriteResult cfg of
    Nothing   -> pure ()
    Just path -> case renderDocument (writeResult so back runRecord r) of
      Left ds -> die (renderDefects ds)
      Right t -> do
        writeFile path t
        hPutStrLn stderr ("spyderisk-run: wrote " ++ path)

  reportWarnings r = do
    case resStatus r of
      Converged          -> pure ()
      BudgetExhausted n  -> hPutStrLn stderr
        ("warning: budget exhausted after " ++ show n
           ++ " iterations -- result is a lower bound")
    mapM_ (hPutStrLn stderr . ("warning: " ++) . show) (resWarnings r)

  table header back net render =
    let hdr = fill' 34 "Node" ++ header
    in  hdr : replicate 60 '-' :
        [ fill' 34 (nameOf back n) ++ render n | n <- K.allClasses net ]

  nameOf back n = case IntMap.lookup (BT.unNodeId n) back of
    Just (Nid (NodeId s)) -> s
    Nothing               -> "<synthetic:" ++ show (BT.unNodeId n) ++ ">"

-- | __What a model's populations and arities actually are__, counted from the
-- network the solvers will see.
--
-- Neither number is a modelling input: a class's population and an edge's
-- arity are both DERIVED, by the firings, from the per-asset populations the
-- case study states.  So the only way to know which population channels a
-- model opens is to count them after the fact, which is what this does.
shapeReport :: CaseStudy -> IO ()
shapeReport cs = do
  let (cm, cas, g) = groundedOf cs
      (net, _) = toNetworkIndependent cm cas
                   (\n -> getProbability (fromMaybe (Probability 0.5)
                              (Map.lookup (systemNodeType cm n) (csExogenous cs))))
                   g
      specs = [ (esMultiplicity sp, esParentPop sp, gateNodePop gt)
              | c <- K.allClasses net
              , K.Gated gt <- [K.specOf net c]
              , Combine _ sps <- [gateBody gt]
              , sp <- sps ]
      pops  = [ case K.specOf net c of { K.Input n _ -> n ; K.Gated gt -> gatePop gt }
              | c <- K.allClasses net ]
      nm a | a == OneToOne  = "OneToOne"
           | a == OneToMany = "OneToMany"
           | a == ManyToOne = "ManyToOne"
           | a == AnyAny    = "AnyAny"
           | otherwise      = "?"
      tally f xs = Map.toList (Map.fromListWith (+) [ (f x, 1 :: Int) | x <- xs ])
  putStrLn ("classes: " ++ show (length (K.allClasses net))
              ++ "   edges: " ++ show (length specs))
  putStrLn "arities:"
  mapM_ (\(k,v) -> putStrLn ("  " ++ fill' 12 k ++ show v)) (tally (\(a,_,_) -> nm a) specs)
  putStrLn "class populations:"
  mapM_ (\(k,v) -> putStrLn ("  " ++ fill' 12 (show k) ++ show v)) (tally id pops)
  putStrLn "edges by (arity, parent population):"
  mapM_ (\(k,v) -> putStrLn ("  " ++ fill' 24 (show k) ++ show v))
        (tally (\(a,np,_) -> (nm a, np)) specs)

fill' :: Int -> String -> String
fill' k s = s ++ replicate (max 1 (k - length s)) ' '

-- ---------------------------------------------------------------------------
-- Timing

-- | CPU seconds and bytes allocated forcing one action, the same measure
-- "Test.Bench" uses: stable across runs, and where a quadratic first shows up.
measure :: IO a -> IO (a, Double, Integer)
measure act = do
  performMajorGC
  a0 <- allocated_bytes <$> getRTSStats
  t0 <- getCPUTime
  a  <- act
  t1 <- getCPUTime
  a1 <- allocated_bytes <$> getRTSStats
  pure (a, fromIntegral (t1 - t0) / 1e12, fromIntegral a1 - fromIntegral a0)

-- ---------------------------------------------------------------------------

main :: IO ()
main = do
  hSetBuffering stdout LineBuffering
  args <- getArgs
  if "--help" `elem` args || "-h" `elem` args
    then help >> exitSuccess
    else pure ()
  cfg  <- maybe usage pure (parse args defaultConfig)
  case cfWriteDomain cfg of
    Nothing   -> pure ()
    Just dir -> do
      src <- either (\e -> hPutStrLn stderr (unlines e) >> exitFailure) pure
               (fromDomainModel spacesDomainFull)
      writeFile (dir ++ "/structural.hs") (renderStructural (structural src))
      writeFile (dir ++ "/causal.hs") (renderCausal (causal src))
      exitSuccess
  cs   <- maybe (do hPutStrLn stderr ("no model " ++ cfModel cfg); exitFailure)
                pure (lookup (cfModel cfg) allCaseStudies)
  if "--shape" `elem` args then shapeReport cs >> exitSuccess else pure ()

  mturtle <- case (cfReadCausal cfg, cfReadDomain cfg) of
    (Nothing, [])      -> pure Nothing
    (Just c, ds@(_:_)) -> do
      dg <- readTurtleFiles ds >>= either (die' . id) pure
      cg <- readTurtleFile c >>= either (die' . id) pure
      either (die' . renderDefects) (pure . Just) (readCausal dg cg)
    _ -> die' "--read-causal and --read-domain go together"
  let mfile = mturtle
  mpriors <- traverse readFile (cfReadPriors cfg)
  mann <- case cfReadAnnotations cfg of
    Nothing -> pure Nothing
    Just f  -> do
      txt <- readFile f
      either (die' . ((f ++ ": ") ++) . renderDefects) (pure . Just . snd) (readAnnotations txt)

  case solve cfg mfile mpriors mann cs of
    Left  err -> hPutStrLn stderr ("spyderisk-run: " ++ err) >> exitFailure
    Right act -> do
      result <- case cfTimeout cfg of
        Nothing -> Just <$> measure (evaluate . force =<< act)
        Just s  -> timeout (s * 1000000) (measure (evaluate . force =<< act))
      case result of
        Nothing -> do
          hPutStrLn stderr (printf "spyderisk-run: exceeded --timeout %ds" (fromMaybe 0 (cfTimeout cfg)))
          exitWith (ExitFailure 124)
        Just (out, secs, bytes) -> do
          let what = case cfEfficient cfg of
                Just nm -> printf "efficient=%s" nm
                Nothing -> printf "impl=%s algorithm=%s order=%s carrier=%s"
                             (cfImpl cfg) (cfAlgorithm cfg) (cfOrder cfg) (cfCarrier cfg)
          let src = fromMaybe (cfModel cfg) (cfReadCausal cfg)
          printf "\nmodel=%s %s   %.4f s   %d bytes allocated\n\n"
                 src (what :: String) secs bytes
          mapM_ putStrLn out
  where
    force xs = length (concat xs) `seq` xs
    die' msg = hPutStrLn stderr ("spyderisk-run: " ++ msg) >> exitFailure
