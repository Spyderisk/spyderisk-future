-- | __A causal model in Turtle is read as the model it states.__
--
-- The fixture is one generated causal model: the Turtle the SPARQL pipeline
-- wrote for the bundled example, with the domain model it is typed over and a
-- priors file.
--
-- @
--   T1  the declarations are the ones the mapping defines: their sizes
--   T2  the populations and the correlations are the ones the model states
--   T3  a model input is built, given a priors file
--   T4  an unnamed core predicate is reported by name
--   T5  the answers are the committed answers
-- @
--
-- T5 is the end-to-end check: reading, resolving and solving together give
-- the answers committed beside the fixture, which were first checked against
-- the answers of the pipeline this library started from. Regenerate them, after
-- a change that should move them, with
-- @SPYDERISK_UPDATE_GOLDEN=1 cabal test spyderisk-turtle-test@.
module Test.Turtle.CausalSpec (tests) where

import Data.List (isInfixOf, sort)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Environment (lookupEnv)

import qualified Math.Graph as G
import Spyderisk.Exchange
import Spyderisk.Infer
       (ModelInput(..), Result(..), kleeneCondensed, runSolver)
import Spyderisk.Infer.Solver.Translate (toNetwork)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik, Opop)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Math.TypedGraph (NodeId(..))
import Spyderisk.Model.Sort (Nid(..))
import Spyderisk.Turtle.Causal
import Spyderisk.Turtle.Graph
import Spyderisk.Turtle.Input
import Test.Harness

fixture :: FilePath -> FilePath
fixture f = "modules/turtle/test/fixtures/doors/" ++ f

loadTurtle :: IO CausalReading
loadTurtle = do
  Right d <- readTurtleFile (fixture "domain_model.ttl")
  Right c <- readTurtleFile (fixture "causal_model.ttl")
  either (fail . show) pure (readCausal d c)

-- | The model input the fixture and its priors give.
loadInput :: IO (ModelInput Olik Opop)
loadInput = do
  t <- loadTurtle
  priors <- readFile (fixture "priors.txt")
  case modelInputOfReading ordinal5Lik ordinal5Pop t priors of
    Left e        -> fail (show e)
    Right (mi, _) -> pure mi

-- | Each class's answer, one line apiece, in class order.
answers :: ModelInput Olik Opop -> [String]
answers mi =
  sort [ n ++ " " ++ show v
       | (c, v) <- Map.toList (resValues (runSolver (kleeneCondensed @(Tab Poss) 500) mi))
       , Just (Nid (NodeId n)) <- [IntMap.lookup (G.unNodeId c) back] ]
  where
    (_, back) = toNetwork (miCausal mi) (miArities mi) (miCorrelated mi) (miPrior mi) (miGrounding mi)

tests :: [Test]
tests =
  [ ( "T1 the declarations have the sizes the mapping defines", do
        t <- loadTurtle
        let d = crDeclarations t
        assertEqual "types"   33  (length (declTypes d))
        assertEqual "arrows"  44  (length (declArrows d))
        assertEqual "classes" 257 (length (declClasses d))
        assertEqual "edges"   358 (length (declEdges d))
        assertEqual "no subtyping is declared" ([], []) (declIsa d, declArrowIsa d)
    )
  , ( "T2 the populations and the correlations are the model's own", do
        t <- loadTurtle
        assertEqual "classes with a population" 228 (Map.size (crPopulations t))
        assertEqual "correlated classes" 84 (Set.size (crCorrelated t))
        assertEqual "a threat is a singleton here"
          (Just Singleton) (Map.lookup "S.F.S.1-Office" (crPopulations t))
    )
  , ( "T3 a model input is built, given a priors file", do
        mi <- loadInput
        assertBool "it has classes" (length (answers mi) > 100)
    )
  , ( "T4 a core predicate the mapping does not name is reported by name", do
        t <- loadTurtle
        assertEqual "the fixture uses only named predicates" [] (crUnread t)
        let extra = fromTriples
              [ (Iri "urn:x", "http://ontology.spyderisk.org/ns/core#role_has_causes", Iri "urn:y") ]
        Right d <- readTurtleFile (fixture "domain_model.ttl")
        case readCausal d extra of
          Right r -> assertBool "reported" ("role_has_causes" `isInfixOf` concat (crUnread r))
          Left e  -> assertBool ("unexpected defect: " ++ show e) False
    )
  , ( "T5 the answers are the committed answers", do
        mi <- loadInput
        let got = unlines (answers mi)
        update <- lookupEnv "SPYDERISK_UPDATE_GOLDEN"
        case update of
          Just _  -> writeFile (fixture "answers.txt") got
          Nothing -> do
            want <- readFile (fixture "answers.txt")
            assertEqual (fixture "answers.txt" ++ " is stale") want got
    )
  ]
