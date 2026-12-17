{-# LANGUAGE PatternSynonyms #-}

-- | __The populations and arities of the causal model follow from the
-- tangible model's, on either engine's file.__
--
-- @
--   A1  the annotations file is written and read back, and its mistakes refused
--   A2  the populations file is read, and its mistakes refused
--   A3  the SPARQL engine's causal model and the Haskell engine's are annotated
--       with the same populations and the same arities, though they name a
--       threat class differently
--   A4  a few of the values are the ones the model states
--   A5  read with its annotations, the two files give the same answers
--   A6  a class the populations file leaves out, or names wrongly, is refused
--   A7  the names the writer reports are the names it writes
-- @
--
-- A5 is the end-to-end check on the probability scale, where the answer depends
-- on how many instances a class stands for and on how an edge is wired.
module Test.Turtle.AnnotateSpec (tests) where

import Data.List (isPrefixOf, isSuffixOf, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import qualified Math.Graph as G
import qualified Data.IntMap.Strict as IntMap
import Spyderisk.Domain.Build (toDomainModel)
import Spyderisk.Domain.Load (loadCausalSource, loadStructuralSource)
import qualified Spyderisk.Domain.Source as S
import Spyderisk.Exchange
import Spyderisk.Infer (ModelInput(..), Result(..), junctionTree, runSolver)
import Spyderisk.Infer.Solver.Translate (toNetwork)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Model.Domain (DomainModel)
import Spyderisk.Model.Generate (generateCausalModelWide)
import Spyderisk.Model.Arity (noRelationArities)
import Spyderisk.Turtle.Annotate (annotate)
import Spyderisk.Turtle.Annotations
import Spyderisk.Turtle.Causal (CausalReading, readCausal)
import Spyderisk.Turtle.Engine (causalStep)
import Spyderisk.Turtle.Graph
import Spyderisk.Turtle.Input (modelInputOfReadingWith)
import Spyderisk.Turtle.Model (TangibleReading(..), readTangible)
import Spyderisk.Turtle.Populations
import Spyderisk.Turtle.Write (CausalNames(..), causalNames, causalTriples)
import Spyderisk.Vocab.Cardinality (pattern OneToMany, pattern OneToOne, pattern ManyToOne)
import Test.Harness

domainDir :: FilePath
domainDir = "system_modeler/examples/domains/base_model_1.8/"

corpus :: FilePath -> FilePath
corpus n = "modules/turtle/test/fixtures/corpus/" ++ n ++ "/"

loadModel :: IO DomainModel
loadModel = do
  sp <- loadStructuralSource (domainDir ++ "haskell/structural.hs") >>= either fail pure
  cp <- loadCausalSource (domainDir ++ "haskell/causal.hs") >>= either fail pure
  either (fail . unlines) pure (toDomainModel (S.DomainSource "domain" sp cp))

graphOf :: FilePath -> IO Graph
graphOf f = readTurtleFile f >>= either fail pure

domainGraph :: IO Graph
domainGraph = readTurtleFiles
  [ domainDir ++ "structural_domain_model.ttl", domainDir ++ "causal_domain_model.ttl" ]
  >>= either fail pure

-- | What the modeller stated about a corpus model: its populations file, or
-- nothing where it has none.
statedFor :: String -> IO Populations
statedFor name = do
  let f = corpus name ++ "populations.txt"
  txt <- readFile f
  either (fail . renderDefects) pure (readPopulations txt)

-- | The two engines' causal files for a corpus model: the SPARQL one recorded
-- beside the model, and the Haskell one written now.
bothFiles :: DomainModel -> String -> IO (Graph, Graph, Graph)
bothFiles dm name = do
  s  <- graphOf (corpus name ++ "fuseki-structural.ttl")
  sp <- graphOf (corpus name ++ "fuseki-causal.ttl")
  hs <- either fail pure (causalStep dm s) >>= either fail pure . readTurtleText
  pure (s, sp, hs)

annotated :: DomainModel -> Graph -> Populations -> Graph -> Graph -> IO Annotations
annotated dm dg po s c = either (fail . renderDefects) (pure . fst) (annotate dm dg s po c)

-- The values of a map, sorted: what two engines must agree on when they cannot
-- agree on the names.
values :: Ord v => Map.Map k v -> [v]
values = sort . Map.elems

-- | The answers a causal file gives, read with its annotations, as sorted
-- values (the names differ between engines).
answersOf :: Graph -> Graph -> Annotations -> IO [Double]
answersOf dg cg an = do
  reading <- either (fail . renderDefects) pure (readCausal dg cg)
  mi <- inputOf reading an
  let (_, back) = toNetwork (miCausal mi) (miArities mi) (miCorrelated mi) (miPrior mi) (miGrounding mi)
      r = runSolver (junctionTree @(Tab P)) mi
  pure (sort [ v | (c, v) <- Map.toList (resValues r), Just _ <- [IntMap.lookup (G.unNodeId c) back] ])

inputOf :: CausalReading -> Annotations -> IO (ModelInput Double Int)
inputOf reading an =
  case modelInputOfReadingWith Just (Just an) probability count reading priors of
    Left e        -> fail (renderDefects e)
    Right (mi, _) -> pure mi
  where
    priors = unlines [ "spyderisk-priors 1", "scale likelihood probability", "prior default 0.3" ]

-- | The cases above.
tests :: [Test]
tests =
  [ ( "A1 the annotations file round-trips, and its mistakes are refused", do
        let an = Annotations (Map.fromList [("Office-Fire", 3), ("Street-Fire", 1)])
                             (Map.fromList [("causedBy__A__B", ManyToOne)])
        txt <- either (fail . renderDefects) pure (renderDocument (writeAnnotations (Just "x") an))
        case readAnnotations txt of
          Right (about, an') -> do
            assertEqual "about" (Just "x") about
            assertEqual "the statements" an an'
          Left e -> assertBool (renderDefects e) False
        let refused what t = assertBool (what ++ " is refused")
              (either (const True) (const False) (readAnnotations t))
            hdr = "spyderisk-annotations 1\n"
        refused "a population scale that is not count" (hdr ++ "scale population ordinal5\n")
        refused "a population of 0" (hdr ++ "population A 0\n")
        refused "an unknown arity" (hdr ++ "arity e Some\n")
        refused "a name twice" (hdr ++ "population A 1\npopulation A 2\n")
        refused "an unknown keyword" (hdr ++ "pop A 1\n")
        refused "no header" "population A 1\n"
    )
  , ( "A2 the populations file is read, and its mistakes refused", do
        po <- statedFor "many-offices"
        assertEqual "populations" (Map.fromList [("Office", 3), ("Street-Office", 3)]) (poPopulations po)
        assertEqual "arities" (Map.fromList [("Street-Office-from-Street", ManyToOne)]) (poArities po)
        let refused what t = assertBool (what ++ " is refused")
              (either (const True) (const False) (readPopulations t))
        refused "a population of 0" "spyderisk-populations 1\npopulation A 0\n"
        refused "an unknown arity" "spyderisk-populations 1\narity R Some\n"
        refused "a name twice" "spyderisk-populations 1\npopulation A 1\npopulation A 2\n"
        refused "no header" "population A 1\n"
    )
  , ( "A3 the two engines' files get the same populations and the same arities", do
        dm <- loadModel
        dg <- domainGraph
        po <- statedFor "many-offices"
        (s, sparql, haskell) <- bothFiles dm "many-offices"
        a1 <- annotated dm dg po s sparql
        a2 <- annotated dm dg po s haskell
        assertEqual "populations" (values (anPopulations a1)) (values (anPopulations a2))
        assertEqual "arities" (values (anArities a1)) (values (anArities a2))
        assertBool "there are some" (not (Map.null (anPopulations a1)) && not (Map.null (anArities a1)))
    )
  , ( "A4 the values are the ones the model states", do
        dm <- loadModel
        dg <- domainGraph
        po <- statedFor "many-offices"
        (s, sparql, _) <- bothFiles dm "many-offices"
        an <- annotated dm dg po s sparql
        let pop k = Map.lookup k (anPopulations an)
            arityOf pre tgt = [ a | (e, a) <- Map.toList (anArities an)
                                  , pre `isPrefixOf` e, tgt `isSuffixOf` e ]
        assertEqual "three offices" (Just 3) (pop "Office-Fire")
        assertEqual "one street" (Just 1) (pop "Street-Fire")
        assertEqual "a threat of the street is one" (Just 1) (pop "S.F.S.1-Street")
        assertEqual "a threat of an office is three" (Just 3) (pop "S.F.S.1-Office")
        assertEqual "the street's property feeds every intrusion threat of its offices"
          [OneToMany] (nubSorted (arityOf "causedBy__S.P.SBPS.3" "__Street-Inaccessible"))
        assertEqual "an office's own property feeds its own threat"
          [OneToOne] (nubSorted (arityOf "causedBy__S.F.S.1-Office" "__Office-OccupantTW"))
    )
  , ( "A5 read with its annotations, the two engines' files give the same answers", do
        dm <- loadModel
        dg <- domainGraph
        po <- statedFor "many-offices"
        (s, sparql, haskell) <- bothFiles dm "many-offices"
        a1 <- annotated dm dg po s sparql
        a2 <- annotated dm dg po s haskell
        v1 <- answersOf dg sparql a1
        v2 <- answersOf dg haskell a2
        assertEqual "how many classes are answered" (length v1) (length v2)
        assertBool "within 1e-9" (and (zipWith (\x y -> abs (x - y) < 1e-9) v1 v2))
        vFlat <- answersOf dg sparql a1 { anArities = Map.map (const OneToOne) (anArities a1) }
        assertBool "the arities matter: every edge one-to-one gives other answers" (vFlat /= v1)
    )
  , ( "A6 a class left out, or named wrongly, is refused", do
        dm <- loadModel
        dg <- domainGraph
        (s, sparql, _) <- bothFiles dm "many-offices"
        let refuses po = either (const True) (const False) (annotate dm dg s po sparql)
        assertBool "a non-singleton class with no population"
          (refuses (Populations (Map.fromList [("Street-Office", 3)]) Map.empty))
        assertBool "a population for a class that is not there"
          (refuses (Populations (Map.fromList [("Office", 3), ("Street-Office", 3), ("Nowhere", 2)]) Map.empty))
        assertBool "an arity on a class that is not a relation"
          (refuses (Populations (Map.fromList [("Office", 3), ("Street-Office", 3)])
                                (Map.fromList [("Office", OneToOne)])))
        assertBool "a population on a relation"
          (refuses (Populations (Map.fromList [("Office", 3), ("Street-Office", 3), ("Street-Office-to-Office", 3)]) Map.empty))
        assertBool "an incoherent pair: three offices, two doors, one door each"
          (refuses (Populations (Map.fromList [("Office", 3), ("Street-Office", 2)])
                                (Map.fromList [("Street-Office-to-Office", OneToOne)])))
    )
  , ( "A7 the names the writer reports are the names it writes", do
        dm <- loadModel
        s  <- graphOf (corpus "many-offices" ++ "fuseki-structural.ttl")
        r  <- either (fail . renderDefects) pure (readTangible dm s)
        (full, _, _) <- either (fail . show) pure (generateCausalModelWide dm noRelationArities (trModel r))
        let names = causalNames dm s full
            subjects = Set.fromList [ i | (Iri i, _, _) <- triplesOf (fromTriples (causalTriples dm s full Map.empty)) ]
        assertEqual "every class it names is a subject of the triples" []
          [ i | i <- Map.elems (cnClasses names), not (Set.member i subjects) ]
        assertBool "and there are some" (not (Map.null (cnClasses names)) && not (null (cnEdges names)))
    )
  ]
  where
    nubSorted = Set.toList . Set.fromList
