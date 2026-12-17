-- | __The two engines, on the same inputs.__
--
-- Each model of the corpus is run through the Haskell engine here, in-process,
-- and compared with what the SPARQL pipeline wrote for it, recorded beside the
-- model (@fuseki-structural.ttl@, @fuseki-causal.ttl@; @refresh-corpus.sh@
-- regenerates them).
--
-- @
--   K1  the structural models are the same model, for every model
--   K2  the causal models differ in exactly the known ways, for every model
--   K3  every rule of the bundled domain fires somewhere in the corpus
--   K4  the Haskell model holds as many control strategies as the SPARQL one has
--       classes: one for each asset and kind
--   K5  a strategy is as big as its asset, and its edges are wired like the
--       edges to that asset's other properties
-- @
--
-- K2 pins the differences, class kind by class kind, and where none are known
-- it requires the two models to be isomorphic. The SPARQL rules are the V1.8
-- set, changed only to read the type hierarchy from the domain graph. There is
-- no known difference: the rules that need at least one instance of a non-unique
-- role (@E.D.BnS.0@, @S.D.nBPS.0@, @S.C.SBSmE.3@) carry a @Require@ in the
-- Haskell domain, as the SPARQL patterns require it, and the one with an
-- optional role (@S.IS.BPSoB.8@) does not.
--
-- The comparison is of classes by type and edges by kind. It does not look at
-- which role of a threat carries a cause, at a role's name or its uniqueness,
-- or at the property the optional exit role of @S.IS.BPSoB.8@ induces.
--
-- A control strategy is one for each asset and kind, in both models: the street
-- of a street with two offices has one @PolicedOutside@, used by both threats
-- that start there (K4). It is as big as the asset behind its control and wired
-- to its threats as any property of that asset is (K5).
--
-- Everything else agrees, including the @Policed@ controls and their blockers
-- (which the Haskell domain once lacked) and the cardinality of every class the
-- rules create, which for @many-offices@ is a population derived two ways.
module Test.Turtle.CorpusSpec (tests) where

import Control.Monad (forM_)
import Data.List (isInfixOf, nub, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Isomorphism (Difference(..), Verdict(..))
import Math.TypedGraph (EdgeId(..), NodeId(..), qArrows, qObjects, tgBase)
import Spyderisk.Model.Arity (noRelationArities)
import Spyderisk.Model.Compare (typeName)
import Spyderisk.Model.Generate (generateCausalModelWide, generateStructuralModel)
import Spyderisk.Likelihood.Input.Grounding (fanIn, groundWith, populationOf)
import Spyderisk.Model.Sort (Eid(..), Nid(..))
import qualified Spyderisk.Vocab.Cardinality as V
import Spyderisk.Model.System (systemEdgeType, systemNodeType)
import Spyderisk.Turtle.Model (TangibleReading(..), readTangible)
import Spyderisk.Domain.Build (toDomainModel)
import Spyderisk.Domain.Load (loadDomainSource)
import Spyderisk.Exchange.Model (Declarations(..))
import Spyderisk.Model.Domain (DomainModel)
import Spyderisk.Turtle.Causal (Cardinality(..), CausalReading(..), readCausal)
import Spyderisk.Turtle.Compare
import Spyderisk.Turtle.Engine
import Spyderisk.Turtle.Graph
import Test.Harness

domainDir :: FilePath
domainDir = "system_modeler/examples/domains/base_model_1.8/"

corpus :: FilePath -> FilePath
corpus n = "modules/turtle/test/fixtures/corpus/" ++ n ++ "/"

loadModel :: IO DomainModel
loadModel = do
  src <- loadDomainSource "base_model_1.8" (domainDir ++ "haskell/structural.hs") (domainDir ++ "haskell/causal.hs")
           >>= either fail pure
  either (fail . unlines) pure (toDomainModel src)

graphOf :: FilePath -> IO Graph
graphOf f = readTurtleFile f >>= either fail pure

-- | The domain model: its structural and its causal part, as one graph.
domainGraph :: IO Graph
domainGraph = readTurtleFiles
  [ domainDir ++ "structural_domain_model.ttl", domainDir ++ "causal_domain_model.ttl" ]
  >>= either fail pure

-- | What a verdict says differs: (count on the SPARQL side, count on the
-- Haskell side, the class kind), sorted.
differences :: Verdict -> [(Int, Int, String)]
differences (Different ds) = sort [ (dLeft d, dRight d, filter (/= '"') (concat (dLabels d))) | d <- ds ]
differences _              = []

isIso :: Verdict -> Bool
isIso (Isomorphic _) = True
isIso _              = False

verdictKind :: Verdict -> String
verdictKind (Isomorphic _) = "isomorphic"
verdictKind NoBijection    = "no bijection"
verdictKind (Different _)  = "different"

-- | The Haskell engine's two steps on a model, as graphs.
runHaskell :: DomainModel -> FilePath -> IO (Graph, Graph)
runHaskell dm name = do
  t <- graphOf (corpus name ++ "tangible_model.ttl")
  s <- either fail pure (structuralStep dm t) >>= either fail pure . readTurtleText
  c <- either fail pure (causalStep dm s) >>= either fail pure . readTurtleText
  pure (s, c)

known :: [(String, [(Int, Int, String)])]
known =
  [ ("one-space",          [])
  , ("street-office",      [])
  , ("many-offices",       [])
  , ("street-two-offices", [])
  , ("plain-wall",         [])
  , ("doors",              [])
  ]

tests :: [Test]
tests =
  [ ( "K1 the structural models are the same model", do
        dm <- loadModel
        forM_ known $ \(name, _) -> do
          (s, _) <- runHaskell dm name
          f <- graphOf (corpus name ++ "fuseki-structural.ttl")
          case compareStructural dm f s of
            Right (Isomorphic _) -> pure ()
            other -> assertBool (name ++ ": " ++ show other) False
    )
  , ( "K2 the causal models differ in exactly the known ways", do
        dm <- loadModel
        d  <- domainGraph
        forM_ known $ \(name, expected) -> do
          (_, c) <- runHaskell dm name
          f <- graphOf (corpus name ++ "fuseki-causal.ttl")
          case compareCausal d f c of
            Left e  -> assertBool (name ++ ": " ++ show e) False
            Right v -> do
              assertEqual name (sort expected) (differences v)
              assertBool (name ++ ": " ++ show (verdictKind v) ++ ", not a verdict that names the differences")
                         (null expected == isIso v)
    )
  , ( "K3 every rule of the domain fires somewhere in the corpus", do
        d <- domainGraph
        fired <- fmap concat $ mapM (\(name, _) -> do
                   f <- graphOf (corpus name ++ "fuseki-causal.ttl")
                   r <- either (fail . show) pure (readCausal d f)
                   pure [ ty | (_, ty) <- declClasses (crDeclarations r) ]) known
        let threats = [ "B.C.SBS.8", "B.IS.BnUS.8", "E.D.BnS.0", "E.D.SPES.6", "S.C.SBSmE.3"
                      , "S.D.nBPS.0", "S.E.pBPS.9", "S.F.S.1", "S.F.SBS.0", "S.IS.BPSoB.8", "S.P.SBPS.3" ]
        assertEqual "the threat types never produced" [] [ t | t <- threats, t `Set.notMember` Set.fromList fired ]
    )
  , ( "K4 the Haskell model has a control strategy for each asset and kind", do
      -- The minimal model: a street with two offices.  The street is the
      -- outside of two B.C.SBS.8 threats, and each of the two doors is used by
      -- three rules that want a FireEscape strategy.
      dm <- loadModel
      t  <- graphOf (corpus "street-two-offices" ++ "tangible_model.ttl")
      r  <- either (fail . show) pure (readTangible dm t)
      (sm, _) <- either (fail . show) pure (generateStructuralModel dm noRelationArities (trModel r))
      (full, _, _) <- either (fail . show) pure (generateCausalModelWide dm noRelationArities sm)
      let inMemory ty = length [ () | NodeId n <- Set.toList (qObjects (tgBase full))
                                    , let Nid (NodeId t') = systemNodeType full (Nid (NodeId n))
                                    , typeName t' == ty ]
          kinds = ["FireEscape", "LockedDoor", "PolicedInside", "PolicedOutside", "SprinklerSystem"]
      d <- domainGraph
      f <- graphOf (corpus "street-two-offices" ++ "fuseki-causal.ttl")
      sparql <- either (fail . show) pure (readCausal d f)
      let classesOf ty = length [ () | (_, t') <- declClasses (crDeclarations sparql), t' == ty ]
      assertEqual "the same strategies in the model in memory as in the SPARQL pipeline's"
        [ (ty, classesOf ty) | ty <- kinds ]
        [ (ty, inMemory ty) | ty <- kinds ]
      assertEqual "which is one for each asset" [2, 2, 3, 3, 2] [ inMemory ty | ty <- kinds ]
    )
  , ( "K5 a strategy is as big as its asset and wired like its asset's properties", do
      -- Street one, offices many.  The street's strategy is one, an office's is
      -- many; and a strategy is shared by several threat instances, so the edge
      -- from a threat to it is not one-to-one.
      dm <- loadModel
      t  <- graphOf (corpus "many-offices" ++ "tangible_model.ttl")
      r  <- either (fail . show) pure (readTangible dm t)
      (sm, _) <- either (fail . show) pure (generateStructuralModel dm noRelationArities (trModel r))
      (full, recipes, arities) <- either (fail . show) pure (generateCausalModelWide dm noRelationArities sm)
      let start = Map.fromList
            [ (Nid (NodeId n), case c of Singleton -> V.One; NonSingleton -> V.Many)
            | (n, c) <- Map.toList (trPopulations r) ]
      pops <- either (fail . show) pure (groundWith recipes start)
      let strategies ty = [ n | NodeId n <- Set.toList (qObjects (tgBase full))
                              , let Nid (NodeId t') = systemNodeType full (Nid (NodeId n))
                              , typeName t' == ty ]
          size n = populationOf pops (Nid (NodeId n))
      assertEqual "PolicedOutside: the street's is one, the office's many"
        [V.One, V.Many] (sort (map size (strategies "PolicedOutside")))
      assertEqual "PolicedInside: the same"
        [V.One, V.Many] (sort (map size (strategies "PolicedInside")))
      let edgesOf p = [ show a | (e, a) <- Map.toList arities
                               , let Eid (EdgeId x) = systemEdgeType full e
                               , "policed" `isInfixOf` x, p ("hasControl" `isInfixOf` x) ]
      assertEqual "four edges from threats to strategies, none of them one-to-one"
        (replicate 4 "OneToMany") (edgesOf not)
      -- Each strategy has one control, on the asset it is as big as, so each
      -- control instance has a strategy instance to itself.
      assertEqual "four edges from controls to strategies, each one-to-one"
        (replicate 4 "OneToOne") (edgesOf id)
    )
  , ( "N1 collapsing exchangeable doors into a class does not change what a threat sees", do
      -- One street, one office, three doors: as one class of three, or as three
      -- classes of one.  Every threat of "spread of criminal control" has, as
      -- causes, the Accessible of its door and the CriminalAccess of every
      -- entrance of the office, so three of the second and one of the first,
      -- however the doors are stated.  The count a class's arity and
      -- populations give must be the count the explicit model has.
      dm <- loadModel
      let seen name = do
            t <- graphOf ("modules/turtle/test/fixtures/collapse/" ++ name ++ ".ttl")
            r <- either (fail . show) pure (readTangible dm t)
            (sm, _) <- either (fail . show) pure (generateStructuralModel dm noRelationArities (trModel r))
            (full, recipes, arities) <- either (fail . show) pure (generateCausalModelWide dm noRelationArities sm)
            let start = Map.fromList
                  [ (Nid (NodeId n), case c of Singleton -> 1; NonSingleton -> 3 :: Int)
                  | (n, c) <- Map.toList (trPopulations r) ]
            pops <- either (fail . show) pure (groundWith recipes start)
            let pop n = populationOf pops (Nid (NodeId n))
                perThreat kind = nub
                  [ sum [ maybe 1 (\a -> fanIn a (pop c) (pop t)) (Map.lookup (Eid e) arities)
                        | (e, (NodeId t', NodeId c)) <- Map.toList (qArrows (tgBase full))
                        , t' == t
                        , let Eid (EdgeId x) = systemEdgeType full (Eid e), kind `isInfixOf` x ]
                  | NodeId t <- Set.toList (qObjects (tgBase full))
                  , let Nid (NodeId ty) = systemNodeType full (Nid (NodeId t))
                  , typeName ty == "S.C.SBSmE.3" ]
            pure (perThreat "SBSmE3-criminalAccess", perThreat "SBSmE3-accessible")
      (cExit, cDoor) <- seen "collapsed"
      (uExit, uDoor) <- seen "uncollapsed"
      assertEqual "uncollapsed: every threat has the three entrances' CriminalAccess" [3] uExit
      assertEqual "collapsed: the same" [3] cExit
      assertEqual "uncollapsed: and its own door's Accessible" [1] uDoor
      assertEqual "collapsed: the same" [1] cDoor
    )
  ]
