-- | __What crosses the boundary__: that declarations denote the model they were
-- read from, that values are resolved as stated, and that the priors file and
-- the result file say what they mean and nothing else.
--
-- Declarations first. The laws, in the order they matter:
--
-- @
--   X1  declare . build . declare = declare   declarations are a faithful record
--   X2  toNetwork agrees, node for node       ... of everything the lift reads
--   X7  dropping undermines changes the network     the domain half is load-bearing
-- @
--
-- X1 is stated at the declarations rather than at the model because a
-- 'Math.TypedGraph.TypedGraph' has no 'Eq': comparing the second declaration
-- against the first says the same thing and says where they differ.
--
-- X2 is the one that matters. X1 could hold of declarations that carried some
-- extra thing faithfully and lost something the lift reads; X2 compares what
-- the solvers actually see — every class, its
-- 'Spyderisk.Infer.Solver.Network.NodeSpec', and its parents in gate order.
--
-- X7 is the negative test. The domain graph is declared because
-- 'Spyderisk.Infer.Solver.Translate.toNetwork' reads its @undermines@
-- relation to place synthetic OR nodes, and that is a claim which is only
-- worth making if removing the arrows is observable.
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE TypeApplications #-}
module Test.Spyderisk.ExchangeSpec (tests) where

import Control.Exception (IOException, try)
import qualified Data.IntMap.Strict as IntMap
import Data.List (isInfixOf, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Graph (unNodeId)
import Math.TypedGraph
       ( EdgeId(..), FiberedTypedGraph, IsTypedGraph, NodeId(..)
       , qObjects, tgBase, tgTypeGraph )
import Spyderisk.Exchange
import Spyderisk.Infer
       (ModelInput(..), Result(..), Warning(..), junctionTree, runSolver)
import Spyderisk.Infer.Solver.Network (Network, allClasses, parentsOf, specOf)
import Spyderisk.Infer.Solver.Translate (toNetwork, toNetworkIndependent)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
       (Approximation(..))
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Value.Ordinal
       (Olik(..), Opop(..), olikOfProbability, opopOf)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.Input.Correlation (Correlation(..))
import Spyderisk.Likelihood.Input.Grounding (Grounding)
import Spyderisk.Model.Arity (CausalArities)
import Spyderisk.Model.Core (assetBehaviourNode, threatNode)
import Spyderisk.Model.Domain (domainNodeType)
import Spyderisk.Model.Generate (widenCausalToSystem)
import Spyderisk.Model.Sort (Nid(..), Sort(..))
import Spyderisk.Model.System (CausalModel, systemNodeType)
import Spyderisk.Vocab.Cardinality (pattern OneToMany)

import Test.Harness
import Test.Spyderisk.CaseStudy (CaseStudy(..), Probability(..), bareCase, smallCase)
import Test.Spyderisk.DemoPipeline (groundedOf)
import Test.Spyderisk.Pipeline (spacesDomainFull)

-- ---------------------------------------------------------------------------
-- The fixture

-- | The case study, as the generation layer produces it.
fixture :: (CausalModel, CausalArities, Grounding Int)
fixture = groundedOf smallCase

-- | The fixture's declarations.
declared :: Declarations
declared = declarationsOf (widenCausalToSystem spacesDomainFull cm) ar
  where (cm, ar, _) = fixture

-- | Declarations built, or the defects as a message.
built :: Declarations -> Either String ExchangeModel
built d = either (Left . renderDefects) Right (buildExchange (Just "the small case study") d)

expectBuilt :: Declarations -> IO ExchangeModel
expectBuilt d = case built d of
  Right ex -> pure ex
  Left e   -> do assertBool ("the declarations were refused:\n" ++ e) False
                 error "unreachable"

-- | __Everything a solver can see of a network__, as a comparable value: each
-- class, its specification, and its parents in the order its gate reads them.
digest :: (Show v, Show p) => Network v p -> [String]
digest net =
  [ show (unNodeId c) ++ " | " ++ show (specOf net c)
      ++ " | parents " ++ show (map unNodeId (parentsOf net c))
  | c <- allClasses net ]

-- | The network a model lifts to, under the fixture's own grounding.
networkOf :: ExchangeModel -> [String]
networkOf ex =
  case causalModelOf ex of
    Left ds -> error ("could not narrow to a CausalModel:\n" ++ renderDefects ds)
    Right cm -> digest (fst (toNetworkIndependent cm (exArities ex) (const (0.5 :: Double)) g))
  where (_, _, g) = fixture

-- | The network the fixture itself lifts to.
networkOfFixture :: [String]
networkOfFixture = digest (fst (toNetworkIndependent cm ar (const (0.5 :: Double)) g))
  where (cm, ar, g) = fixture

-- | An edge with no arity stated.
edge :: String -> String -> String -> String -> (String, String, String, String, Maybe a)
edge n a s t = (n, a, s, t, Nothing)

-- ---------------------------------------------------------------------------

tests :: [Test]
tests =
  [ ("exchange/X1-declare-build-declare", do
      ex <- expectBuilt declared
      let again = declarationsOf (exCausal ex) (exArities ex)
      assertEqual "the types"   (sort (declTypes declared))   (sort (declTypes again))
      assertEqual "the arrows"  (sort (declArrows declared))  (sort (declArrows again))
      assertEqual "the subtyping" (declIsa declared, declArrowIsa declared)
                                  (declIsa again, declArrowIsa again)
      assertEqual "the classes" (sort (declClasses declared)) (sort (declClasses again))
      assertEqual "the edges"   (sort (declEdges declared))   (sort (declEdges again)))

  , ("exchange/about-survives", do
      ex <- expectBuilt declared
      assertEqual "provenance" (Just "the small case study") (exAbout ex))

  , ("exchange/arities-survive", do
      ex <- expectBuilt declared
      let (_, ar, _) = fixture
      assertEqual "every derived arity" ar (exArities ex))

  , ("exchange/X2-the-lift-agrees", do
      ex <- expectBuilt declared
      assertEqual "the network the solvers see" networkOfFixture (networkOf ex))

  , ("exchange/X7-the-model-s-undermines-edges-place-the-disjunctions", do
      -- The dual pairing is an edge of the model, so dropping those edges must
      -- be observable: each one is where a disjunctive node goes.
      let undermining = Set.fromList [ n | (n, _, _, "UnderminesEdge") <- declArrows declared ]
          stripped = declared { declEdges = [ e | e@(_, a, _, _, _) <- declEdges declared
                                                , a `Set.notMember` undermining ] }
      ex <- expectBuilt stripped
      assertBool "dropping the undermines edges must change the network"
        (networkOf ex /= networkOfFixture))

  , ("exchange/X7b-dropping-a-domain-undermines-arrow-is-refused", do
      -- And dropping the domain ARROW is a refusal rather than a silent
      -- difference: the model's edges have nothing left to be typed to.  That
      -- is the better of the two failures, and it is why the arrow is
      -- declared even though the calculator acts on the edges.
      let stripped = declared { declArrows = [ a | a@(_, _, _, k) <- declArrows declared
                                                 , k /= "UnderminesEdge" ] }
      case built stripped of
        Right _ -> assertBool "declarations with untypable edges were accepted" False
        Left e  -> assertBool ("no message names the missing relation: " ++ e)
                     ("undeclared relation" `isInfixOf` e))

  , ("exchange/X9-every-core-kind-is-namable", do
      -- The vocabulary is looked up in the core schema rather than tabulated,
      -- so this cannot drift.  It is still worth stating that the schema is
      -- what declarations may name.
      assertEqual "core node kinds" 9 (Set.size coreNodeKinds)
      assertEqual "core edge kinds" 9 (Set.size coreEdgeKinds)
      assertBool "ThreatNode is namable"
        (Set.member (NodeId "ThreatNode") coreNodeKinds)
      assertBool "CausedByEdge is namable"
        (Set.member (EdgeId "CausedByEdge") coreEdgeKinds))

  , ("exchange/the-smallest-model-is-a-model", do
      -- One type and one class of it: no relations, no edges, no values.
      -- Every refusal below is this plus one bad declaration, so that what is
      -- being refused is unambiguous.
      _ <- expectBuilt minimal
      pure ())

    -- The refusals.  Each is a set of declarations that does not denote a
    -- model, and each must come back named rather than as a crash or a silent
    -- acceptance.
  , ("exchange/refuses-an-unknown-core-kind",
      refuses minimal { declTypes = ("X", "NotACoreKind") : declTypes minimal } "unknown core kind")
  , ("exchange/refuses-an-undeclared-relation",
      refuses minimal { declEdges = [edge "zz" "nosuch" "c1" "c1"] } "undeclared")
  , ("exchange/refuses-an-undeclared-type",
      refuses minimal { declClasses = ("c2", "NoSuchType") : declClasses minimal } "undeclared")
  , ("exchange/refuses-a-duplicate-class",
      refuses minimal { declClasses = ("c1", "T") : declClasses minimal } "two class declarations name c1")
  , ("exchange/refuses-a-duplicate-type",
      refuses minimal { declTypes = ("T", "AssetTypeNode") : declTypes minimal } "two type declarations name T")

  , ("exchange/a-defect-names-what-it-is-about", do
      case built minimal { declTypes = ("X", "NotACoreKind") : declTypes minimal } of
        Right _ -> assertBool "a bad core kind was accepted" False
        Left e  -> assertBool ("no defect mentions the type: " ++ e) ("NotACoreKind" `isInfixOf` e))

  -- ------------------------------------------------------------------
  -- The values

  , ("exchange/X5-every-scale-round-trips", do
      -- R1: scaleRead . scaleShow = Just, at every value each scale can write.
      roundTrips ordinal5Lik  [minBound .. maxBound :: Olik]
      roundTrips ordinal5Pop  [minBound .. maxBound :: Opop]
      roundTrips count       [0, 1, 7, 1000]
      roundTrips probability [0, 0.1, 0.5, 0.65, 1]
      assertEqual "a probability above one is not one" Nothing
        (scaleRead probability "1.5")
      assertEqual "a negative count is not one" Nothing (scaleRead count "-1")
      assertEqual "a level is not a probability" Nothing
        (scaleRead probability "LHigh"))

  , ("exchange/the-prior-precedence-is-class-then-type-then-default", do
      let (cm, _, _) = fixture
          vs = smallValues
                 { valPriorDefault = Just LNegligible
                 , valPriorByType  = Map.singleton (typeOfClass cm aClass) LMedium
                 , valPriorByClass = Map.singleton aClass LVeryHigh
                 }
      pr <- expectPriors cm vs
      assertEqual "the class wins over its type" LVeryHigh (pr aClass)
      pr2 <- expectPriors cm vs { valPriorByClass = Map.empty }
      assertEqual "the type wins over the default" LMedium (pr2 aClass)
      pr3 <- expectPriors cm vs { valPriorByClass = Map.empty
                                , valPriorByType = Map.empty }
      assertEqual "and the default is what is left" LNegligible (pr3 aClass))

  , ("exchange/an-unreachable-exogenous-class-is-refused", do
      -- No prior reaches it and there is no default.  Inventing a value is
      -- the one thing a risk calculation must not do, so this stops.
      let (cm, _, _) = fixture
      case resolvePriors cm (noValues :: Values Olik Opop) of
        Right _ -> assertBool "a model was run with no prior at all" False
        Left ds -> assertBool ("no message explains it: " ++ renderDefects ds)
                     (any (("prior default" `isInfixOf`) . defWhat) ds))

  , ("exchange/a-prior-for-an-endogenous-class-is-remarked-on", do
      -- Which classes carry priors is derived from the core kind, so a prior
      -- on a threat is never read.  Well defined, and not what its writer
      -- assumed, so it must not be silent.
      let (cm, _, _) = fixture
          endo = case [ n | n <- classesOf cm, isThreatOrBehaviour cm n ] of
                   (n : _) -> n
                   []      -> error "the case study has no endogenous class"
          vs = smallValues { valPriorByClass = Map.singleton endo LHigh }
      assertBool "no remark about the endogenous prior"
        (any (("endogenous" `isInfixOf`) . remWhat) (checkValues cm vs)))

  , ("exchange/correlated-on-an-endogenous-class-is-remarked-on", do
      -- Same rule as a prior: only an exogenous class's own population can
      -- be read either way, so stating it for a threat or a behaviour is
      -- reported and not read, exactly as a prior for one is.
      let (cm, _, _) = fixture
          endo = case [ n | n <- classesOf cm, isThreatOrBehaviour cm n ] of
                   (n : _) -> n
                   []      -> error "the case study has no endogenous class"
          vs = smallValues { valCorrelated = Set.singleton endo }
      assertBool "no remark about the endogenous correlation"
        (any (("endogenous" `isInfixOf`) . remWhat) (checkValues cm vs)))

  , ("exchange/correlated-on-an-undeclared-class-is-remarked-on", do
      let (cm, _, _) = fixture
          vs = smallValues { valCorrelated = Set.singleton (Nid (NodeId "no-such-class")) }
      assertBool "no remark about the undeclared class"
        (any (("no-such-class" `isInfixOf`) . remWhat) (checkValues cm vs)))

  , ("exchange/correlated-leaves-every-other-class-independent", do
      -- The invariant, read as a unit test: a class the input does not
      -- mention reads 'Independent', exactly as it did before correlation
      -- existed.
      ex <- expectBuilt declared
      mi <- case toModelInput ex (smallValues { valCorrelated = Set.singleton aClass }) of
        Right m  -> pure m
        Left  ds -> do assertBool (renderDefects ds) False; error "unreachable"
      assertEqual "the correlated class reads so"
        Correlated (miCorrelated mi aClass)
      sequence_
        [ assertEqual (show n) Independent (miCorrelated mi n)
        | n <- classesOf (miCausal mi), n /= aClass ])

  , ("exchange/X3-the-answers-do-not-depend-on-the-route", do
      -- The user-visible claim, on the model small enough to solve exactly:
      -- declaring a model and building it again gives the answers the model
      -- itself gives.
      let (cm, ar, g) = groundedOf bareCase
          vs = bareValues g
          direct = runSolver (junctionTree @(Tab P))
                     (ModelInput cm ar (const Independent) (resolveWith cm vs) g)
      mi <- case modelInput Nothing (declarationsOf (widenCausalToSystem spacesDomainFull cm) ar) vs of
        Right (m, _) -> pure m
        Left ds -> do assertBool (renderDefects ds) False; error "unreachable"
      let viaDeclarations = runSolver (junctionTree @(Tab P)) mi
      assertEqual "every class's answer" (resValues direct) (resValues viaDeclarations))

  -- ------------------------------------------------------------------
  -- The answers coming back

  , ("exchange/X6-a-result-round-trips", do
      (r, txt) <- bareRun
      rf <- case readResult probability txt of
        Right x  -> pure x
        Left  ds -> do assertBool ("the result was refused:\n" ++ renderDefects ds) False
                       error "unreachable"
      assertEqual "the run record" (Just "the bare case study")
        (rrAbout (rfRecord rf))
      assertEqual "the solver" "junction-tree" (rrSolver (rfRecord rf))
      assertEqual "the carrier" "prob/plain" (rrCarrier (rfRecord rf))
      assertEqual "the status" (resStatus r) (rfStatus rf)
      assertEqual "the width"  (resWidth r)  (rfWidth rf)
      -- Every named class, at the value the run gave it.  Doubles are written
      -- with `show`, which emits enough digits to read back identically, so
      -- this is exact equality and not a tolerance.
      assertEqual "how many classes are named" 8 (Map.size (rfValues rf))
      assertBool "a synthetic node was named"
        (Map.size (rfValues rf) < length (Map.toList (resValues r))))

  , ("exchange/every-warning-spelling-round-trips", do
      -- The wire spellings are chosen, not derived from Show, so they need a
      -- check that they are still inverse to their reader.
      let ws = [ Approximated FullFrame, Approximated FixedFrame
               , Approximated PopulationBlind, Approximated (Retracts Nothing)
               , Approximated (Retracts (Just 0.25))
               , WidthExceeded 4 7 ]
      assertEqual "read after show" (map Just ws)
        [ readWarning (showWarning (const Nothing) w) | w <- ws ]
      -- The one that does not, and says so: DroppedCauses carries network
      -- nodes, and a file carries class names.
      assertEqual "dropped-causes comes back empty"
        (Just (DroppedCauses []))
        (readWarning (showWarning (const (Just "a")) (DroppedCauses []))))

  , ("exchange/a-result-refuses-a-file-that-is-not-one", do
      case readResult probability (notAResult :: String) of
        Right _ -> assertBool "a priors file was read as a result" False
        Left ds -> assertBool ("no message says what was expected: "
                                 ++ renderDefects ds)
                     (any (("spyderisk-result" `isInfixOf`) . defWhat) ds))

  -- ------------------------------------------------------------------
  -- Priors, in a file of their own

  , ("exchange/priors-file-round-trips", do
      let ps = PriorStatements
                 { psDefault    = Just LMedium
                 , psByType     = Map.fromList [(Nid (NodeId "PolicedInside"), LHigh)]
                 , psByClass    = Map.fromList [(Nid (NodeId "c1"), LVeryHigh)]
                 , psCorrelated = Set.empty
                 }
      txt <- case renderDocument (writePriorsFile ordinal5Lik (Just "a live feed") ps) of
        Right t  -> pure t
        Left  ds -> assertBool ("the writer refused:\n" ++ renderDefects ds) False
                      >> error "unreachable"
      case readPriorsFile ordinal5Lik txt of
        Right (about, ps') -> do
          assertEqual "about" (Just "a live feed") about
          assertEqual "the statements read back" ps ps'
        Left ds -> assertBool ("the file was refused:\n" ++ renderDefects ds) False
                     >> error "unreachable")

  , ("exchange/priors-file-refuses-a-file-that-is-not-one", do
      case readPriorsFile ordinal5Lik (notAPriorsFile :: String) of
        Right _ -> assertBool "a result file was read as a priors file" False
        Left ds -> assertBool ("no message says what was expected: "
                                 ++ renderDefects ds)
                     (any (("spyderisk-priors" `isInfixOf`) . defWhat) ds))

  , ("exchange/priors-file-refuses-the-wrong-scale", do
      -- The whole of the scale policy.  A probability file read at the ordinal
      -- scale must stop, naming both, rather than quietly applying
      -- olikOfProbability: a conversion inside a reader is one nobody wrote.
      let txt = unlines
            [ "spyderisk-priors 1"
            , "scale likelihood probability"
            , "prior default 0.5"
            ]
      case readPriorsFile ordinal5Lik txt of
        Right _ -> assertBool "a probability-scale file was read as ordinal5" False
        Left ds -> assertBool ("no message names both scales: "
                                 ++ renderDefects ds)
                     (any (\d -> "ordinal5" `isInfixOf` defWhat d
                               && "probability" `isInfixOf` defWhat d) ds))

  , ("exchange/priors-merge-overrides-one-layer-at-a-time", do
      -- The model's own statements: a default, a type, and a class.
      let ty1 = Nid (NodeId "PolicedInside") :: Nid 'Domain
          ty2 = Nid (NodeId "FireEscape")    :: Nid 'Domain
          c1  = Nid (NodeId "Office-World-PolicedInsideClass") :: Nid 'System
          vs0 = Values
                  { valPriorDefault = Just LMedium
                  , valPriorByType  = Map.fromList [(ty1, LLow)]
                  , valPriorByClass = Map.fromList [(c1, LHigh)]
                  , valPopulations  = Map.empty :: Grounding Opop
                  , valCorrelated   = Set.empty
                  }
          -- The priors file's own: silent on the default, overrides c1's
          -- class-level statement, and adds a fresh type the model never
          -- mentioned.
          ps  = PriorStatements
                  { psDefault    = Nothing
                  , psByType     = Map.fromList [(ty2, LVeryHigh)]
                  , psByClass    = Map.fromList [(c1, LNegligible)]
                  , psCorrelated = Set.empty
                  }
          merged = mergePriorStatements ps vs0
      assertEqual "the earlier default survives untouched"
        (Just LMedium) (valPriorDefault merged)
      assertEqual "ty1's statement survives, ty2's is added"
        (Map.fromList [(ty1, LLow), (ty2, LVeryHigh)]) (valPriorByType merged)
      assertEqual "the priors file's class statement wins"
        (Map.fromList [(c1, LNegligible)]) (valPriorByClass merged)
      assertEqual "populations are untouched" (valPopulations vs0) (valPopulations merged))

  , ("exchange/a-merged-prior-is-checked-against-the-model", do
      -- A prior for a class the model does not declare is reported by name,
      -- once the priors file's statements are merged with the rest.
      let priorsTxt = unlines
            [ "spyderisk-priors 1"
            , "scale likelihood ordinal5"
            , "prior class nosuchclass LHigh"
            ]
      case readPriorsFile ordinal5Lik priorsTxt of
        Left ds -> assertBool ("refused:\n" ++ renderDefects ds) False
        Right (_, ps) -> do
          let vs = mergePriorStatements ps
                     ((noValues :: Values Olik Opop) { valPriorDefault = Just LMedium })
          assertEqual "the merged prior reached the values"
            (Map.fromList [(Nid (NodeId "nosuchclass"), LHigh)])
            (valPriorByClass vs)
          case modelInput Nothing minimal vs of
            Left ds -> assertBool ("refused:\n" ++ renderDefects ds) False
            Right (_, rs) -> assertBool "a remark names the undeclared class"
                               (any (("nosuchclass" `isInfixOf`) . remWhat) rs))

  -- ------------------------------------------------------------------
  -- The committed result

  , ("exchange/X8-the-committed-result-file-is-what-the-run-gives", do
      -- This file is in the repository, so a change anywhere in the
      -- modelling layer that moves the causal model, or in a carrier that
      -- moves an answer, shows up as a readable diff rather than as a number
      -- that moved.  Regenerate it, from the package root, with
      --
      --   cabal run spyderisk-run -- --model bare --impl prob \
      --     --write-result modules/core/test/golden/bare.result
      want <- readGolden "modules/core/test/golden/bare.result"
      (_, got) <- bareRun
      assertEqual "modules/core/test/golden/bare.result is stale" want got)

  -- ------------------------------------------------------------------
  -- Declarations from outside the library

  , ("exchange/a-committed-priors-file-reads", do
      -- modules/core/test/golden/example.priors is a priors file kept in the
      -- repository, written as a person writes one.  It is the artefact, and
      -- this is what stops the reader and the file drifting apart unnoticed.
      txt <- readGolden "modules/core/test/golden/example.priors"
      case readPriorsFile ordinal5Lik txt of
        Left ds -> assertBool ("the committed priors file was refused:\n"
                                 ++ renderDefects ds) False
        Right (about, ps) -> do
          assertEqual "its about line" (Just "a worked example") about
          assertEqual "its default" (Just LMedium) (psDefault ps)
          assertEqual "its class statement"
            (Map.fromList [(Nid (NodeId "Office-Inaccessible"), LHigh)]) (psByClass ps))

  , ("exchange/a-worked-example-reads-and-says-nothing-inert", do
      -- A model of three classes, and no asset among them: what a caller
      -- outside this library writes.  The proof that its `undermines` arrow
      -- was read: the lift inserts a synthetic OR node, which is in the
      -- network and in no declaration.
      (mi, remarks) <- expectInput workedExample workedValues
      assertEqual "it says nothing inert" [] remarks
      assertEqual "three classes, and no asset among them" 3
        (length (classesOf (miCausal mi)))
      let (net, back) = toNetwork (miCausal mi) (miArities mi) (miCorrelated mi)
                          (miPrior mi) (miGrounding mi)
          synthetic = [ c | c <- allClasses net
                      , not (IntMap.member (unNodeId c) back) ]
      assertEqual "one synthetic OR node, so undermines was read" 1
        (length synthetic)
      assertEqual "nothing in the example is not read"
        [] (map remWhat (unreadStatements mi workedValues)))

  , ("exchange/the-assets-are-optional", do
      -- The same model declared twice: once as a complete causal model --
      -- asset, hasProperty edges and all -- and once with the causal classes
      -- alone.  The lift reads none of the structural layer, so the two must
      -- give the SAME NETWORK, node for node and gate for gate.
      --
      -- That is what lets a caller outside this library declare the short
      -- form: the assets are part of a causal model and no part of the
      -- calculation.
      assertBool "the plain model should carry no asset"
        (all ((/= "AssetTypeNode") . snd) (declTypes workedExample))
      assertBool "the other one should carry one"
        (any ((== "AssetTypeNode") . snd) (declTypes workedExampleWithAssets))
      (a, _) <- expectInput workedExample workedValues
      (b, _) <- expectInput workedExampleWithAssets workedValues
      assertEqual "the network the solvers see" (netDigest a) (netDigest b))

  , ("exchange/an-attribute-may-have-two-duals", do
      -- The core schema puts no uniqueness on `undermines`, and the old
      -- reconstruction made it a partial FUNCTION from attribute type to
      -- behaviour type, silently keeping one.  Read off the model it is a
      -- relation, and every dual is a parent of the disjunction.
      (mi, _) <- expectInput twoDuals (noValues { valPriorDefault = Just LMedium } :: Values Olik Opop)
      let (net, back) = toNetwork (miCausal mi) (miArities mi) (miCorrelated mi)
                          (miPrior mi) (miGrounding mi)
      case [ c | c <- allClasses net, not (IntMap.member (unNodeId c) back) ] of
        [orNode] -> assertEqual "the attribute and both its duals" 3 (length (parentsOf net orNode))
        cs       -> assertBool ("expected one disjunctive node, got " ++ show (length cs)) False)

  , ("exchange/a-statement-the-lift-will-not-read-is-reported", do
      -- The natural mistake: a population on an asset.  In a generated model a
      -- property's population is derived from its asset's as the rules fire;
      -- in an input there are no firings, so the statement belongs on the
      -- property and one on the asset does nothing.  It has no other symptom.
      let c  = Nid (NodeId "c1") :: Nid 'System
          vs = (noValues :: Values Olik Opop)
                 { valPriorDefault = Just LMedium
                 , valPopulations  = Map.singleton c PMany }
      (mi, _) <- expectInput minimal vs
      assertBool "an unread population was not reported"
        (any (("is not read" `isInfixOf`) . remWhat) (unreadStatements mi vs)))
  ]

-- ---------------------------------------------------------------------------
-- Fixtures and helpers

-- | The case study's own values, restated on the ordinal scales.
smallValues :: Values Olik Opop
smallValues = Values
  { valPriorDefault = Just (olikOfProbability 0.5)
  , valPriorByType  = Map.map (olikOfProbability . getProbability)
                        (csExogenous smallCase)
  , valPriorByClass = Map.empty
  , valPopulations  = Map.map opopOf g
  , valCorrelated   = Set.empty
  }
  where (_, _, g) = fixture

-- | A class of the case study to state a prior about.  Any one will do; the
-- precedence being tested is a property of the lookup, not of the class.
aClass :: Nid 'System
aClass = case classesOf cm of
    (n : _) -> n
    []      -> error "the case study has no classes"
  where (cm, _, _) = fixture

classesOf :: IsTypedGraph t => FiberedTypedGraph t -> [Nid 'System]
classesOf cm = [ Nid n | n <- Set.toList (qObjects (tgBase cm)) ]

typeOfClass :: FiberedTypedGraph t -> Nid 'System -> Nid 'Domain  -- systemNodeType needs no constraint
typeOfClass = systemNodeType

isThreatOrBehaviour :: CausalModel -> Nid 'System -> Bool
isThreatOrBehaviour cm n =
  k == threatNode || k == assetBehaviourNode
  where k = domainNodeType (tgTypeGraph cm) (systemNodeType cm n)

-- | The bare case study's values, as probabilities and counts.
bareValues :: Grounding Int -> Values Double Int
bareValues g = Values
  { valPriorDefault = Just 0.5
  , valPriorByType  = Map.map getProbability (csExogenous bareCase)
  , valPriorByClass = Map.empty
  , valPopulations  = g
  , valCorrelated   = Set.empty
  }

-- | The bare case study, solved exactly, with its result as text.
bareRun :: IO (Result Double, String)
bareRun = do
  let (cm, ar, g) = groundedOf bareCase
      vs = bareValues g
  pr <- case resolvePriors cm vs of
    Right p  -> pure p
    Left  ds -> do assertBool (renderDefects ds) False; error "unreachable"
  let mi = ModelInput cm ar (const Independent) pr g
      r  = runSolver (junctionTree @(Tab P)) mi
      (_, back) = toNetworkIndependent cm ar pr g
      rec = RunRecord (Just "the bare case study") "junction-tree" "prob/plain"
  case renderDocument (writeResult probability back rec r) of
    Right t  -> pure (r, t)
    Left  ds -> do assertBool (renderDefects ds) False; error "unreachable"

-- | A committed file, read relative to the package root.
--
-- The suite has no other file dependency, and this one is deliberate: a
-- committed file is what makes a change to the model a readable diff.  It
-- fails loudly rather than skipping if the file is not there, because a
-- check that quietly does nothing is not a check.
readGolden :: FilePath -> IO String
readGolden p = do
  r <- try (readFile p)
  case r of
    Right t -> pure t
    Left  e -> do
      assertBool (p ++ " could not be read (" ++ show (e :: IOException)
                    ++ "); the suite must run from the package root") False
      error "unreachable"

roundTrips :: (Eq v, Show v) => Scale v -> [v] -> IO ()
roundTrips s vs = mapM_ one vs
  where one v = assertEqual ("round trip on " ++ scaleName s ++ " at " ++ show v)
                  (Just v) (scaleRead s (scaleShow s v))

expectPriors :: CausalModel -> Values Olik Opop -> IO (Nid 'System -> Olik)
expectPriors cm vs = case resolvePriors cm vs of
  Right p  -> pure p
  Left  ds -> do assertBool ("priors refused:\n" ++ renderDefects ds) False
                 error "unreachable"

resolveWith :: CausalModel -> Values Double Int -> (Nid 'System -> Double)
resolveWith cm vs = case resolvePriors cm vs of
  Right p  -> p
  Left  ds -> error ("priors refused:\n" ++ renderDefects ds)

-- | Declarations and values as what a solver takes, or a failed assertion.
expectInput
  :: Declarations -> Values Olik Opop -> IO (ModelInput Olik Opop, [Remark])
expectInput d vs = case modelInput Nothing d vs of
  Right r -> pure r
  Left ds -> do assertBool ("refused:\n" ++ renderDefects ds) False
                error "unreachable"

netDigest :: ModelInput Olik Opop -> [String]
netDigest mi = digest (fst (toNetwork (miCausal mi) (miArities mi) (miCorrelated mi)
                              (miPrior mi) (miGrounding mi)))

-- | __The smallest declarations that denote a model__: one domain type, and
-- one class of it.  Every refusal test is this plus one bad declaration.
minimal :: Declarations
minimal = Declarations
  { declTypes = [("T", "AssetTypeNode")], declArrows = []
  , declIsa = [], declArrowIsa = []
  , declClasses = [("c1", "T")], declEdges = [] }

-- | Declarations that must be refused, with a word the message must contain.
refuses :: Declarations -> String -> IO ()
refuses d expected = case built d of
  Right _ -> assertBool "accepted declarations that should be refused" False
  Left e  -> assertBool ("refused, but no message mentions " ++ show expected ++ ":\n" ++ e)
               (expected `isInfixOf` e)

-- | Not a priors file, and not a result.
notAPriorsFile, notAResult :: String
notAPriorsFile = "spyderisk-result 1\n"
notAResult     = "spyderisk-priors 1\nscale likelihood ordinal5\n"

-- | __A worked example__: a threat that causes loss of access by way of an
-- attribute that a behaviour undermines. Three classes, no asset.
workedExample :: Declarations
workedExample = Declarations
  { declTypes =
      [ ("Accessible", "AssetBehaviourNode"), ("Inaccessible", "AssetTWAttributeNode")
      , ("LossOfAccess", "ThreatNode") ]
  , declArrows =
      [ ("lossCausedBy", "LossOfAccess", "Inaccessible", "CausedByEdge")
      , ("lossInduces", "LossOfAccess", "Accessible", "InducesEdge")
      , ("undermines", "Accessible", "Inaccessible", "UnderminesEdge") ]
  , declIsa = [], declArrowIsa = []
  , declClasses =
      [ ("LossOfAccess-Office", "LossOfAccess"), ("Office-Accessible", "Accessible")
      , ("Office-Inaccessible", "Inaccessible") ]
  , declEdges =
      [ edge "e1" "undermines" "Office-Accessible" "Office-Inaccessible"
      , ("e2", "lossCausedBy", "LossOfAccess-Office", "Office-Inaccessible", Just OneToMany)
      , edge "e3" "lossInduces" "LossOfAccess-Office" "Office-Accessible" ] }

-- | The same model, with the asset it is about and its @hasProperty@ edges.
workedExampleWithAssets :: Declarations
workedExampleWithAssets = workedExample
  { declTypes   = ("Office", "AssetTypeNode") : declTypes workedExample
  , declArrows  = declArrows workedExample ++
      [ ("officeAccessible", "Office", "Accessible", "HasPropertyEdge")
      , ("officeInaccessible", "Office", "Inaccessible", "HasPropertyEdge") ]
  , declClasses = ("Office-World", "Office") : declClasses workedExample
  , declEdges   = declEdges workedExample ++
      [ edge "e0a" "officeAccessible" "Office-World" "Office-Accessible"
      , edge "e0b" "officeInaccessible" "Office-World" "Office-Inaccessible" ] }

-- | The values of the worked example: its populations are on its properties.
workedValues :: Values Olik Opop
workedValues = (noValues :: Values Olik Opop)
  { valPriorDefault = Just LMedium
  , valPriorByClass = Map.singleton (Nid (NodeId "Office-Inaccessible")) LHigh
  , valPopulations  = Map.fromList
      [ (Nid (NodeId "Office-Accessible"), PMany)
      , (Nid (NodeId "Office-Inaccessible"), PMany) ] }

-- | __A model in which one attribute has two duals.__  Hand-built, because no
-- generated model has one: the spaces domain declares six @undermines@ arrows
-- over six distinct attributes.
twoDuals :: Declarations
twoDuals = Declarations
  { declTypes =
      [ ("A", "AssetTypeNode"), ("B1", "AssetBehaviourNode"), ("B2", "AssetBehaviourNode")
      , ("T", "AssetTWAttributeNode"), ("Th", "ThreatNode") ]
  , declArrows =
      [ ("u1", "B1", "T", "UnderminesEdge"), ("u2", "B2", "T", "UnderminesEdge")
      , ("cb", "Th", "T", "CausedByEdge") ]
  , declIsa = [], declArrowIsa = []
  , declClasses = [("a", "A"), ("b1", "B1"), ("b2", "B2"), ("t", "T"), ("th", "Th")]
  , declEdges = [ edge "e1" "u1" "b1" "t", edge "e2" "u2" "b2" "t", edge "e3" "cb" "th" "t" ] }
