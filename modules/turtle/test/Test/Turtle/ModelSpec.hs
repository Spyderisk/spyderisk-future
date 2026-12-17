{-# LANGUAGE DataKinds #-}

-- | __The tangible and structural levels, read from Turtle.__
--
-- @
--   M1  the tangible model reads: one node per asset and per relation class,
--       two edges per relation
--   M2  the structural model the SPARQL pipeline writes reads as the same model
--   M2b a structural file that also carries generated property classes reads as
--       the same model, those classes being set aside
--   M3  every class that declares a cardinality is returned with it
--   M4  a relation that links to something not in the model is refused
-- @
module Test.Turtle.ModelSpec (tests) where

import qualified Data.Map.Strict as Map
import Data.List (isInfixOf)

import Math.TypedGraph (qArrows, qObjects, tgBase)
import Spyderisk.Turtle.Causal (Cardinality(..))
import Spyderisk.Turtle.Graph
import Spyderisk.Turtle.Model
import Spyderisk.Exchange.Syntax (renderDefects)
import Test.Spyderisk.Pipeline (spacesDomainFull)
import Test.Harness

fixture :: FilePath -> FilePath
fixture f = "modules/turtle/test/fixtures/doors/" ++ f

load :: FilePath -> IO TangibleReading
load f = do
  Right g <- readTurtleFile (fixture f)
  either (fail . renderDefects) pure (readTangible spacesDomainFull g)

counts :: TangibleReading -> (Int, Int)
counts r = (length (qObjects (tgBase (trModel r))), length (qArrows (tgBase (trModel r))))

tests :: [Test]
tests =
  [ ( "M1 the tangible model reads: 26 nodes, 24 edges", do
        r <- load "tangible_model.ttl"
        assertEqual "nodes and edges" (26, 24) (counts r)
        assertEqual "nothing was set aside" [] (trSkipped r)
    )
  , ( "M2 the structural model reads as the same model", do
        t <- load "tangible_model.ttl"
        s <- load "structural_model.ttl"
        assertEqual "nodes and edges" (counts t) (counts s)
        assertEqual "nothing was set aside" [] (trSkipped s)
    )
  , ( "M2b a file that also carries property classes reads as the same model", do
        t <- load "tangible_model.ttl"
        s <- load "structural_model_with_properties.ttl"
        assertEqual "nodes and edges" (counts t) (counts s)
        assertBool "the generated property classes were set aside" (not (null (trSkipped s)))
    )
  , ( "M3 cardinalities come back", do
        r <- load "tangible_model.ttl"
        assertEqual "the Office is a singleton"
          (Just Singleton) (Map.lookup "test1:Office" (trPopulations r))
        assertEqual "14 classes declare one" 14 (Map.size (trPopulations r))
    )
  , ( "M4 a relation linking to a stranger is refused", do
        Right g <- readTurtleFile (fixture "tangible_model.ttl")
        let extra = fromTriples
              [ (Iri "urn:x:rel", "http://www.w3.org/2000/01/rdf-schema#subClassOf"
                , Iri "http://surridge.net/ns/spaces#with")
              , (Iri "urn:x:rel", "http://ontology.spyderisk.org/ns/core#links_from", Iri "urn:x:nowhere")
              , (Iri "urn:x:rel", "http://ontology.spyderisk.org/ns/core#links_to", Iri "urn:x:nowhere") ]
        case readTangible spacesDomainFull (withPrefixes (prefixesOf g) (g <> extra)) of
          Left e  -> assertBool ("names it: " ++ renderDefects e) ("urn:x:nowhere" `isInfixOf` renderDefects e)
          Right _ -> assertBool "refused" False
    )
  ]
