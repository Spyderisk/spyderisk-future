-- | __Comparing models.__
--
-- @
--   C1  a causal model is the same model as itself
--   C2  ... and a copy with one cause removed is not
--   C3  a structural model is the same model as the tangible model it was
--       written from, with or without generated property classes in the file
--   C4  a tangible model with a relation removed is not the same
-- @
module Test.Turtle.CompareSpec (tests) where

import Math.Isomorphism (Verdict(..))
import Spyderisk.Turtle.Compare
import Spyderisk.Turtle.Graph
import Test.Harness
import Test.Spyderisk.Pipeline (spacesDomainFull)

fixture :: FilePath -> FilePath
fixture f = "modules/turtle/test/fixtures/doors/" ++ f

load :: FilePath -> IO Graph
load f = readTurtleFile (fixture f) >>= either fail pure

-- | The graph without the first triple that has the predicate.
without :: String -> Graph -> Graph
without p g = withPrefixes (prefixesOf g) (fromTriples (go (triplesOf g)))
  where go [] = []
        go (t@(_, q, _) : ts) | q == p = ts
                              | otherwise = t : go ts

isSame :: Either a Verdict -> Bool
isSame (Right (Isomorphic _)) = True
isSame _                      = False

tests :: [Test]
tests =
  [ ( "C1 a causal model is the same model as itself", do
        d <- load "domain_model.ttl"
        c <- load "causal_model.ttl"
        assertBool "isomorphic" (isSame (compareCausal d c c))
    )
  , ( "C2 a causal model with one cause removed is not the same", do
        d <- load "domain_model.ttl"
        c <- load "causal_model.ttl"
        let c' = without "http://ontology.spyderisk.org/ns/core#role_has_cause" c
        assertBool "not isomorphic" (not (isSame (compareCausal d c c')))
    )
  , ( "C3 a structural model is the tangible model it was written from", do
        t <- load "tangible_model.ttl"
        s <- load "structural_model.ttl"
        w <- load "structural_model_with_properties.ttl"
        assertBool "isomorphic" (isSame (compareStructural spacesDomainFull t s))
        assertBool "and with property classes in the file" (isSame (compareStructural spacesDomainFull t w))
    )
  , ( "C4 a tangible model with a relation removed is not the same", do
        t <- load "tangible_model.ttl"
        let t' = without "http://ontology.spyderisk.org/ns/core#links_to" t
        assertBool "refused or different" (not (isSame (compareStructural spacesDomainFull t t')))
    )
  ]
