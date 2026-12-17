-- | __Only the Turtle component depends on @rdf4h@.__
--
-- The calculator's own components must be buildable without a Turtle library
-- and without the network packages it brings; a Turtle reader is an input to
-- the calculator and not part of it.  Checked on the package description,
-- which is the one place a dependency is declared.
module Test.Turtle.BoundarySpec (tests) where

import Data.Char (isSpace)
import Data.List (isInfixOf, isPrefixOf)

import Test.Harness

-- | The cabal file split into stanzas: a header line at column 0, and the
-- lines under it.
stanzas :: String -> [(String, [String])]
stanzas = go . lines
  where
    go [] = []
    go (l : ls)
      | isHeader l = let (body, rest) = break isHeader ls in (l, body) : go rest
      | otherwise  = go ls
    isHeader l = any (`isPrefixOf` l)
      ["library", "executable", "test-suite", "benchmark", "common"]

tests :: [Test]
tests =
  [ ( "B1 rdf4h is named by the Turtle component alone", do
        src <- readFile "spyderisk.cabal"
        let uses = [ h | (h, body) <- stanzas src, any (isInfixOf "rdf4h") (map code body) ]
        assertEqual "the stanzas that depend on rdf4h" ["library spyderisk-turtle"] uses
    )
  ]
  where code l = if "--" `isPrefixOf` dropWhile isSpace l then "" else l

