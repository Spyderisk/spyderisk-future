-- | __The two statements of the bundled domain agree.__
--
-- @
--   D1  the Turtle parts together and the Haskell tables are isomorphic as typed graphs
--   D2  ... and state the same types, subtyping and relations by name
--   D3  what the tables state and the Turtle does not is reported, not hidden
--   D4  a type that has changed its kind in one format is found
--   D5  the structural part is complete without the causal part: read alone,
--       it states exactly the structural types, subtyping and relations of the
--       whole
--   D6  the causal part adds no structural type, and the connecting
--       statements (an asset class having a property) are in the causal part
-- @
--
-- They did not always agree. The Haskell domain once lacked the @Policed@
-- control and the strategies @PolicedInside@ and @PolicedOutside@ that block
-- @B.C.SBS.8@, and declared the target of @to@ a @PrivateSpace@ where the Turtle
-- says @Space@; the comparison found both, and the Turtle, being the statement
-- of the domain's concepts, was followed. D4 shows the comparison still finds
-- such a thing.
module Test.Turtle.DomainSpec (tests) where

import Data.List (isInfixOf)

import Spyderisk.Domain.Compare
import Spyderisk.Domain.Load (loadDomainSource)
import Spyderisk.Turtle.Domain
import Spyderisk.Turtle.Graph
import Test.Harness

domainDir :: FilePath
domainDir = "system_modeler/examples/domains/base_model_1.8/"

structuralFile, causalFile :: FilePath
structuralFile = domainDir ++ "structural_domain_model.ttl"
causalFile     = domainDir ++ "causal_domain_model.ttl"

structuralKinds :: [String]
structuralKinds = ["AssetTypeNode", "AssetRelationTypeNode"]

tablesOf :: [FilePath] -> IO DomainTables
tablesOf fs = do
  Right g <- readTurtleFiles fs
  either (fail . show) pure (readDomainTables g)

load :: IO (DomainTables, [String], DomainTables)
load = do
  Right src <- loadDomainSource "base_model_1.8" (domainDir ++ "haskell/structural.hs") (domainDir ++ "haskell/causal.hs")
  let (hs, notes) = tablesOfSource src
  ttl <- tablesOf [structuralFile, causalFile]
  pure (ttl, notes, hs)

tests :: [Test]
tests =
  [ ( "D1/D2 the two statements agree, as typed graphs and by name", do
        (ttl, _, hs) <- load
        let r = compareDomains ttl hs
        assertEqual "nothing differs" [] (renderReport "the Turtle parts" "the Haskell tables" r)
        assertBool "isomorphic as typed graphs" (drIsomorphic r)
    )
  , ( "D3 what only the tables state is reported", do
        (_, notes, _) <- load
        assertBool "the involves arrows are reported" (any ("involves" `isInfixOf`) notes)
        assertBool "arrows that differ only by role are reported" (any ("one per role" `isInfixOf`) notes)
    )
  , ( "D4 a changed kind is found", do
        (ttl, _, hs) <- load
        let bent = hs { dtNodes = [ if n == "spaces:Fire" then (n, "AssetTWAttributeNode") else (n, k) | (n, k) <- dtNodes hs ] }
            r = compareDomains ttl bent
        assertBool "not isomorphic, or named" (not (drIsomorphic r) || not (null (drOnlyLeft r)))
        assertBool "the type is named" (any ("spaces:Fire" `isInfixOf`) (drOnlyLeft r ++ drOnlyRight r))
    )
  , ( "D5 the structural part is complete without the causal part", do
        whole <- tablesOf [structuralFile, causalFile]
        alone <- tablesOf [structuralFile]
        let structural = [ t | (t, k) <- dtNodes whole, k `elem` structuralKinds ]
        assertBool "the structural part states some types" (not (null (dtNodes alone)))
        assertEqual "the same structural types"
          [ x | x@(_, k) <- dtNodes whole, k `elem` structuralKinds ] (dtNodes alone)
        assertEqual "the same subtyping"
          [ x | x@(a, b) <- dtIsa whole, a `elem` structural, b `elem` structural ] (dtIsa alone)
        assertEqual "the same relations"
          [ x | x@(k, _, _) <- dtEdges whole, k `elem` ["AssetRelationSrcEdge", "AssetRelationTrgEdge"] ]
          (dtEdges alone)
    )
  , ( "D6 the causal part adds no structural type, and the connections are in it", do
        whole <- tablesOf [structuralFile, causalFile]
        causalAlone <- tablesOf [causalFile]
        assertEqual "no structural type in the causal part" []
          [ t | (t, k) <- dtNodes causalAlone, k `elem` structuralKinds ]
        assertEqual "the causal types are the whole's causal types"
          [ x | x@(_, k) <- dtNodes whole, k `notElem` structuralKinds ] (dtNodes causalAlone)
        structuralAlone <- tablesOf [structuralFile]
        assertBool "the connections between an asset class and its properties are stated"
          (any (\(k, _, _) -> k == "HasPropertyEdge") (dtEdges whole))
        assertEqual "and none of them in the structural part" []
          [ x | x@(k, _, _) <- dtEdges structuralAlone, k == "HasPropertyEdge" ]
    )
  ]
