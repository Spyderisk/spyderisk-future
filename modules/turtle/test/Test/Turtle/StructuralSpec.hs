-- | __A structural rule, end to end.__
--
-- The bundled domain has no structural rule, so the part of the engine that
-- writes what a structural rule derives is not run by anything else. This adds
-- one to the bundled domain's tables and runs it:
--
-- @
--   every private space with no boundary gets a wall:
--     a Boundary, and a @with@ relation from it to the space
--     (forbidden if a boundary is already with the space)
-- @
--
-- @
--   X1  the structural model has the wall, typed, linked and counted
--   X2  the structural model is read back as the model the engine derived
--   X3  a space that has a boundary is left alone
-- @
module Test.Turtle.StructuralSpec (tests) where

import Data.List (isInfixOf)
import qualified Data.Map.Strict as Map

import Math.TypedGraph (qArrows, qObjects, tgBase)
import Spyderisk.Domain.Build (toDomainModel)
import Spyderisk.Domain.Load (loadDomainSource)
import qualified Spyderisk.Domain.Source as S
import Spyderisk.Model.Domain (DomainModel)
import Spyderisk.Turtle.Causal (Cardinality(..))
import Spyderisk.Turtle.Engine
import Spyderisk.Turtle.Graph
import Spyderisk.Turtle.Model (TangibleReading(..), readTangible)
import Test.Harness

domainFiles :: (FilePath, FilePath)
domainFiles = ( "system_modeler/examples/domains/base_model_1.8/haskell/structural.hs"
              , "system_modeler/examples/domains/base_model_1.8/haskell/causal.hs" )

-- | The bundled domain with the wall rule added.
withWalls :: IO DomainModel
withWalls = do
  src <- uncurry (loadDomainSource "domain") domainFiles >>= either fail pure
  let wallless = S.Pattern [("s", "spaces:PrivateSpace")] []
      guarded = S.Pattern
        [ ("s", "spaces:PrivateSpace"), ("b0", "spaces:Boundary"), ("r0", "spaces:with") ]
        [ ("rs0", "r0", "b0", "with:src"), ("rt0", "r0", "s", "with:tgt") ]
      rule = S.RuleSource
        { S.ruleName = "wall"
        , S.lhs = wallless
        , S.rhs = S.Pattern
            [ ("s", "spaces:PrivateSpace"), ("w", "spaces:Boundary"), ("r", "spaces:with") ]
            [ ("rs", "r", "w", "with:src"), ("rt", "r", "s", "with:tgt") ]
        , S.distinct = []
        , S.folds = []
        , S.conditions = [ S.CondSource "Forbid" guarded ] }
  either (fail . unlines) pure (toDomainModel src { S.structural = (S.structural src) { S.structuralRules = [rule] } })

load :: FilePath -> IO Graph
load f = readTurtleFile f >>= either fail pure

tests :: [Test]
tests =
  [ ( "X1 the structural model has the wall, typed, linked and counted", do
        dm <- withWalls
        t  <- load "modules/turtle/test/fixtures/corpus/one-space/tangible_model.ttl"
        out <- either fail pure (structuralStep dm t)
        assertBool "a generated boundary" ("spaces:Boundary" `isInfixOf` out)
        assertBool "linked to the cell" ("score:links_to c:Cell" `isInfixOf` out)
        assertBool "and counted" ("score:cardinality score:Singleton" `isInfixOf` out)
    )
  , ( "X2 it reads back as the model the engine derived", do
        dm <- withWalls
        t  <- load "modules/turtle/test/fixtures/corpus/one-space/tangible_model.ttl"
        out <- either fail pure (structuralStep dm t)
        g  <- either fail pure (readTurtleText out)
        r  <- either (fail . show) pure (readTangible dm g)
        assertEqual "the cell, the wall, the relation" 3 (length (qObjects (tgBase (trModel r))))
        assertEqual "two edges" 2 (length (Map.toList (qArrows (tgBase (trModel r)))))
        assertEqual "the cell, the wall and the relation are each counted, and each is one"
          [Singleton, Singleton, Singleton] (Map.elems (trPopulations r))
    )
  , ( "X3 a space that has a boundary is left alone", do
        dm <- withWalls
        t  <- load "modules/turtle/test/fixtures/corpus/street-office/tangible_model.ttl"
        out <- either fail pure (structuralStep dm t)
        g  <- either fail pure (readTurtleText out)
        r  <- either (fail . show) pure (readTangible dm g)
        assertEqual "5 classes as given: no wall" 5 (length (qObjects (tgBase (trModel r))))
    )
  ]

