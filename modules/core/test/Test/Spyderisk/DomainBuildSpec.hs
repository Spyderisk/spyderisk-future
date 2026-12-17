{-# LANGUAGE DataKinds #-}

-- | __A domain, as tables and back.__
--
-- @
--   R1  the tables round trip     read off, build, read off again: the same tables
--   R2  the same model            the rebuilt domain generates the same models
--   R3  the file reads            a rendered module is the tables it was rendered from
-- @
--
-- R2 is the one that matters: a printer that lost a distinctness pair or a
-- condition would still round trip its own tables, and only a different
-- generated model shows it.
module Test.Spyderisk.DomainBuildSpec (tests) where

import Data.List (isInfixOf, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.TypedGraph (EdgeId(..), NodeId(..), qArrows, qObjects, tgBase)
import Spyderisk.Domain.Build
import Spyderisk.Domain.Source
import Spyderisk.Model.Arity (noRelationArities)
import Spyderisk.Model.Domain (DomainModel)
import Spyderisk.Model.Generate (generateCausalModel, generateStructuralModel)
import Spyderisk.Model.Sort (Eid(..), Nid(..))
import Spyderisk.Model.System (CausalModel, systemEdgeType, systemNodeType)
import Test.Harness
import Test.Spyderisk.Pipeline (spacesDomainFull)
import Test.Spyderisk.Spaces.TangibleModel (test1TangibleModel)

-- | The causal model a domain generates on the test case, as the multiset of
-- its nodes' types and its edges' (type, source type, target type).
signature :: DomainModel -> Either String ([NodeId], [(EdgeId, NodeId, NodeId)])
signature dm = case generateStructuralModel dm noRelationArities test1TangibleModel of
  Left e -> Left ("structural: " ++ show e)
  Right (sm, _) -> case generateCausalModel dm noRelationArities sm of
    Left e -> Left ("causal: " ++ show e)
    Right (cm, _, _) -> Right (shape cm)

shape :: CausalModel -> ([NodeId], [(EdgeId, NodeId, NodeId)])
shape cm =
  ( sort [ unNid' (systemNodeType cm (Nid n)) | n <- Set.toList (qObjects b) ]
  , sort [ (unEid' (systemEdgeType cm (Eid e)), unNid' (systemNodeType cm (Nid s)), unNid' (systemNodeType cm (Nid t)))
         | (e, (s, t)) <- Map.toList (qArrows b) ] )
  where
    b = tgBase cm
    unNid' (Nid x) = x
    unEid' (Eid x) = x

tables :: DomainModel -> IO DomainSource
tables dm = either (\e -> fail (unlines e)) pure (fromDomainModel dm)

tests :: [Test]
tests =
  [ ( "R1 the tables round trip", do
        t0 <- tables spacesDomainFull
        dm <- either (fail . unlines) pure (toDomainModel t0)
        t1 <- tables dm
        assertEqual "the structural part" (structural t0) (structural t1)
        assertEqual "the causal part" (causal t0) (causal t1)
    )
  , ( "R2 the rebuilt domain generates the same models", do
        t0 <- tables spacesDomainFull
        dm <- either (fail . unlines) pure (toDomainModel t0)
        assertEqual "structural and causal shape" (signature spacesDomainFull) (signature dm)
        case signature dm of
          Right (ns, _) -> assertBool "something was generated" (length ns > 100)
          Left e        -> assertBool e False
    )
  , ( "R3 the rendered module states the tables", do
        t0 <- tables spacesDomainFull
        let sTxt = renderStructural (structural t0)
            cTxt = renderCausal (causal t0)
        assertBool "each is a module that imports only the tables"
          (all (\txt -> "module Domain where" `isInfixOf` txt && "import Spyderisk.Domain.Source" `isInfixOf` txt) [sTxt, cTxt])
        assertBool "the causal one names a rule" ("RuleSource" `isInfixOf` cTxt)
        assertBool "and states no causal table in the structural one" (not ("causalNodes" `isInfixOf` sTxt))
    )
  , ( "R4 a node of the other part's kind is refused by the typing", do
        t0 <- tables spacesDomainFull
        let sp = structural t0
            cp = causal t0
            threat = ("spaces:Stray", "ThreatNode")
            asset  = ("spaces:Stray", "AssetTypeNode")
            refusedBy t = either (const True) (const False) (toDomainModel t)
        assertBool "a threat in the structural part"
          (refusedBy t0 { structural = sp { structuralNodes = threat : structuralNodes sp } })
        assertBool "an asset type in the causal part"
          (refusedBy t0 { causal = cp { causalNodes = asset : causalNodes cp } })
    )
  ]
