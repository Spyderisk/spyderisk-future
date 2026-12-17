{-# LANGUAGE DataKinds #-}

-- | __Fire the real rules over the ground reading, computed rather than
-- hand-written.__
--
-- "Test.Infer.InvarianceSpec" compares a condensed and a ground
-- "Spyderisk.Infer.Solver.Network" that are /both/ built by hand; a typo in the
-- ground one would look exactly like a real disagreement. Here the ground
-- /structural/ model is computed by "Test.Spyderisk.GroundExpand" from the
-- same condensed structural model @test1StructuralModel@ that
-- "Test.Spyderisk.GenerateSpec" already exercises, and the same domain rule
-- (@S.D.nBPS.0@, the boundary fold onto a unique-role Office) is fired over
-- both. What is compared is therefore the /generator's/ own output, not two
-- independently-written fixtures.
--
-- Populates only the folded role (@vestOffice@, six Vestibule-Office
-- entrances), leaving the unique role (@office@) at its default population
-- one — 'Test.Spyderisk.GenerateSpec''s D3 case, without the office-population
-- half. That keeps the two other boundaries genuinely unchanged (their own
-- populations, and the relations reaching them, stay singleton on both ends),
-- so the ground reading's ManyToOne tiling has an unambiguous target to tile
-- onto: see the header of "Test.Spyderisk.GroundExpand" for what it does not
-- yet cover.
module Test.Spyderisk.GroundExpandSpec (tests) where

import Data.Maybe (fromJust)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.TypedGraph
import Spyderisk.Model.Domain
import Spyderisk.Model.Generate (generateCausalModelWide)
import Spyderisk.Likelihood.Input.Grounding
  (Grounding, noGrounding, populationOf, groundWith)
import Spyderisk.Model.Arity (noRelationArities)
import Spyderisk.Model.Sort (Sort(..), Nid(..))
import Spyderisk.Model.System (StructuralModel, SystemModel)

import Test.Harness
import Test.Spyderisk.GroundExpand (groundExpand)
import Test.Spyderisk.Pipeline (test1StructuralModel)
import Test.Spyderisk.Spaces.Domain
import Test.Spyderisk.Spaces.Rules.AssetProperty (assetPropertyRules)
import Test.Spyderisk.Spaces.Rules.ThreatRules (sDnBPS0Rule)
import Test.Spyderisk.Spaces.TangibleModel (nOffice, nVestibuleOffice)

-- ---------------------------------------------------------------------------

-- | The spaces domain with the asset-property rules and @S.D.nBPS.0@ —
-- exactly 'Test.Spyderisk.GenerateSpec''s @noWayOutDomain@.
nBPS0Domain :: DomainModel
nBPS0Domain = fromJust $
  mkDomainModel
    spacesStructuralDomainGraph spacesCausalDomainGraph spacesDomainConnectors
    spacesArityAnnotation spacesRoleAnnotation
    []
    (map getCausalRule (assetPropertyRules ++ [sDnBPS0Rule]))

office, vestOffice :: Nid 'System
office     = Nid nOffice
vestOffice = Nid nVestibuleOffice

-- | Only the folded role populated: six Vestibule-Office entrances onto the
-- one (default-population) Office.
condensedGrounding :: Grounding Int
condensedGrounding = Map.fromList [(vestOffice, 6)]

-- | The generated model, widened, and the grounding its recipes give the
-- stated populations.  Generation itself takes no grounding; @g@ is what the
-- recipes are evaluated against.
--
-- __Widened, not narrow__: 'officeThreat' identifies the threat by the asset
-- it @involves@, and that edge is not part of the narrow
-- 'Spyderisk.Model.System.CausalModel'.
generate :: Grounding Int -> StructuralModel -> (SystemModel, Grounding Int)
generate g sm = case generateCausalModelWide nBPS0Domain noRelationArities sm of
  Right (cm, rs, _) -> case groundWith rs g of
    Right g'  -> (cm, g')
    Left  es  -> error ("grounding refused: " ++ show es)
  Left es -> error ("generation refused: " ++ show es)

edgesOfType :: SystemModel -> EdgeId -> [(NodeId, NodeId)]
edgesOfType cm de =
  [ st | (eid, st) <- Map.toList (qArrows (tgBase cm)), lhArr (fibMap cm) eid == de ]

-- | The one @S.D.nBPS.0@ threat whose space is the Office — test1 has four
-- private spaces, so a threat for each; every check below is about this one.
officeThreat :: SystemModel -> NodeId
officeThreat cm =
  case [ t | (t, a) <- edgesOfType cm e_sDnBPS0_involves_space
           , Nid a == office ] of
    (t : _) -> t
    []      -> error "no threat for the Office"

-- ---------------------------------------------------------------------------

-- | The fold degree the condensed reading annotates with an arity, reproduced
-- by firing the same rule over real singleton instances instead.
tests :: [Test]
tests =
  [ ( "groundexpand/THE-FOLD-DEGREE-MATCHES-the-condensed-ARITY"
    , do
        -- Condensed: three causedBy-physDanger edges into the Office threat —
        -- one per boundary asset, whatever their populations — exactly
        -- 'Test.Spyderisk.GenerateSpec''s @generate\/ALL-SINGLETON@ shape, with
        -- one of the three now annotated with a population-6 arity.
        let (condensedCM, condensedGF) = generate condensedGrounding test1StructuralModel
            ct     = officeThreat condensedCM
            causes = edgesOfType condensedCM e_sDnBPS0_causedBy_physDanger
            fromCT = [ c | (s, c) <- causes, s == ct ]
        assertEqual "exactly one threat matches the Office (a unique role)" 1
          (length [ () | (t, a) <- edgesOfType condensedCM e_sDnBPS0_involves_space
                       , Nid a == office, t == ct ])
        assertEqual "three causedBy edges, condensed" 3 (length fromCT)
        assertEqual "the threat itself stays a unit"
          1 (populationOf condensedGF (Nid ct))

        -- Ground: computed by 'groundExpand', not hand-written. Firing the
        -- SAME rule over it needs no population annotation at all — the
        -- fold degree comes from six real, distinct boundary instances
        -- instead of one class of population six.
        let groundSM      = groundExpand nBPS0Domain condensedGrounding test1StructuralModel
            (groundCM, _) = generate noGrounding groundSM
            gt            = officeThreat groundCM
            gCauses       = edgesOfType groundCM e_sDnBPS0_causedBy_physDanger
            gFromGT       = [ c | (s, c) <- gCauses, s == gt ]
        assertEqual "still exactly one threat matches the Office" 1
          (length [ () | (t, a) <- edgesOfType groundCM e_sDnBPS0_involves_space
                       , Nid a == office, t == gt ])
        assertEqual "eight causedBy edges, ground: 6 tiled + 2 unchanged"
          8 (length gFromGT)
        assertEqual "all eight are distinct causes"
          8 (Set.size (Set.fromList gFromGT))
    )
  ]
