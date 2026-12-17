{-# LANGUAGE DataKinds #-}
{-# LANGUAGE PatternSynonyms #-}

-- | __An arity is a constraint, and a population is not__ —
-- "Spyderisk.Model.Arity".
--
-- Three things are checked here.
--
-- [the scale]
--     'Spyderisk.Vocab.Cardinality.Cardinality' is a lawful
--     'Math.Residuated.ResiduatedMonoid', which is what lets the arity
--     derivation run the same 'Spyderisk.Model.Generate.tupleCount' the
--     population derivation runs.
--
-- [the refinement order]
--     A system relation class may narrow what its domain type permits and may
--     not widen it, which is 'Spyderisk.Model.Arity.arityRefines'.
--
-- [the assertion reaching the causal model]
--     Narrowing one relation class changes the causal arities generation
--     derives, __with the populations held fixed__. This is the end the whole
--     separation exists for: the wiring is stated, not counted.
--
-- The complementary law — that changing the populations does /not/ change the
-- arities — is checked in "Test.Spyderisk.GenerateSpec".
module Test.Spyderisk.ArityConstraintSpec (tests) where

import Data.List (sort)
import Data.Maybe (fromJust)
import qualified Data.Map.Strict as Map

import Math.Residuated (ResiduatedMonoid(..))
import Spyderisk.Model.Arity
import Spyderisk.Model.Domain
  ( DomainModel, CausalRule, getCausalRule, mkDomainModel
  , Cardinality(..), Arity(..) )
import Spyderisk.Model.Generate (generateCausalModelWide)
import Spyderisk.Likelihood.Input.Grounding (Grounding)
import Spyderisk.Model.Core (causedByEdge, hasPropertyEdge)
import Spyderisk.Model.Domain (domainGraph, domainEdgeType)
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Spyderisk.Model.System (systemEdgeType)
import Math.TypedGraph (tgBase, qArrows)
import Spyderisk.Vocab.Cardinality
  ( pattern OneToOne, pattern OneToMany, pattern ManyToOne, pattern AnyAny )

import Test.Harness
import Test.Spyderisk.Pipeline (test1StructuralModel, spacesDomainFull)
import Test.Spyderisk.Spaces.Domain
import Test.Spyderisk.Spaces.Rules.AssetProperty (assetPropertyRules)
import Test.Spyderisk.Spaces.Rules.ThreatRules (sDnBPS0Rule, eDbnS0Rule)
import Test.Spyderisk.Spaces.TangibleModel

-- ---------------------------------------------------------------------------
-- The four arities, and the two model nodes the tests narrow

everyArity :: [Arity]
everyArity = [OneToOne, OneToMany, ManyToOne, AnyAny]

everyCard :: [Cardinality]
everyCard = [One, Many]

-- | @Vestibule-Office --to--> Office@: a @to@, so 'ManyToOne' by its type.
relVO :: Nid 'System
relVO = Nid nVOtoOffice

-- | @World-Street --with--> World@ and @--with--> Street@: @with@, so
-- 'AnyAny' by their type.
relWSW, relWSS :: Nid 'System
relWSW = Nid nWSwithWorld
relWSS = Nid nWSwithStreet

-- ---------------------------------------------------------------------------

tests :: [Test]
tests =
  [ ( "arity/CARDINALITY-is-a-lawful-population-scale"
    , do
        assertEqual "unit is One" One (unit :: Cardinality)
        sequence_
          [ assertEqual ("unit is neutral at " ++ show a) a (unit `times` a)
          | a <- everyCard ]
        sequence_
          [ assertEqual ("times is commutative at " ++ show (a, b))
              (a `times` b) (b `times` a)
          | a <- everyCard, b <- everyCard ]
        sequence_
          [ assertBool ("quotient is floored at unit: " ++ show (a, b))
              (quotient a b >= (unit :: Cardinality))
          | a <- everyCard, b <- everyCard ]
        -- The residual, in the form the class states it: the value returned is
        -- the greatest one that fits, or the floor where none does.
        sequence_
          [ assertBool ("the residual is greatest: " ++ show (a, b))
              (let c = quotient a b
               in  (c `times` b <= a || c == unit)
                     && and [ c' <= c | c' <- everyCard, c' `times` b <= a ])
          | a <- everyCard, b <- everyCard ]
        assertBool "Many is saturated"     (saturated Many)
        assertBool "One is not"       (not (saturated One))
        sequence_
          [ assertEqual ("saturation absorbs at " ++ show b) Many (Many `times` b)
          | b <- everyCard ]
    )

  , ( "arity/a-class-may-NARROW-its-type-and-may-not-WIDEN-it"
    , do
        sequence_
          [ assertBool (show a ++ " refines itself") (a `arityRefines` a)
          | a <- everyArity ]
        assertBool "AnyAny admits all four"
          (and [ a `arityRefines` AnyAny | a <- everyArity ])
        assertEqual "OneToOne admits only itself"
          [OneToOne] [ a | a <- everyArity, a `arityRefines` OneToOne ]
        assertBool "and a type that permits one does not admit many"
          (not (ManyToOne `arityRefines` OneToMany))
        -- The two endpoints are independent, so this is not a total order.
        assertBool "OneToMany and ManyToOne are incomparable"
          (not (OneToMany `arityRefines` ManyToOne)
             && not (ManyToOne `arityRefines` OneToMany))
    )

  , ( "arity/an-UNASSERTED-class-takes-its-TYPE'S-arity"
    , do
        assertEqual "the to-relation is its type's ManyToOne"
          (Just ManyToOne)
          (relationArity spacesDomainFull test1StructuralModel
                         noRelationArities relVO)
        assertEqual "and an assertion on the class wins"
          (Just OneToOne)
          (relationArity spacesDomainFull test1StructuralModel
                         (Map.singleton relVO OneToOne) relVO)
        assertEqual "a widening assertion is reported, not silently taken"
          [(relVO, AnyAny, ManyToOne)]
          (unrefinedRelations spacesDomainFull test1StructuralModel
                              (Map.singleton relVO AnyAny))
        assertEqual "and a narrowing one is not"
          []
          (unrefinedRelations spacesDomainFull test1StructuralModel
                              (Map.singleton relVO OneToOne))
    )

  , ( "arity/NARROWING-A-RELATION-CLASS-changes-the-derived-causal-arity"
    , do
        -- Six boundary instances onto three offices.  Left to its type, @to@
        -- says many entrances lead to one space, so the boundary instances
        -- TILE the threats and the cause is ManyToOne.
        let ps = Map.fromList [(Nid nOffice, 3 :: Int), (Nid nVestibuleOffice, 6)]
        -- The boundary is a folded cause of two threats, one through each end
        -- of it: the threat on the Office and the threat on the Vestibule.
        assertEqual "by the type, the boundary instances tile both threats"
          [ManyToOne, ManyToOne]
          (causesFrom noWayOutDomain ps noRelationArities (Nid nVestibuleOffice))
        -- Narrow that ONE class to a bijection.  The populations are
        -- untouched; only the statement of the wiring changed.
        assertEqual "narrowed, the Office end is a bijection and the other is not"
          [OneToOne, ManyToOne]
          (causesFrom noWayOutDomain ps (Map.singleton relVO OneToOne)
                      (Nid nVestibuleOffice))
        -- And the narrowing is local to the class it names: the singleton
        -- boundary next door is untouched by it.
        assertEqual "the other boundary's cause does not move"
          (causesFrom noWayOutDomain ps noRelationArities (Nid nOfficeStrongRoom))
          (causesFrom noWayOutDomain ps (Map.singleton relVO OneToOne)
                      (Nid nOfficeStrongRoom))
    )

  , ( "arity/an-ANY-TO-ANY-relation-can-be-narrowed-out-of-the-model"
    , do
        -- @with@ is the domain's only AnyAny, and it is what makes a boundary
        -- threat see the whole space class.  Narrow both @with@ classes of the
        -- one plain Boundary to ManyToOne --- many boundaries to one space ---
        -- and the overlap is gone: each threat now gathers a single space, and
        -- that space is a shared cause of the many threats reaching it.  The
        -- populations do not move.
        let ps  = Map.fromList [ (Nid nWorldStreet, 3 :: Int)
                               , (Nid nWorld, 2), (Nid nStreet, 2) ]
            ras = Map.fromList [(relWSW, ManyToOne), (relWSS, ManyToOne)]
        assertEqual "by the type, the boundary threat sees the whole space class"
          [OneToMany, AnyAny]
          (causesFrom dangerousBoundaryDomain ps noRelationArities (Nid nWorld))
        assertEqual "narrowed, one space is a shared cause instead"
          [OneToMany, OneToMany]
          (causesFrom dangerousBoundaryDomain ps ras (Nid nWorld))
        -- The narrowing is what removed the AnyAny; neither entry moved
        -- because a population moved, which is checked directly in
        -- "Test.Spyderisk.GenerateSpec".
    )
  ]

-- | __The arities derived for the causal edges caused by a property of the
-- given asset class__, sorted, one entry per edge.
--
-- Scoped to one asset, and keeping duplicates, so that narrowing one relation
-- class can be seen to move exactly one of that asset's causes.  The threats
-- themselves are not named: a firing allocates their identifiers, and those
-- are not part of what is being checked.
-- The grounding argument is vestigial and kept only so the call sites read as
-- the model they describe: 'Spyderisk.Model.Generate.generateCausalModel' has no population parameter,
-- which is how the wiring is invariant under the annotation.
causesFrom
  :: DomainModel -> Grounding Int -> RelationArities -> Nid 'System
  -> [Arity]
causesFrom dm _ps ras asset =
  case generateCausalModelWide dm ras test1StructuralModel of
    Left  es          -> error ("generation refused: " ++ show es)
    Right (cm, _, cas) ->
      let arrows = [ (Eid e, (Nid s, Nid t))
                   | (e, (s, t)) <- Map.toList (qArrows (tgBase cm)) ]
          coreOf = domainEdgeType (domainGraph dm) . systemEdgeType cm
          owner  = Map.fromList
                     [ (t, s) | (e, (s, t)) <- arrows, coreOf e == hasPropertyEdge ]
      in  sort
            [ ar
            | (e, (_, c)) <- arrows
            , coreOf e == causedByEdge
            , Map.lookup c owner == Just asset
            , Just ar <- [causalArity cas e] ]

-- | The spaces domain with the asset-property rules and one threat rule, so
-- that the arities read back belong to a single rule's firings.
domainWith :: [CausalRule] -> DomainModel
domainWith rs = fromJust $
  mkDomainModel
    spacesStructuralDomainGraph spacesCausalDomainGraph spacesDomainConnectors
    spacesArityAnnotation spacesRoleAnnotation
    []
    (map getCausalRule assetPropertyRules ++ map getCausalRule rs)

noWayOutDomain, dangerousBoundaryDomain :: DomainModel
noWayOutDomain          = domainWith [sDnBPS0Rule]
dangerousBoundaryDomain = domainWith [eDbnS0Rule]
