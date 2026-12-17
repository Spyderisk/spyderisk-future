-- | __Subtyping on arrows__, not just on nodes.
--
-- In the v1.5 modelling exercise @from@ and @to@ are __subtypes of__ @with@:
-- an Entrance is @from@ the space outside it and
-- @to@ the space inside, and both are ways of being @with@ a space.  A pattern
-- asking for @with@ must therefore match an instance typed @from@.
--
-- The law an arrow order must satisfy, and which 'Spyderisk.Model.Domain.mkDomainModel' checks:
--
-- @
--   e' ≤ e   ⟹   src(e') ≤ src(e)   and   trg(e') ≤ trg(e)
-- @
--
-- so that following a subtype arrow where its supertype was expected lands in
-- a subtype of where the supertype would have landed.
--
-- The last test is the __node__ analogue, stated directly: a rule whose LHS is
-- typed to an abstract domain node, fired against a concrete instance, with
-- 'Spyderisk.Model.Domain.isConcrete' and 'Math.PQuiver.isValidLaxHom' checked
-- on the result.  Every run of the reference model does this; the point of
-- writing it down is that it is then a claim rather than a consequence.
module Test.Spyderisk.ArrowSubtypingSpec (tests) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Preorder (Preorder, isLeaf, leq, toPreorder, unsafeDAG)
import Math.PQuiver (isValidLaxHom, refinesEndpoints)
import Math.TypedGraph
import Math.TypedGraph.Rewrite (applyRules, closure, lhs)
import Spyderisk.Model.Domain
  (CausalRule, domainGraph, getCausalRule, isConcrete)
import Spyderisk.Model.Generate (widenToSystem)
import Spyderisk.Model.System (SystemModel)

import Test.Harness
import Test.Spyderisk.Pipeline (spacesDomainFull, test1SystemModel, test1StructuralModel)
import Test.Spyderisk.Spaces.Domain
import Test.Spyderisk.Spaces.Rules.AssetProperty (assetPropertyRules)
import Test.Spyderisk.Spaces.Rules.ThreatRules (eDbnS0Rule)
import Test.Spyderisk.Spaces.TangibleModel

-- | The domain's arrow order, as the model actually carries it.
arrOrder :: Preorder EdgeId
arrOrder = tgArrPreorder (domainGraph spacesDomainFull)

typeOfEdge :: EdgeId -> EdgeId
typeOfEdge e = lhArr (fibMap test1StructuralModel) e

-- | Subtyping on arrows, not just on nodes — the second preorder of
-- 'Math.PQuiver.PQuiver'.
--
-- Checks: the spaces model uses @from@ and @to@ where the source does; a
-- @with@ pattern matches a @from@ instance but not conversely; that the arrow
-- order is __declared, not induced from the endpoints__ (two arrows with
-- identical endpoints stay unrelated); and that the refinement law holds, an
-- order violating it being refused.
tests :: [Test]
tests =
  [ ( "subtype/the-MODEL-uses-from-and-to-where-the-source-does"
    , do
        -- The one plain Boundary is `with` its spaces; every Entrance is
        -- `from` one and `to` the other.
        assertEqual "World-Street, the only Boundary, is with"
          [e_with_src, e_with_tgt]
          [typeOfEdge eWSwithWorld_src, typeOfEdge eWSwithWorld_tgt]
        assertEqual "Street-Barn, an Entrance, is from Street"
          [e_from_src, e_from_tgt]
          [typeOfEdge eSBfromStreet_src, typeOfEdge eSBfromStreet_tgt]
        assertEqual "and to the Barn"
          [e_to_src, e_to_tgt]
          [typeOfEdge eSBtoBarn_src, typeOfEdge eSBtoBarn_tgt]
    )

  , ( "subtype/a-WITH-pattern-matches-a-FROM-instance"
    , do
        -- The whole point.  Every rule in the domain asks for `with`, and
        -- most of the model's relations are now typed `from` or `to`; if the
        -- arrow order did not do its work, those rules would stop matching
        -- and the generated model would collapse.  Stated as the order:
        assertBool "from:src is a with:src"   (leq arrOrder e_from_src e_with_src)
        assertBool "to:tgt   is a with:tgt"   (leq arrOrder e_to_tgt   e_with_tgt)
        -- ... and directionally, which is what makes it subtyping rather than
        -- equivalence:
        assertBool "but a with:src is NOT a from:src"
          (not (leq arrOrder e_with_src e_from_src))
        assertBool "and a from:src is not a to:src"
          (not (leq arrOrder e_from_src e_to_src))
    )

  , ( "subtype/it-is-DECLARED-not-induced-from-the-endpoints"
    , do
        -- Two arrows with identical endpoints must stay distinct, or a threat
        -- with two roles of the same type could not tell them apart.
        -- S.F.SBS.0 has exactly that: `involves:outside` and `involves:inside`
        -- both run from the threat to a Space.
        let out = e_sFSBS0_involves_outside
            ins = e_sFSBS0_involves_inside
            ends e = Map.lookup e (qArrows (tgBase (domainGraph spacesDomainFull)))
        assertEqual "identical endpoints" (ends out) (ends ins)
        assertBool "and yet unrelated, in both directions"
          (not (leq arrOrder out ins) && not (leq arrOrder ins out))
    )

  , ( "subtype/the-REFINEMENT-LAW-holds-and-is-checked"
    , do
        assertBool "the spaces domain refines its endpoints"
          (refinesEndpoints (lhSrc (fibMap (domainGraph spacesDomainFull))))
        -- And it bites: `from <= with` on arrows is only coherent because
        -- `from <= with` on nodes and `Entrance <= Boundary`.  Drop either and
        -- the check fails --- which is how it was caught when the arrow order
        -- was declared before the node order.
        assertBool "from is a with, as relationship types"
          (leq (tgPreorder (domainGraph spacesDomainFull)) fromRelTypeNode withRelTypeNode)
        assertBool "and an Entrance is a Boundary"
          (leq (tgPreorder (domainGraph spacesDomainFull)) entranceNode boundaryNode)
        -- A declaration that does not refine is rejected, not silently used.
        let bogus = toPreorder (unsafeDAG [(e_with_src, e_sFSBS0_involves_outside)])
        assertBool "an arrow order relating unrelated endpoints is refused"
          (not (refinesEndpoints
                  (PQuiver (tgBase (domainGraph spacesDomainFull))
                           (tgPreorder (domainGraph spacesDomainFull))
                           bogus)))
    )

  , ( "subtype/AN-ABSTRACT-PATTERN-FIRES-ON-A-CONCRETE-INSTANCE"
    , do
        -- The node analogue of the second test, stated directly rather than
        -- left as a consequence of the reference model running at all.
        --
        -- E.D.BnS.0's kernel types its boundary role to @Boundary@, which is
        -- __abstract__ — every boundary instance in the model is an Entrance
        -- or a plain Boundary, never a bare @Boundary@ type.  So every match
        -- it finds crosses a type boundary, and the result must still be a
        -- well-typed concrete model.
        let order = tgPreorder (domainGraph spacesDomainFull)
        assertBool "the pattern's type is abstract"
          (not (isLeaf order boundaryNode))
        assertBool "and Entrance is a concrete subtype of it"
          (isLeaf order entranceNode && leq order entranceNode boundaryNode)
        let lhsTypes = [ lhObj (fibMap (lhs (getCausalRule eDbnS0Rule))) n
                       | n <- Set.toList
                                (qObjects (tgBase (lhs (getCausalRule eDbnS0Rule)))) ]
        assertBool "the rule's LHS really is typed to the abstract node"
          (boundaryNode `elem` lhsTypes)

        let before   = firedWith []
            cm       = firedWith [eDbnS0Rule]
            involved = [ b | (_, b) <- edgesOfType cm e_eDbnS0_involves_boundary ]
            typesOf  = [ lhObj (fibMap cm) b | b <- involved ]
        assertBool "and it matched at least one Entrance"
          (entranceNode `elem` typesOf)

        -- The typing stays a lax homomorphism, which is the property that
        -- makes the match legitimate: the instance's type is /below/ the
        -- pattern's, not equal to it.
        assertBool "the result's typing is a valid lax homomorphism"
          (isValidLaxHom (fibMap cm))

        -- Concreteness is __preserved, not established__, and the difference
        -- is a fact about this domain rather than about the machinery.
        -- @test1@ is not concrete: it instantiates @Boundary@ (the one plain
        -- wall), @PublicSpace@ (the Street) and @with@ directly, and each has
        -- a subtype, so 'isConcrete' is 'False' before the rule fires as well
        -- as after.  What the firing must not do is make it /worse/ — every
        -- node it creates is typed to a leaf.
        assertBool "the domain leaves these three supertypes inhabitable"
          (not (isConcrete spacesDomainFull before))
        assertEqual "and the firing adds no new abstractly-typed node"
          (abstractTypes before) (abstractTypes cm)
    )

  , ( "subtype/ONE-BLOCKED-EXIT-PER-ENTRANCE-BECAUSE-THE-DOOR-IS-ORIENTED"
    , do
        -- The payoff of arrow subtyping, as a count.
        --
        -- Slide 24 gives E.D.SPES.6 the oriented pattern --- Door-from-Outside
        -- and Door-to-Inside --- and says one threat exists per combination of
        -- assets filling the three roles.  The model has five Entrances, each
        -- with exactly one such combination, so the answer is five.
        --
        -- Without the orientation it would be eleven: a door between two
        -- PrivateSpaces would match in both directions, each spurious
        -- direction producing a spurious LockedDoor control strategy, and the
        -- threat's own pattern binds a LockedDoor, so the two errors multiply.
        -- Vestibule-Office and Office-StrongRoom would contribute four each.
        let cm  = test1SystemModel
            ofType ty = [ n | n <- Set.toList (qObjects (tgBase cm))
                            , lhObj (fibMap cm) n == ty ]
        assertEqual "five Entrances in the model"
          5 (length (ofType entranceNode))
        assertEqual "and one blocked-exit threat for each"
          5 (length (ofType eDSPES6Node))
        -- S.P.SBPS.3 is symmetric, so a door between two private spaces has a
        -- threat in each direction; the LockedDoor strategy is one for each
        -- Entrance that has a lock, whichever direction the threats run, so
        -- it is the number of Entrances.
        assertEqual "one LockedDoor per Entrance"
          5 (length (ofType lockedDoorCSNode))
        -- The reverse direction is what was removed, so it must be a door
        -- between two private spaces that lost its duplicate.  Both of the
        -- model's private-private doors are still present exactly once.
        assertEqual "the private-private doors are not double counted"
          2 (length [ d | d <- ofType entranceNode
                        , name d `elem` [ "test1:Vestibule-Office"
                                        , "test1:Office-StrongRoom" ] ])
    )
  ]

name :: NodeId -> String
name (NodeId s) = s

-- | The distinct non-leaf domain types the model instantiates — empty exactly
-- when 'Spyderisk.Model.Domain.isConcrete' holds.
abstractTypes :: SystemModel -> [NodeId]
abstractTypes cm = Set.toList (Set.fromList
  [ t
  | n <- Set.toList (qObjects (tgBase cm))
  , let t = lhObj (fibMap cm) n
  , not (isLeaf (tgPreorder (domainGraph spacesDomainFull)) t) ])

-- | @test1@ with its asset properties and then the given threat rules — the
-- same staging "Test.Spyderisk.Pipeline" uses, restricted to one rule so the
-- match under test is the only thing that fired.
--
-- __Widened, not narrow__: the caller identifies a matched instance by the
-- asset it @involves@, and that edge is not part of the narrow
-- 'Spyderisk.Model.System.CausalModel'.
firedWith :: [CausalRule] -> SystemModel
firedWith rs =
  case closure (map getCausalRule assetPropertyRules) (widenToSystem spacesDomainFull test1StructuralModel) of
    Left  e   -> error ("asset properties: " ++ e)
    Right cm0 -> case applyRules (map getCausalRule rs) cm0 of
      Left  e   -> error ("threat rules: " ++ e)
      Right cm1 -> cm1

edgesOfType :: SystemModel -> EdgeId -> [(NodeId, NodeId)]
edgesOfType cm de =
  [ st | (eid, st) <- Map.toList (qArrows (tgBase cm)), lhArr (fibMap cm) eid == de ]
