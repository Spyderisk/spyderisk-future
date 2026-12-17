{-# LANGUAGE DataKinds #-}

-- | __Arities and populations, derived as the rules fire__ —
-- "Spyderisk.Model.Generate", which is laws D1–D5.
--
-- The model is @test1@ with populations attached, rather than a new fixture:
-- generation reads the structural model's populations and the bindings of each
-- match, so changing the populations is enough to walk the D2\/D3 table.
--
-- Two rules are needed, because @k@ — how many instances of a folded role one
-- threat sees — is 'Spyderisk.Likelihood.Input.Grounding.fanOut' of the relation the
-- fold travels along, and the domain gives @with@ and its two subtypes
-- different arities:
--
-- @
--   S.D.nBPS.0   space UNIQUE, boundaries FOLDED, reached by @to@\/@from@
--                which are ManyToOne, so k = n(boundary) \/ n(space)
--   E.D.BnS.0    boundary UNIQUE, spaces FOLDED, reached by plain @with@
--                which is AnyAny, so k = n(space) and every threat sees
--                the whole class
-- @
--
-- so the rows come out as
--
-- @
--   n(T) = 3 offices,    k = 2 boundaries each, n(C) = 6   ManyToOne, tiling
--   n(T) = 3 offices,    k = 1,                 n(C) = 1   OneToMany
--   n(T) = 3 offices,    k = 1,                 n(C) = 3   OneToOne
--   n(T) = 3 boundaries, k = 2 spaces,          n(C) = 2   AnyAny,    overlap
-- @
--
-- __Quantifiers are not checked here__: generation does not produce them.  A
-- causal edge's quantifier follows from the node kind it points at, and
-- "Spyderisk.Infer.Solver.Translate" computes it alongside polarity and the
-- combinator.
module Test.Spyderisk.GenerateSpec (tests) where

import Control.Monad (foldM)
import Data.List (nub, sort)
import Data.Maybe (fromJust)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.TypedGraph
import Math.Quiver (emptyQuiver, addObject, addArrow)
import Math.Preorder (trivialPreorder)
import Math.TypedGraph.Rewrite (mkRule, mkDistinctConstraints)
import Spyderisk.Model.Generate
import Spyderisk.Model.Domain
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Spyderisk.Model.Arity
import Spyderisk.Vocab.Cardinality (Cardinality(..), composeArity, srcCard, trgCard)
import Spyderisk.Likelihood.Input.Grounding
import Spyderisk.Model.System (SystemModel)
import Spyderisk.Model.Compare (modelGraph)
import Math.Isomorphism (Verdict(..), isomorphism)

import Test.Harness
import Test.Spyderisk.Pipeline (test1StructuralModel)
import Test.Spyderisk.Spaces.Domain
import Test.Spyderisk.Spaces.Rules.AssetProperty (assetPropertyRules)
import Test.Spyderisk.Spaces.Rules.ThreatRules
  ( sDnBPS0Rule, eDbnS0Rule, sISBPSoB8RuleA, sCSBSmE3Rule, bCSBS8Rule, bCSBS8BothSides, bCSBS8Stranger
  , threatCausalRules )
import Test.Spyderisk.Spaces.TangibleModel

-- ---------------------------------------------------------------------------

-- | The spaces domain with the asset-property rules and one chosen threat rule,
-- so that a test can watch a single rule's firings.
domainWith :: [CausalRule] -> DomainModel
domainWith rs = fromJust $
  mkDomainModel
    spacesStructuralDomainGraph spacesCausalDomainGraph spacesDomainConnectors
    spacesArityAnnotation spacesRoleAnnotation
    []
    (map getCausalRule assetPropertyRules ++ map getCausalRule rs)

-- | The spaces domain with exactly these rules, in this order.
domainOrdered :: [CausalRule] -> DomainModel
domainOrdered rs = fromJust $
  mkDomainModel
    spacesStructuralDomainGraph spacesCausalDomainGraph spacesDomainConnectors
    spacesArityAnnotation spacesRoleAnnotation
    []
    (map getCausalRule rs)

noWayOutDomain, dangerousBoundaryDomain :: DomainModel
noWayOutDomain          = domainWith [sDnBPS0Rule]
dangerousBoundaryDomain = domainWith [eDbnS0Rule]

-- ---------------------------------------------------------------------------
-- A rule no population could be derived from, whatever model it is run on.

-- | __Three spaces in a triangle__, all of them unique roles.
--
-- The threat would stand for one instance per @(s1, s2, s3)@ tuple, and there
-- is no such count: the three relations constrain the tuples in a way that
-- depends on a correlation no model states.  A product along a tree is what
-- "Spyderisk.Model.Generate" can compute, and this is not a tree.
--
-- Built by hand because no rule of the spaces domain is malformed, which is the
-- point — 'causalRuleDefects' has to be shown biting on something.
triangleRule :: ModelRule
triangleRule = fromJust $ do
  let dom = lhSrc (fibMap spacesDomainGraph)
      spaceNs = [NodeId "s1", NodeId "s2", NodeId "s3"]
      relNs   = [NodeId "r12", NodeId "r23", NodeId "r31"]
      -- r12 joins s1 to s2, r23 joins s2 to s3, r31 joins s3 to s1.
      ends    = [ (NodeId "r12", NodeId "s1", NodeId "s2")
                , (NodeId "r23", NodeId "s2", NodeId "s3")
                , (NodeId "r31", NodeId "s3", NodeId "s1") ]
      srcE r  = EdgeId (unNode r ++ "-src")
      trgE r  = EdgeId (unNode r ++ "-tgt")
      invE n  = EdgeId ("inv-" ++ unNode n)
      unNode (NodeId n) = n
      threat  = NodeId "t"

      lhsNodes = spaceNs ++ relNs
      lhsEdges = concat [ [(srcE r, r, s), (trgE r, r, t)] | (r, s, t) <- ends ]
      rhsNodes = lhsNodes ++ [threat]
      rhsEdges = lhsEdges ++ [ (invE n, threat, n) | n <- spaceNs ]

      nodeTypes ns = fromList
        ([ (n, spaceNode)       | n <- ns, n `elem` spaceNs ] ++
         [ (n, withRelTypeNode) | n <- ns, n `elem` relNs   ] ++
         [ (n, sDnBPS0Node)     | n <- ns, n == threat      ])
      edgeTypes es = fromList
        [ (e, ty) | (e, _, _) <- es
        , let ty | e `elem` map (srcE . fst3) ends = e_with_src
                 | e `elem` map (trgE . fst3) ends = e_with_tgt
                 | otherwise                       = e_sDnBPS0_involves_space ]
      fst3 (a, _, _) = a

      build ns es = do
        base <- foldM (flip addObject) emptyQuiver ns
                  >>= \q -> foldM (\acc (e, s, t) -> addArrow e s t acc) q es
        mkTypedGraph
          LaxQuiverHom { lhSrc    = PQuiver base trivialPreorder trivialPreorder
                       , lhTrg    = dom
                       , lhObjMap = nodeTypes ns
                       , lhArrMap = edgeTypes es }
          spacesDomainGraph

  lhsTG <- build lhsNodes lhsEdges
  rhsTG <- build rhsNodes rhsEdges
  plain <- mkQuiverHom (pqBase (lhSrc (fibMap lhsTG))) (pqBase (lhSrc (fibMap rhsTG)))
             (fromList [ (n, n) | n <- lhsNodes ] :: PlainMap NodeId NodeId)
             (fromList [ (e, e) | (e, _, _) <- lhsEdges ] :: PlainMap EdgeId EdgeId)
  emb   <- mkInjQuiverHom plain
  mkRule lhsTG rhsTG emb (mkDistinctConstraints Set.empty)

-- ---------------------------------------------------------------------------

-- | The generated model, widened back to 'SystemModel', its recipes and its
-- arities.  No population enters: generation is monomorphic, and 'facts' is
-- what reads a grounding out of it.
--
-- __Widened, not narrow__: the helpers below identify a threat by the asset
-- it @involves@, and that edge connects the causal and structural halves, so
-- it is not part of the narrow 'Spyderisk.Model.System.CausalModel'
-- generation itself returns — 'generateCausalModelWide' is what still has it.
generate :: DomainModel -> (SystemModel, PopRecipes, CausalArities)
generate dm = case generateCausalModelWide dm noRelationArities test1StructuralModel of
  Right r -> r
  Left es -> error ("generation refused: " ++ show es)

-- | The two generated models, widened. Populations do not affect matching, so
-- the graph is the same whatever they are, and these can be shared across the
-- tests.
noWayOut, dangerousBoundary :: SystemModel
noWayOut          = model (generate noWayOutDomain)
dangerousBoundary = model (generate dangerousBoundaryDomain)

model :: (SystemModel, PopRecipes, CausalArities) -> SystemModel
model (cm, _, _) = cm

-- | Populations, on top of the all-singleton default.  There is nothing else
-- to supply: a relation's degree is 'Spyderisk.Likelihood.Input.Grounding.fanOut' of the
-- arity the domain gives its type.
pops :: [(Nid 'System, Int)] -> Grounding Int
pops ps = Map.fromList ps

-- | The populations a model's firings derived: the recipes generation
-- recorded, evaluated against the stated ones.
facts :: DomainModel -> [(Nid 'System, Int)] -> Grounding Int
facts dm ps = case groundWith rs (pops ps) of
    Right g -> g
    Left es -> error ("grounding refused: " ++ show es)
  where (_, rs, _) = generate dm

-- | The arities a model's firings derived.
--
-- __It takes no grounding__, and that is the point: 'generateCausalModel' has
-- no population argument to give it one.  The law that the arities do not move
-- when the populations do used to be a test comparing two calls; it is now a
-- fact about the type, and what the tests below check is the semantic half of
-- it --- that a relation's /declared/ arity is what comes out, at singleton
-- classes exactly as at large ones.
wiring :: DomainModel -> CausalArities
wiring dm = let (_, _, cas) = generate dm in cas

edgesOfType :: SystemModel -> EdgeId -> [(Eid 'System, (Nid 'System, Nid 'System))]
edgesOfType cm de =
  [ (Eid e, (Nid s, Nid t))
  | (e, (s, t)) <- Map.toList (qArrows (tgBase cm)), lhArr (fibMap cm) e == de ]

-- | The asset that owns a property class.
ownerOf :: SystemModel -> Map.Map (Nid 'System) (Nid 'System)
ownerOf cm = Map.fromList
  [ (t, s) | (_, (s, t)) <- edgesOfType cm e_asset_physDanger ]

-- | The threat whose space is the given asset.
threatFor :: Nid 'System -> Nid 'System
threatFor asset =
  case [ t | (_, (t, a)) <- edgesOfType noWayOut e_sDnBPS0_involves_space
           , a == asset ] of
    (t : _) -> t
    []      -> error "no threat for that space"

-- | The arities of a threat's folded (boundary) causes, labelled by which
-- boundary asset each one came from.
boundaryArities :: CausalArities -> Nid 'System -> [(String, Arity)]
boundaryArities cf t = sort
  [ (name (owner Map.! c), ar)
  | (e, (s, c)) <- edgesOfType noWayOut e_sDnBPS0_causedBy_physDanger
  , s == t
  , Just ar <- [causalArity cf e] ]
  where
    owner           = ownerOf noWayOut
    name = (\(NodeId n) -> n) . unNid

-- | The arities of an @E.D.BnS.0@ threat's folded (space) causes, labelled by
-- which space the Fire sits on.
spaceArities :: CausalArities -> Nid 'System -> [(String, Arity)]
spaceArities cf t = sort
  [ (name (owner Map.! c), ar)
  | (e, (s, c)) <- edgesOfType dangerousBoundary e_eDbnS0_causedBy_fire
  , s == t
  , Just ar <- [causalArity cf e] ]
  where
    owner = Map.fromList
      [ (c, a) | (_, (a, c)) <- edgesOfType dangerousBoundary e_space_fire ]
    name = (\(NodeId n) -> n) . unNid

-- | The @E.D.BnS.0@ threat on a given boundary.
boundaryThreatFor :: Nid 'System -> Nid 'System
boundaryThreatFor b =
  case [ t | (_, (t, x)) <- edgesOfType dangerousBoundary e_eDbnS0_involves_boundary
           , x == b ] of
    (t : _) -> t
    []      -> error "no boundary threat for that boundary"

-- Two of test1's boundary classes meet the Office, which is what makes it the
-- interesting space: one of them can be given a population while the other
-- stays a unit, so one threat carries two different arities.
office, vestOffice, officeWorld, relVO :: Nid 'System
office      = Nid nOffice
vestOffice  = Nid nVestibuleOffice
officeWorld = Nid nOfficeWorld
relVO       = Nid nVOtoOffice     -- Vestibule-Office --to--> Office, ManyToOne

-- test1's one plain Boundary, and the two Spaces it is @with@.  This is the
-- only place a plain @with@ appears, and so the only route to AnyAny.
worldStreet, world, street :: Nid 'System
worldStreet = Nid nWorldStreet
world       = Nid nWorld
street      = Nid nStreet

-- ---------------------------------------------------------------------------
-- A control strategy with two controls

-- | @B.C.SBS.8@ and one strategy that needs the @Policed@ control of the
-- outside space and of the inside space.
bothSidesDomain, strangerDomain :: DomainModel
bothSidesDomain = domainWith [bCSBS8Rule, fst bCSBS8BothSides, snd bCSBS8BothSides]
strangerDomain  = domainWith [bCSBS8Rule, fst bCSBS8Stranger,  snd bCSBS8Stranger]

bothSides :: (SystemModel, PopRecipes, CausalArities)
bothSides = generate bothSidesDomain

-- | Each strategy of the model, with the assets that have its controls.
strategyOwners' :: SystemModel -> [(Nid 'System, [Nid 'System])]
strategyOwners' cm =
  [ (c, sort ctlOwners)
  | (c, ctls) <- Map.toList byStrategy
  , let ctlOwners = [ a | ctl <- ctls, a <- Map.findWithDefault [] ctl owner ] ]
  where
    byStrategy = Map.fromListWith (++)
      [ (s, [t]) | (_, (s, t)) <- edgesOfType cm e_policedOutside_hasControl_policed ]
    owner = Map.fromListWith (++)
      [ (t, [s]) | (_, (s, t)) <- edgesOfType cm e_space_policed ]

-- | The strategy for the Street and the Barn, which the model has once
-- although the threat runs between them both ways.
streetBarn :: Nid 'System
streetBarn = case [ c | (c, os) <- strategyOwners' (model bothSides)
                      , os == sort [Nid nStreet, Nid nBarn] ] of
  [c] -> c
  cs  -> error ("expected one strategy for the Street and the Barn, found " ++ show (length cs))

-- ---------------------------------------------------------------------------

-- | Arities and populations derived by "Spyderisk.Model.Generate" — laws D1 to D5.
--
-- Checks: an all-singleton model is 'Spyderisk.Vocab.Cardinality.OneToOne'
-- throughout; D1, the threat's population is its unique roles'; D3, tiling is
-- 'Spyderisk.Vocab.Cardinality.ManyToOne' and total overlap is
-- 'Spyderisk.Vocab.Cardinality.AnyAny', both decided by the __declared__ arity;
-- that __the arities do not move when the populations do__; that an arity no
-- population annotation can realise is a fact about the annotation, reported by
-- 'Spyderisk.Likelihood.Input.Grounding.checkCoherence' rather than by refusing to
-- generate; D5, a property class is as big as its asset; and that the unique
-- role's own cause is unaffected by the fold.
tests :: [Test]
tests =
  [ ( "generate/ALL-SINGLETON-DOES-NOT-COLLAPSE-THE-ARITIES"
    , do
        let cf = facts  noWayOutDomain []
            w  = wiring noWayOutDomain
            t  = threatFor office
        -- @to@ is declared ManyToOne, and that is what every folded cause
        -- derives --- at singleton classes exactly as at large ones.  Many
        -- entrances MAY lead to one space; that the system currently holds one
        -- of each is a fact about the annotation, not about the wiring.
        assertEqual "the declared wiring, not the instance counts"
          [ ("test1:Office-StrongRoom", ManyToOne)
          , ("test1:Office-World",      ManyToOne)
          , ("test1:Vestibule-Office",  ManyToOne) ]
          (boundaryArities w t)
        assertEqual "the threat is a unit" 1 (populationOf cf t)
        -- The collapse to a bijection still happens --- at singleton
        -- populations all four arities have a fan-out of one --- but it
        -- happens in the calculator, where the two are read together.  See
        -- "Test.Infer.ArityInvarianceSpec".
    )

  , ( "generate/D1-the-threat's-population-is-its-UNIQUE-role's"
    , do
        let cf = facts noWayOutDomain [(office, 3)]
        assertEqual "one threat instance per office"
          3 (populationOf cf (threatFor office))
        -- And the folded role does not multiply it: the boundaries are
        -- gathered onto the one threat, not enumerated beside it.
        let cf' = facts noWayOutDomain [(office, 3), (vestOffice, 6)]
        assertEqual "still one per office, with six boundaries folded in"
          3 (populationOf cf' (threatFor office))
    )

  , ( "generate/D3-TILING-is-a-fact-about-the-WIRING-and-fit-is-one-about-the-POPULATIONS"
    , do
        -- The tiling itself is checked above, where the derived wiring is.
        -- What is left here is the other side of the separation: an annotation
        -- that no wiring @to@ admits is reported as an annotation fault, not
        -- by bending the arity to fit it.  One boundary against three offices
        -- through a ManyToOne relation is such an annotation.
        assertBool "the annotation that does not fit is incoherent"
          (not (null (checkCoherence (pops [(office, 3)])
                        [( Nid nOSfromOffice, Arity Many One
                         , Nid nOfficeStrongRoom, office )])))
        -- And generation is unaffected by it: the wiring is what it is.
        assertEqual "while the derived wiring stands"
          [ ("test1:Office-StrongRoom", ManyToOne)
          , ("test1:Office-World",      ManyToOne)
          , ("test1:Vestibule-Office",  ManyToOne) ]
          (boundaryArities (wiring noWayOutDomain) (threatFor office))
    )

  , ( "generate/D3-TOTAL-OVERLAP-is-AnyAny"
    , do
        -- The @with@ relation is AnyAny: a Boundary is @with@ a Space on each
        -- side and a Space has many Boundaries, so every threat instance sees
        -- the whole space class.  k = n(C), whatever n(T) is.
        let ps = [(worldStreet, 3), (world, 2), (street, 2)]
            cf = facts  dangerousBoundaryDomain ps
            w  = wiring dangerousBoundaryDomain
        assertEqual "every boundary threat sees the whole space class"
          [ ("test1:Street", Arity Many Many)
          , ("test1:World",  Arity Many Many) ]
          (spaceArities w (boundaryThreatFor worldStreet))
        assertEqual "and n(T) is the unique role's, the boundary's"
          3 (populationOf cf (boundaryThreatFor worldStreet))
        -- AnyAny is what @with@ DECLARES, so it is what generation derives
        -- whatever the spaces hold --- and 'wiring' takes no grounding to hold
        -- anything, so the two readings cannot differ.  At singleton spaces
        -- the fold does gather a single member, but that is the calculator
        -- reading the arity at the populations, not the arity being a
        -- different arity; see "Test.Infer.ArityInvarianceSpec".
        -- The populations still vary, and still do not enter the wiring.
        assertEqual "a singleton grounding gives singleton spaces"
          1 (populationOf (facts dangerousBoundaryDomain []) world)
    )

  , ( "generate/an-ARITY-THAT-DOES-NOT-FIT-is-a-fact-about-the-POPULATIONS"
    , do
        -- 7 boundaries onto 3 offices through a ManyToOne relation: no
        -- biregular wiring realises that, since 7 is not a multiple of 3.
        --
        -- It is the ANNOTATION that is at fault, not the model, so
        -- 'checkCoherence' is what reports it and generation is unaffected:
        -- the relation still declares that its instances tile, and that is
        -- what the derivation reads.
        let ps = pops [(office, 3), (vestOffice, 7)]
        assertBool "the arity does not fit the two populations"
          (not (null (checkCoherence ps [(relVO, Arity Many One, vestOffice, office)])))
        case generateCausalModel noWayOutDomain noRelationArities
               test1StructuralModel of
          Left errs -> assertBool ("unexpected refusal: " ++ show errs) False
          Right (_, _, cas) ->
            assertEqual "and the tiling the relation declares still holds"
              [("test1:Vestibule-Office", Arity Many One)]
              [ p | p@(nm, _) <- boundaryArities cas (threatFor office)
                  , nm == "test1:Vestibule-Office" ]
    )

  , ( "generate/D5-a-property-class-is-as-big-as-its-asset"
    , do
        let cf = facts noWayOutDomain [(office, 3), (vestOffice, 6)]
            danger a = case [ c | (_, (s, c)) <- edgesOfType noWayOut e_asset_physDanger
                                , s == a ] of
                         (c : _) -> c
                         []      -> error "no PhysicalDanger on that asset"
        assertEqual "the office's danger"   3 (populationOf cf (danger office))
        assertEqual "the boundary's danger" 6 (populationOf cf (danger vestOffice))
        assertEqual "and a unit stays one"
          1 (populationOf cf (danger officeWorld))
        -- The asset-property rule created these, so its own firing is what
        -- gave them their size; no later pass had to go looking for an owner.
    )

  , ( "generate/the-UNIQUE-role's-own-cause-is-unaffected-by-the-fold"
    , do
        -- Fire in the space is a unique-role cause: k = 1, and n(T) = n(C)
        -- because the threat is one per space.  A bijection, whatever the
        -- boundaries do.
        let w     = wiring noWayOutDomain
            t     = threatFor office
            fires = [ ar
                    | (e, (s, _)) <- edgesOfType noWayOut e_sDnBPS0_causedBy_fire
                    , s == t, Just ar <- [causalArity w e] ]
        assertEqual "one fire cause, in bijection" [Arity One One] fires
    )

  , ( "generate/D4-the-effect-edge-follows-the-same-rule"
    , do
        let w       = wiring noWayOutDomain
            t       = threatFor office
            induced = [ ar
                      | (e, (s, _)) <- edgesOfType noWayOut e_sDnBPS0_induces_physDanger
                      , s == t, Just ar <- [causalArity w e] ]
        -- One threat per office, one danger per office: a bijection.
        assertEqual "in bijection" [Arity One One] induced
    )

  , ( "generate/D4-an-effect-on-a-FOLDED-role-is-wired-like-a-folded-cause-turned-round"
    , do
        -- S.IS.BPSoB.8 induces Accessible on its space, a unique role, and on
        -- each other boundary of the space, a folded one.  The threat is one for
        -- each door of the space, so an exit is in the threat of every other
        -- door: the exits are SHARED, AnyAny, even though each is related to
        -- one space.  The space's own Accessible is induced by the threat of
        -- each door, and each threat induces one: ManyToOne.
        let d          = domainWith [sISBPSoB8RuleA]
            (cm, _, _) = generate d
            w          = wiring d
            arities ty = nub [ ar
                             | (e, _) <- edgesOfType cm ty
                             , Just ar <- [causalArity w e] ]
        assertEqual "the exits are shared by the threats of the space"
                    [AnyAny] (arities e_sISBPSoB8_induces_exitAccessible)
        assertEqual "and the space is induced by the threat of each door"
                    [ManyToOne] (arities e_sISBPSoB8_induces_accessible)
    )

  , ( "generate/ROLES-ARE-SLOTS-a-unique-and-a-folded-role-may-share-an-asset"
    , do
        -- S.C.SBSmE.3: the door is one of the entrances of the inside space, so
        -- the Door fills the unique door role and the folded exit role.  Its
        -- Accessible belongs to the first, and is one cause for each threat;
        -- its CriminalAccess belongs to the second, and is several.  Told apart
        -- by the asset, both would be wired as the fold's.
        let d          = domainWith [sCSBSmE3Rule]
            (cm, _, _) = generate d
            w          = wiring d
            arities ty = nub [ ar
                             | (e, _) <- edgesOfType cm ty
                             , Just ar <- [causalArity w e] ]
        assertBool ("one Accessible for each threat: " ++ show (arities e_sCSBSmE3_causedBy_accessible))
                   (all ((== One) . srcCard) (arities e_sCSBSmE3_causedBy_accessible))
        assertBool ("several CriminalAccess for each threat: " ++ show (arities e_sCSBSmE3_causedBy_criminalAccess))
                   (all ((== Many) . srcCard) (arities e_sCSBSmE3_causedBy_criminalAccess))
    )

  , ( "closure/THE-RESULT-DOES-NOT-DEPEND-ON-THE-ORDER-OF-THE-RULES"
    , do
        -- The blocked-exit threat needs the LockedDoor strategy that the
        -- intrusion threat makes, so a rule listed before the one it depends on
        -- must still find what that one makes.  The closure is the same whatever
        -- the order, property rules and threat rules mixed.
        let rules   = assetPropertyRules ++ threatCausalRules
            orders  = [ ("listed order", rules)
                      , ("reversed", reverse rules)
                      , ("threats first", threatCausalRules ++ assetPropertyRules)
                      , ("rotated", let (a, b) = splitAt 23 rules in b ++ a) ]
            run rs  = generate (domainOrdered rs)
            (m0, _, c0) = run rules
            arities c   = sort (map show (Map.elems c))
        mapM_ (\(nm, rs) -> do
                  let (m, _, c) = run rs
                  assertBool (nm ++ ": the same model") (case isomorphism (modelGraph m0) (modelGraph m) of
                                                          Isomorphic _ -> True
                                                          _            -> False)
                  assertEqual (nm ++ ": the same arities") (arities c0) (arities c))
              orders
    )

  , ( "generate/a-MALFORMED-RULE-is-rejected-when-the-DOMAIN-is-built"
    , do
        -- Every rule of the spaces domain can be derived from, which is why
        -- 'spacesDomainFull' exists at all.
        assertEqual "the spaces rules are clean"
          [] (concatMap (causalRuleDefects spacesDomainGraph spacesRoleAnnotation)
                        (map getCausalRule (assetPropertyRules ++ [sDnBPS0Rule, eDbnS0Rule])))
        -- A triangle of unique roles is not a tree, so no product counts its
        -- tuples.  Reported against the rule's own PATTERN nodes: this is a
        -- statement about the rule, made before any model exists.
        assertEqual "a triangle of unique roles is refused"
          [RuleCyclicRoles (Nid (NodeId "t"))
                           [Nid (NodeId "s1"), Nid (NodeId "s2"), Nid (NodeId "s3")]]
          (causalRuleDefects spacesDomainGraph spacesRoleAnnotation triangleRule)
        -- And a domain carrying it cannot be built.
        assertEqual "and no domain model can carry it"
          True
          (null (mkDomainModel spacesStructuralDomainGraph spacesCausalDomainGraph
                               spacesDomainConnectors spacesArityAnnotation
                               spacesRoleAnnotation [] [triangleRule]))
    )

  , ( "generate/an-UNREACHABLE-FOLD-is-refused-by-the-same-check"
    , do
        -- The other defect, on a rule that is otherwise fine: declare the
        -- space folded as well as the boundary, and S.D.nBPS.0 has no unique
        -- role left for either fold to hang off.  How many of each one threat
        -- sees is then unstated, and the rule cannot be derived from.
        let allFolded = Map.insert (Eid e_sDnBPS0_involves_space) NonUniqueRole
                          spacesRoleAnnotation
        assertEqual "both folds lose their anchor"
          [ RuleUnreachableRole (Nid (NodeId "pd:nBPS0-threat")) (Nid (NodeId "pd:boundary"))
          , RuleUnreachableRole (Nid (NodeId "pd:nBPS0-threat")) (Nid (NodeId "pd:space")) ]
          (sort (causalRuleDefects spacesDomainGraph allFolded
                                   (getCausalRule sDnBPS0Rule)))
        -- The same rule under the domain's real annotation is clean, so this
        -- is the ANNOTATION being checked against the pattern, not the pattern
        -- alone.
        assertEqual "and is clean under the annotation the domain states"
          [] (causalRuleDefects spacesDomainGraph spacesRoleAnnotation
                                (getCausalRule sDnBPS0Rule))
    )

  , ( "generate/the-domain-says-WHICH-ROLE-IS-FOLDED"
    , do
        -- Flip the annotation and the same model derives differently: with the
        -- boundary declared unique it would be part of the threat's identity,
        -- so k = 1 and the arity changes.  This is the one input generation
        -- cannot compute for itself.
        assertEqual "the spaces domain folds exactly five roles"
          (sort [ Eid e_bISBnUS8_involves_publicSpace
                , Eid e_eDbnS0_involves_space
                , Eid e_sDnBPS0_involves_boundary
                , Eid e_sCSBSmE3_involves_exit
                , Eid e_sISBPSoB8_involves_exit ])
          (sort [ e | (e, u) <- Map.toList spacesRoleAnnotation
                    , u == NonUniqueRole ])
    )
  , ( "strategy/A-STRATEGY-IS-ONE-FOR-EACH-COMBINATION-OF-THE-ASSETS-BEHIND-ITS-CONTROLS"
    , do
        -- The threat runs between the Street and the Barn both ways, and each
        -- direction asks for the Policed control of both.  It is one strategy.
        let (cm, rs, _) = bothSides
        assertEqual "one strategy for the pair, not one for each direction"
          1 (length [ () | (_, os) <- strategyOwners' cm
                         , os == sort [Nid nStreet, Nid nBarn] ])
        -- It is counted once, by the firing that created it, over both assets,
        -- joined by the relation the entrance gives them: each reaches the
        -- other through a ManyToOne and a OneToMany, which is AnyAny.
        assertEqual "its recipe is over both assets, and joins them"
          [PopRecipe (sort [Nid nStreet, Nid nBarn])
                     [(minimum [Nid nStreet, Nid nBarn], maximum [Nid nStreet, Nid nBarn], Arity Many Many)]]
          [ r | (c, r) <- rs, c == streetBarn ]
        let at ps = populationOf (facts bothSidesDomain ps) streetBarn
        assertEqual "two streets and three barns: one for each pair"
          6 (at [(Nid nStreet, 2), (Nid nBarn, 3)])
        assertEqual "one street: as many as the barns"
          3 (at [(Nid nStreet, 1), (Nid nBarn, 3)])
        assertEqual "singletons: one" 1 (at [])
    )

  , ( "strategy/EACH-CONTROL-IS-WIRED-BY-WHETHER-ITS-ASSET-DETERMINES-THE-OTHERS"
    , do
        let (cm, _, cas) = bothSides
            toStrategy = [ causalArity cas e
                         | (e, (_, c)) <- edgesOfType cm e_bCSBS8_causedBy_policedOutside
                         , c == streetBarn ]
            ofControls = [ causalArity cas e
                         | (e, (c, _)) <- edgesOfType cm e_policedOutside_hasControl_policed
                         , c == streetBarn ]
        -- Neither space determines the other, nor the door between them.
        assertEqual "both threats take the one strategy, which serves several of each"
          (replicate 2 (Just (Arity One Many))) toStrategy
        assertEqual "each control feeds several instances of it"
          (replicate 2 (Just (Arity One Many))) ofControls
    )

  , ( "strategy/A-CONTROL-ON-A-SPACE-THE-THREAT-DOES-NOT-INVOLVE-IS-REFUSED"
    , do
        case generateCausalModelWide strangerDomain noRelationArities test1StructuralModel of
          Right _ -> assertBool "generation accepted a strategy the threat cannot select" False
          Left es -> assertBool ("refused, but not for that: " ++ show (take 1 es))
                       (not (null [ () | StrategyOwnerNotARole _ _ _ <- es ]))
    )

  , ( "contract/RELATIONS-THROUGH-OTHER-ROLES-ARE-CONTRACTED-ONTO-THE-ROLES-GIVEN"
    , do
        let n = Nid . NodeId
            a = n "a"; b = n "b"; c = n "c"; r = n "r"
        assertEqual "roles joined directly keep the relation"
          [(a, b, Arity Many One)] (contractRelations [(a, b, Arity Many One)] [a, b])
        assertEqual "roles joined through another role get the path's arity"
          [(a, b, Arity Many Many)]
          (contractRelations [(r, a, Arity Many One), (r, b, Arity Many One)] [a, b])
        assertEqual "a path through a given role is not contracted past it"
          [(a, b, Arity One One), (b, c, Arity One One)]
          (contractRelations [(a, b, Arity One One), (b, c, Arity One One)] [a, b, c])
        assertEqual "roles nothing joins stay unjoined" []
          (contractRelations [(a, r, Arity One One)] [a, b])
        assertEqual "one role has nothing to contract" []
          (contractRelations [(a, r, Arity One One)] [a])
    )

  , ( "arity/COMPOSITION-IS-ASSOCIATIVE-WITH-ONETOONE-AS-UNIT"
    , do
        let all4 = [ Arity s t | s <- [One, Many], t <- [One, Many] ]
        assertBool "OneToOne is the unit"
          (and [ composeArity (Arity One One) a == a && composeArity a (Arity One One) == a | a <- all4 ])
        assertBool "and composition is associative"
          (and [ composeArity (composeArity a b) c == composeArity a (composeArity b c)
               | a <- all4, b <- all4, c <- all4 ])
    )

  , ( "arity/REVERSING-A-COMPOSITE-REVERSES-THE-PATH"
    , do
        let all4 = [ Arity s t | s <- [One, Many], t <- [One, Many] ]
        assertBool "reverse (a . b) = reverse b . reverse a"
          (and [ reverseArity (composeArity a b) == composeArity (reverseArity b) (reverseArity a)
               | a <- all4, b <- all4 ])
    )
  ]
