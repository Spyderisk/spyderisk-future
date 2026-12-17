{-# LANGUAGE RankNTypes #-}

-- | __Folds over a non-unique role.__
--
-- The law being checked is the one that distinguishes a fold from a second
-- rule: every firing of a 'Math.TypedGraph.Rewrite.MultiRule' attaches to the
-- /same/ node the kernel
-- created, because its match is required to agree with the kernel's comatch on
-- the shared part.  So a threat with @k@ folded causes is /one/ threat, not
-- @k@ of them.
--
-- Note that none of this involves populations.  @test1@ is all singletons, and
-- a fold is needed there just as much: it is why these two rules were @id@
-- stubs.
module Test.Spyderisk.AmalgamationSpec (tests) where

import Data.List (permutations, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Data.List (sortOn)
import qualified Math.PQuiver.Rewrite as PQR
import Math.Preorder (Preorder)
import Math.TypedGraph
import Math.TypedGraph.Rewrite
  ( applyRules, closure, mkRule, mkMultiRule, mkDistinctConstraints
  , multiRules, lhs, distinct, appConds, acSign, Sign(..) )
import Spyderisk.Model.Domain (CausalRule, causalRules, getCausalRule)
import Spyderisk.Model.Generate (widenToSystem, narrowToCausal)
import Spyderisk.Model.System
  ( SystemModel, TangibleModel, applyStructuralRules )

import Test.Harness
import qualified Test.Spyderisk.Shapes as S
import Test.Spyderisk.Pipeline (spacesDomainFull, test1StructuralModel)
import Test.Spyderisk.Spaces.Domain
import Test.Spyderisk.Spaces.Rules.AssetProperty (assetPropertyRules)
import Test.Spyderisk.Spaces.Rules.ThreatRules

-- ---------------------------------------------------------------------------
-- Running one rule over test1

-- | @test1@ with its asset properties, and then the given threat rules.
--
-- __Widened, not narrow__: the helpers below identify a threat by the asset
-- it @involves@, and that edge connects the causal and structural halves, so
-- it is not part of the narrow 'Spyderisk.Model.System.CausalModel'.
modelWith :: [CausalRule] -> SystemModel
modelWith rs =
  case closure (map getCausalRule assetPropertyRules) (widenToSystem spacesDomainFull test1StructuralModel) of
    Left  e   -> error ("asset properties: " ++ e)
    Right cm0 -> case applyRules (map getCausalRule rs) cm0 of
      Left  e   -> error ("threat rules: " ++ e)
      Right cm1 -> cm1

nodesOfType :: SystemModel -> NodeId -> [NodeId]
nodesOfType cm dn =
  [ n | n <- Set.toList (qObjects (tgBase cm)), lhObj (fibMap cm) n == dn ]

edgesOfType :: SystemModel -> EdgeId -> [(NodeId, NodeId)]
edgesOfType cm de =
  [ st | (eid, st) <- Map.toList (qArrows (tgBase cm)), lhArr (fibMap cm) eid == de ]

name :: NodeId -> String
name (NodeId s) = s

-- | For each threat of the given type: the name of the asset it is @involves@
-- (through the given edge), and how many edges of the folded type it carries.
foldCounts :: SystemModel -> NodeId -> EdgeId -> EdgeId -> [(String, Int)]
foldCounts cm threatType identifyingEdge foldedEdge = sort
  [ (name (Map.findWithDefault (NodeId "?") t owner), Map.findWithDefault 0 t counts)
  | t <- nodesOfType cm threatType ]
  where
    owner  = Map.fromList (edgesOfType cm identifyingEdge)
    counts = Map.fromListWith (+) [ (t, 1 :: Int) | (t, _) <- edgesOfType cm foldedEdge ]

-- ---------------------------------------------------------------------------

-- | Every match of a rule's LHS in a host, as a comparable value.
matchesBy
  :: (forall mh. FinMap mh
      => Hom -> PQR.DistinctConstraints NodeId -> Preorder NodeId
      -> Preorder EdgeId -> QuiverHom mh NodeId EdgeId -> [Hom])
  -> CausalRule -> SystemModel -> [([(NodeId, NodeId)], [(EdgeId, EdgeId)])]
matchesBy finder r host = sortOn id
  [ ( sortOn fst [ (n, qhObj m n) | n <- Set.toList (qObjects (tgBase (lhs rule))) ]
    , sortOn fst [ (e, qhArr m e) | e <- Map.keys (qArrows (tgBase (lhs rule))) ] )
  | m <- finder (toStrictHom (fibMap (lhs rule))) (distinct rule)
                (tgPreorder (fibTgt host)) (tgArrPreorder (fibTgt host))
                (toStrictHom (fibMap host)) ]
  where rule = getCausalRule r

-- | Folds over a non-unique role: 'Math.TypedGraph.Rewrite.MultiRule' applied
-- to the spaces domain of "Test.Spyderisk.Pipeline".
--
-- Checks: the match index agrees with the by-type enumeration; that a fold
-- produces __one threat per unique-role binding__ with every non-unique cause
-- gathered onto it; that the unique role stays a single edge; and that a rule
-- with no multi-rules reproduces the unfolded behaviour.
tests :: [Test]
tests =
  [ ( "match/THE-INDEX-AGREES-WITH-THE-OBVIOUS-VERSION"
    , do
        -- Matching consults an incidence index when a pattern edge's
        -- endpoint is already bound, instead of enumerating every host edge of
        -- that domain type and filtering.  That is 2x on the generation
        -- benchmark and turns a rising growth curve into a flat one, but it is
        -- harder to read than the version it replaced --- so the obvious one
        -- is kept, and this is what makes keeping it worth something.
        --
        -- Checked on the model that has the most to disagree about: every
        -- Entrance relation is typed `from`/`to` while the rules ask for
        -- `with`, so the index is keyed on subtypes throughout.
        let host = modelWith []
        mapM_ (\(nm, r) ->
                assertEqual ("indexed == by-type, " ++ nm)
                  (matchesBy PQR.findAllMatchesByType r host)
                  (matchesBy PQR.findAllMatches       r host))
              [ ("S.D.nBPS.0", sDnBPS0Rule)
              , ("E.D.BnS.0",  eDbnS0Rule)
              , ("S.E.pBPS.9", sEpBPS9Rule) ]
    )

  , ( "fold/S.D.nBPS.0-ONE-THREAT-PER-SPACE-many-boundary-causes"
    , do
        -- test1's private spaces and their boundaries:
        --   Vestibule  — Street-Vestibule, Vestibule-Office            2
        --   Office     — Vestibule-Office, Office-StrongRoom,
        --                Office-World                                  3
        --   Barn       — Street-Barn                                   1
        --   StrongRoom — Office-StrongRoom                             1
        -- Four threats, not seven --- one per space, not one per firing.
        let cm = modelWith [sDnBPS0Rule]
        assertEqual "one threat per private space"
          4 (length (nodesOfType cm sDnBPS0Node))
        assertEqual "boundary causes gathered onto the one threat"
          [ ("test1:Barn", 1), ("test1:Office", 3)
          , ("test1:StrongRoom", 1), ("test1:Vestibule", 2) ]
          (foldCounts cm sDnBPS0Node e_sDnBPS0_involves_space
                                     e_sDnBPS0_causedBy_physDanger)
    )

  , ( "fold/S.D.nBPS.0-the-unique-role-is-still-one-edge"
    , do
        -- The kernel's own causes are unaffected by the fold: exactly one Fire
        -- cause per threat, whatever the boundary count.
        let cm = modelWith [sDnBPS0Rule]
        assertEqual "one Fire cause per threat"
          [ ("test1:Barn", 1), ("test1:Office", 1)
          , ("test1:StrongRoom", 1), ("test1:Vestibule", 1) ]
          (foldCounts cm sDnBPS0Node e_sDnBPS0_involves_space
                                     e_sDnBPS0_causedBy_fire)
    )

  , ( "fold/E.D.BnS.0-every-boundary-folds-its-two-spaces"
    , do
        -- Each of test1's six boundaries touches exactly two spaces.
        let cm = modelWith [eDbnS0Rule]
        assertEqual "one threat per boundary"
          6 (length (nodesOfType cm eDbnS0Node))
        assertEqual "two Fire causes each"
          [ ("test1:Office-StrongRoom", 2), ("test1:Office-World", 2)
          , ("test1:Street-Barn", 2), ("test1:Street-Vestibule", 2)
          , ("test1:Vestibule-Office", 2), ("test1:World-Street", 2) ]
          (foldCounts cm eDbnS0Node e_eDbnS0_involves_boundary
                                    e_eDbnS0_causedBy_fire)
    )

  , ( "fold/NO-FOLD-is-the-old-rule"
    , do
        -- Removing the multi-rule leaves the kernel exactly as it was before
        -- amalgamation: the same threats, and none of the folded edges.
        let folded = modelWith [sDnBPS0Rule]
            bare   = modelWith [sDnBPS0RuleNoFold]
        assertEqual "same threats"
          (length (nodesOfType folded sDnBPS0Node))
          (length (nodesOfType bare   sDnBPS0Node))
        assertEqual "no folded causes at all"
          0 (length (edgesOfType bare e_sDnBPS0_causedBy_physDanger))
        assertEqual "and 7 with the fold --- 2+3+1+1 boundaries"
          7 (length (edgesOfType folded e_sDnBPS0_causedBy_physDanger))
    )

  , ( "fold/TWO-FOLDS-are-independent"
    , do
        -- One fold adding two edges, or two folds over the same pattern each
        -- adding one: the same result.  Folds over a kernel firing do not
        -- interact, they multiply out.
        let one = modelWith [sDnBPS0Rule]
            two = modelWith [sDnBPS0RuleSplitFold]
            counts cm = ( length (edgesOfType cm e_sDnBPS0_causedBy_physDanger)
                        , length (edgesOfType cm e_sDnBPS0_involves_boundary)
                        , length (nodesOfType cm sDnBPS0Node) )
        assertEqual "split fold agrees with the combined one"
          (counts one) (counts two)
        assertEqual "and it is 7 causes, 7 involves, 4 threats"
          (7, 7, 4) (counts one)
    )

  , ( "fold/NO-SPACE-IS-ISOLATED-in-the-faithful-model"
    , do
        -- StrongRoom has a door (Office-StrongRoom) and the Vestibule a
        -- front door (Street-Vestibule), so no space is isolated and no
        -- threat fires with an empty conjunction.
        --
        -- Which also means S.E.pBPS.9, the compliance threat for a modeller
        -- who leaves a space with no boundaries, has no instance here --- as
        -- it should not, the model being well formed.
        --
        -- (S.D.nBPS.0 requires at least one boundary, as the SPARQL rule does;
        -- an optional fold is S.IS.BPSoB.8's.)
        let cm     = modelWith [sDnBPS0Rule]
            causes = Map.fromListWith (+)
                       [ (t, 1 :: Int)
                       | (t, _) <- edgesOfType cm e_sDnBPS0_causedBy_physDanger ]
        assertEqual "every private space has at least one boundary"
          [] [ t | t <- nodesOfType cm sDnBPS0Node
                 , Map.findWithDefault 0 t causes == (0 :: Int) ]
    )

  , ( "cond/REQUIRE-B.IS.BnUS.8-fires-only-where-there-IS-a-public-space"
    , do
        -- Slide 26: one threat per Boundary that involves ONE OR TWO adjacent
        -- Public Spaces.  test1's public spaces are World and Street, so:
        --   World-Street       World, Street    2
        --   Street-Barn        Street           1
        --   Street-Vestibule   Street           1
        --   Office-World       World            1
        --   Vestibule-Office   none             NO THREAT
        --   Office-StrongRoom  none             NO THREAT
        -- "One or two" is not "zero or more", so this needs a Require --- a
        -- boundary between two private spaces is not made accessible here.
        let cm = modelWith threatCausalRules
        assertEqual "four of the six boundaries qualify"
          4 (length (nodesOfType cm bISBnUS8Node))
        assertEqual "and the public spaces are folded onto them"
          [ ("test1:Office-World", 1), ("test1:Street-Barn", 1)
          , ("test1:Street-Vestibule", 1), ("test1:World-Street", 2) ]
          (foldCounts cm bISBnUS8Node e_bISBnUS8_involves_boundary
                                      e_bISBnUS8_involves_publicSpace)
    )

  , ( "cond/FORBID-S.E.pBPS.9-finds-no-isolated-space"
    , do
        -- The domain's one PROHIBITED role: the compliance threat
        -- fires for a private space with NO boundary at all.  The small model
        -- is well formed, so it must find nothing --- and it is the Forbid
        -- doing the work, since without it the rule would fire for all four
        -- private spaces.
        let cm = modelWith threatCausalRules
        assertEqual "no isolated space in a well-formed model"
          0 (length (nodesOfType cm sEpBPS9Node))
    )

  , ( "fold/the-rule-carries-its-folds"
    , do
        assertEqual "one fold on S.D.nBPS.0"
          1 (length (multiRules (getCausalRule sDnBPS0Rule)))
        assertEqual "two on the split variant"
          2 (length (multiRules (getCausalRule sDnBPS0RuleSplitFold)))
        assertEqual "none on the bare kernel"
          0 (length (multiRules (getCausalRule sDnBPS0RuleNoFold)))
    )

  , ( "fold/mkMultiRule-REFUSES-a-misanchored-fold"
    , do
        -- The anchor must go from the KERNEL'S RHS into the fold's LHS.  Both
        -- ends are checked, because an anchor with the wrong domain would
        -- silently leave the created threat unmatched and the fold would then
        -- attach its edges to whatever else fitted.
        let (kLhs, kRhs, fLhs, fRhs) = sDnBPS0Patterns
            noDist = mkDistinctConstraints Set.empty
            built  = do
              kEmb   <- idEmbedding kLhs kRhs
              fEmb   <- idEmbedding fLhs fRhs
              kernel <- mkRule kLhs kRhs kEmb noDist
              let try anchor = fmap (const ()) (mkMultiRule kernel fLhs fRhs fEmb anchor noDist)
              good   <- idEmbedding kRhs fLhs
              -- domain is the kernel's LHS, not its RHS: no threat in it
              badDom <- idEmbedding kLhs fLhs
              -- codomain is the kernel's RHS, not the fold's LHS
              badCod <- idEmbedding kRhs kRhs
              pure (try good, try badDom, try badCod)
        assertEqual "accepted / refused / refused"
          (Just (Just (), Nothing, Nothing)) built
    )

  , ( "fold/S.C.SBSmE.3-FOLDS-OVER-A-THREE-ROLE-KERNEL"
    , do
        -- The criminality subsystem, and the first
        -- folded rule here whose kernel has more than one unique role.
        --
        -- B.C.SBS.8: three unique roles joined by `with`, one
        -- threat per combination.  Each of the six Boundaries joins two
        -- Spaces, so each gives one combination in each direction: 12.
        let cm = modelWith threatCausalRules
        assertEqual "B.C.SBS.8: one per boundary per direction"
          12 (length (nodesOfType cm bCSBS8Node))
        assertEqual "S.C.SBSmE.3 has the same kernel, so the same count"
          12 (length (nodesOfType cm sCSBSmE3Node))

        -- __And the fold is what the extra role buys.__  Slide 30: "involving
        -- all Entrances to/from the destination Space".  So each threat
        -- gathers one cause per Entrance adjacent to its INSIDE space, and the
        -- number is a property of the space rather than of the threat.
        assertEqual "each threat folds its inside space's Entrances"
          [ ("test1:Barn", 1)
          , ("test1:Office", 3), ("test1:Office", 3), ("test1:Office", 3)
          , ("test1:Street", 2), ("test1:Street", 2), ("test1:Street", 2)
          , ("test1:StrongRoom", 1)
          , ("test1:Vestibule", 2), ("test1:Vestibule", 2)
          , ("test1:World", 1), ("test1:World", 1) ]
          (foldCounts cm sCSBSmE3Node
                      e_sCSBSmE3_involves_inside e_sCSBSmE3_involves_exit)

        -- __The kernel's distinctness constraint is load-bearing, and it was
        -- missing from the builder.__  Slide 30 lists `Outside ≠ Inside` as
        -- one of the rule's four relationships.  Every earlier folded rule had
        -- a single unique role, so 'mkFoldedThreatRule' hardcoded an empty
        -- constraint set and nothing revealed it; without the constraint this
        -- rule matches a space against itself and produces 24 threats where
        -- the source asks for 12.  The builder now takes the kernel's
        -- constraints, and this is the count that catches it.
        assertEqual "no threat has the same space outside and inside"
          [] [ t
             | (t, i) <- edgesOfType cm e_sCSBSmE3_involves_inside
             , (t', o) <- edgesOfType cm e_sCSBSmE3_involves_outside
             , t == t', i == o ]
    )

  , ( "cond/EXISTENCE-IS-DECIDED-PER-RULE"
    , do
        -- Whether a fold may be empty is declared by the rule.
        --
        -- The default: a non-unique role is
        -- "fulfilled by ZERO OR MORE assets per threat", so a fold with no
        -- condition may be empty and the threat exists for its unique roles
        -- alone.  A rule that needs at least one instance carries a Require.
        -- The SPARQL rules need one in E.D.BnS.0, S.D.nBPS.0 and S.C.SBSmE.3
        -- (an inner join), and make it optional in S.IS.BPSoB.8 (OPTIONAL);
        -- the Haskell rules say the same.
        assertEqual "E.D.BnS.0 requires an adjacent space"
          [Require] (map acSign (appConds (getCausalRule eDbnS0Rule)))
        assertEqual "S.D.nBPS.0 requires a boundary"
          [Require] (map acSign (appConds (getCausalRule sDnBPS0Rule)))
        assertEqual "S.C.SBSmE.3 requires an exit"
          [Require] (map acSign (appConds (getCausalRule sCSBSmE3Rule)))
        assertEqual "S.IS.BPSoB.8 does not: its exit is optional"
          [] (map acSign (appConds (getCausalRule sISBPSoB8RuleA)))
        assertEqual "B.IS.BnUS.8 requires its public space"
          [Require] (map acSign (appConds (getCausalRule bISBnUS8RuleA)))
        assertEqual "S.E.pBPS.9 forbids its exit"
          [Forbid]  (map acSign (appConds (getCausalRule sEpBPS9Rule)))

        -- A required fold with nothing to fold gives no threat; an optional
        -- one still gives its threat, with no cause from the empty role.  The
        -- reference model has no isolated space, so it is shown on one built
        -- to have it.
        let lonely = pipelineOf (S.build ["Hermitage"] [])
            counts = foldCounts lonely sDnBPS0Node
                       e_sDnBPS0_involves_space e_sDnBPS0_involves_boundary
        assertEqual "the isolated space gets no S.D.nBPS.0 threat"
          [] counts
    )

  , ( "amalgamation/THE-FOLD-IS-SYMMETRIC-IN-ITS-NON-UNIQUE-ROLE"
    , do
        -- The half of the uniqueness reading that the domain states.
        --
        -- `Spyderisk.Model.Domain.RoleAnnotation` records which role is
        -- non-unique and `causalRuleDefects` refuses a rule the annotation
        -- cannot describe.  What nothing checked is the property the
        -- annotation is FOR: a fold gathers a set, so which instance is found
        -- first must not be observable in the answer.
        --
        -- The risk is real and specific.  A `MultiRule` fires once per match
        -- of its fold pattern, in whatever order the matcher enumerates them,
        -- and the matcher is now indexed.  If any of the
        -- fold, the amalgamation, or the arity derivation on top of it were
        -- order-sensitive, the answer would depend on an internal traversal
        -- order --- the same defect class as a schedule-dependent solver
        -- (`Test.Infer.ScheduleSpec`), reached from the generation side.
        --
        -- So: one model, its doorways listed in every order, and the whole
        -- causal model compared --- not just the fold counts, because an
        -- order-sensitive fold could keep the counts and move the edges.
        -- Three entrances into ONE private room, so the fold that gathers a
        -- space's boundaries has three instances to gather and their order is
        -- the thing being varied.  (S.D.nBPS.0 is a private-space rule, so the
        -- Street carries no threat of this type.)
        let doors = [ ("d1", "Street", "R1")
                    , ("d2", "Street", "R1")
                    , ("d3", "Street", "R1") ]
            models = [ causalOf (S.build [] p) | p <- permutations doors ]
        case models of
          []       -> assertBool "permutations is never empty" False
          (m0 : ms) -> do
            assertEqual "six orderings" 6 (length models)
            sequence_
              [ assertEqual ("ordering " ++ show i ++ " agrees with the first")
                            m0 m
              | (i, m) <- zip [1 :: Int ..] ms ]

        -- and the comparison is not vacuous: the fold really does gather all
        -- three boundaries onto the room's one threat
        let cm = pipelineOf (S.build [] doors)
        assertEqual "one threat, three folded causes on it"
          [("R1", 3)]
          (foldCounts cm sDnBPS0Node
                      e_sDnBPS0_involves_space e_sDnBPS0_involves_boundary)
        -- and E.D.BnS.0 folds the other way --- one threat per boundary,
        -- gathering the spaces it touches --- so both folded rules are covered
        assertEqual "and each boundary's threat folds its two spaces"
          [("d1", 2), ("d2", 2), ("d3", 2)]
          (foldCounts cm eDbnS0Node
                      e_eDbnS0_involves_boundary e_eDbnS0_involves_space)
    )
  ]

-- | A tangible model taken all the way to its causal model, as a __canonical
-- value__: every node and edge with its domain type, sorted.
--
-- Sorted rather than compared as graphs because 'S.build' names every node
-- after the asset it stands for, so two orderings produce literally the same
-- names and equality is the right relation.  Comparing the whole thing rather
-- than a summary is deliberate: a fold that respected the counts and attached
-- the edges differently would pass a weaker check.
causalOf :: TangibleModel -> ([(String, String)], [(String, String, String, String)])
causalOf tm =
  ( sort [ (name n, name (lhObj (fibMap cm) n))
         | n <- Set.toList (qObjects (tgBase cm)) ]
  , sort [ (nameE e, name s, name t, nameE (lhArr (fibMap cm) e))
         | (e, (s, t)) <- Map.toList (qArrows (tgBase cm)) ] )
  where
    cm = narrowToCausal spacesDomainFull (pipelineOf tm)
    nameE (EdgeId s) = s

-- | A tangible model through both generation stages, under the full spaces
-- domain — the same staging "Test.Spyderisk.Pipeline" applies to @test1@.
--
-- __Widened, not narrow__: unlike 'Spyderisk.Model.System.applyCausalRules',
-- this does not narrow the result to 'Spyderisk.Model.System.CausalModel' —
-- the callers that only want the causal-only comparison ('causalOf') narrow
-- it themselves, and the callers that identify a threat by the asset it
-- @involves@ need the connecting edges that type does not carry.
pipelineOf :: TangibleModel -> SystemModel
pipelineOf tm =
  case applyRules (map getCausalRule (causalRules spacesDomainFull))
                   (widenToSystem spacesDomainFull (applyStructuralRules spacesDomainFull tm)) of
    Right full -> full
    Left  e    -> error ("pipelineOf: " ++ e)
