{-# LANGUAGE DataKinds #-}

-- | __The structural step of the pipeline, and the grounding it derives__ —
-- 'Spyderisk.Model.Generate.generateStructuralModel'.
--
-- The spaces domain declares no structural rules, so this module supplies one:
-- a @with@ relation left without a target is completed, and the space it now
-- points at is created.  That is enough to exercise the one thing the
-- structural step adds over 'Spyderisk.Model.System.applyStructuralRules' —
-- a population for every asset a firing creates, which is
-- 'Spyderisk.Model.Generate.tupleCount' over the assets the firing matched.
--
-- The rule terminates under the fixpoint because it adds a @with@ target to a
-- matched relation node, and "Math.TypedGraph.Rewrite" refuses a second
-- outgoing edge of the same type; a second pass therefore finds no admissible
-- match.
module Test.Spyderisk.StructuralSpec (tests) where

import Control.Monad (foldM)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromJust)
import qualified Data.Set as Set

import Math.Preorder (trivialPreorder)
import Math.Quiver (emptyQuiver, addObject, addArrow)
import Math.TypedGraph
import Math.TypedGraph.Rewrite (Rule, mkRule, mkDistinctConstraints)
import Spyderisk.Model.Domain
  ( DomainModel, ModelRule, StructuralDomainGraph, domainGraph, mkDomainModel
  , structuralRules )
import Spyderisk.Model.Sort (Sort(..), Nid(..))
import Spyderisk.Likelihood.Input.Grounding ( Grounding, noGrounding, populationOf )
import Spyderisk.Model.Arity (noRelationArities)
import Spyderisk.Model.Generate (generateStructuralModel)
import Spyderisk.Likelihood.Input.Grounding (groundWith)
import Spyderisk.Model.System
  ( StructuralModel, TangibleModel, mkTangibleModel, applyStructuralRules )

import Test.Spyderisk.Spaces.Domain
import Test.Spyderisk.Spaces.TangibleModel (test1TangibleModel)
import Test.Spyderisk.Pipeline (spacesDomainFull)
import Test.Harness

-- ---------------------------------------------------------------------------
-- A tangible model with one relation left dangling

-- | A boundary, a space it is @with@, and a second @with@ relation whose
-- target is missing.
nB, nS, nWired, nDangling :: NodeId
nB       = NodeId "struct:Boundary"
nS       = NodeId "struct:Space"
nWired   = NodeId "struct:with-wired"
nDangling = NodeId "struct:with-dangling"

eWiredSrc, eWiredTrg, eDanglingSrc :: EdgeId
eWiredSrc    = EdgeId "struct:wired-src"
eWiredTrg    = EdgeId "struct:wired-tgt"
eDanglingSrc = EdgeId "struct:dangling-src"

-- | Three assets' worth of graph: @nB \<-src- nWired -trg-\> nS@, plus
-- @nB \<-src- nDangling@ with no target.
danglingModel :: TangibleModel
danglingModel = fromJust $ do
  q0 <- foldM (flip addObject) emptyQuiver [nB, nS, nWired, nDangling]
  q1 <- foldM (\q (e, s, t) -> addArrow e s t q) q0
          [ (eWiredSrc,    nWired,    nB)
          , (eWiredTrg,    nWired,    nS)
          , (eDanglingSrc, nDangling, nB) ]
  let h = QuiverHom
            { qhSrc    = q1
            , qhTrg    = tgBase (domainGraph spacesDomain)
            , qhObjMap = fromList
                [ (nB, boundaryNode), (nS, spaceNode)
                , (nWired, withRelTypeNode), (nDangling, withRelTypeNode) ]
                  :: PlainMap NodeId NodeId
            , qhArrMap = fromList
                [ (eWiredSrc, e_with_src), (eWiredTrg, e_with_tgt)
                , (eDanglingSrc, e_with_src) ] :: PlainMap EdgeId EdgeId
            }
  mkTangibleModel spacesDomain h

-- | Three boundaries and five spaces.
statedPopulations :: Grounding Int
statedPopulations = Map.fromList [(Nid nB, 3), (Nid nS, 5)]

-- ---------------------------------------------------------------------------
-- The rule

-- | __Complete a dangling @with@__: match a boundary, the @with@ relation
-- that dangles from it, and a second @with@ that is wired to a space; add the
-- missing target and the space it points at.
--
-- The wired relation is in the pattern only so that the rule matches two
-- assets rather than one, which is what makes the derived population a
-- product rather than a copy.
completeWith :: Rule PlainMap StructuralDomainGraph
completeWith = fromJust $ do
    lhsTG <- build lhsNodes lhsEdges
    rhsTG <- build rhsNodes rhsEdges
    plain <- mkQuiverHom (pqBase (lhSrc (fibMap lhsTG))) (pqBase (lhSrc (fibMap rhsTG)))
               (fromList [ (n, n) | n <- lhsNodes ]      :: PlainMap NodeId NodeId)
               (fromList [ (e, e) | (e, _, _) <- lhsEdges ] :: PlainMap EdgeId EdgeId)
    emb   <- mkInjQuiverHom plain
    mkRule lhsTG rhsTG emb
      (mkDistinctConstraints (Set.singleton (pDangling, pWired)))
  where
    pB, pS, pWired, pDangling, pNew :: NodeId
    pB        = NodeId "p:boundary"
    pS        = NodeId "p:space"
    pWired    = NodeId "p:wired"
    pDangling = NodeId "p:dangling"
    pNew      = NodeId "p:new-space"

    pWiredSrc, pWiredTrg, pDanglingSrc, pDanglingTrg :: EdgeId
    pWiredSrc    = EdgeId "p:wired-src"
    pWiredTrg    = EdgeId "p:wired-tgt"
    pDanglingSrc = EdgeId "p:dangling-src"
    pDanglingTrg = EdgeId "p:dangling-tgt"

    lhsNodes = [pB, pS, pWired, pDangling]
    lhsEdges = [ (pWiredSrc,    pWired,    pB)
               , (pWiredTrg,    pWired,    pS)
               , (pDanglingSrc, pDangling, pB) ]
    rhsNodes = lhsNodes ++ [pNew]
    rhsEdges = lhsEdges ++ [ (pDanglingTrg, pDangling, pNew) ]

    nodeTypes ns = fromList
      ([ (n, boundaryNode)    | n <- ns, n == pB ] ++
       [ (n, spaceNode)       | n <- ns, n `elem` [pS, pNew] ] ++
       [ (n, withRelTypeNode) | n <- ns, n `elem` [pWired, pDangling] ])
    edgeTypes es = fromList
      [ (e, ty) | (e, _, _) <- es
      , let ty | e `elem` [pWiredSrc, pDanglingSrc] = e_with_src
               | otherwise                          = e_with_tgt ]

    build ns es = do
      base <- foldM (flip addObject) emptyQuiver ns
                >>= \q -> foldM (\acc (e, s, t) -> addArrow e s t acc) q es
      mkTypedGraph
        LaxQuiverHom { lhSrc    = PQuiver base trivialPreorder trivialPreorder
                     , lhTrg    = PQuiver (tgBase spacesStructuralDomainGraph)
                                          trivialPreorder trivialPreorder
                     , lhObjMap = nodeTypes ns
                     , lhArrMap = edgeTypes es }
        spacesStructuralDomainGraph

-- | The spaces domain with 'completeWith' as its one structural rule.
completingDomain :: DomainModel
completingDomain = fromJust $
  mkDomainModel spacesStructuralDomainGraph spacesCausalDomainGraph spacesDomainConnectors
                spacesArityAnnotation spacesRoleAnnotation [completeWith] []

-- ---------------------------------------------------------------------------

-- | The structural model, and the grounding its recipes give the stated
-- populations.  Generation records the recipes and reads no population;
-- 'groundWith' is what evaluates them.
generated :: (StructuralModel, Grounding Int)
generated = grounded completingDomain statedPopulations

grounded :: DomainModel -> Grounding Int -> (StructuralModel, Grounding Int)
grounded dm g0 =
  case generateStructuralModel dm noRelationArities danglingModel of
    Right (m, rs) -> case groundWith rs g0 of
      Right g  -> (m, g)
      Left  es -> error ("structural grounding refused: " ++ show es)
    Left es -> error ("structural generation refused: " ++ show es)

-- | The assets the run created: everything with a population that was not
-- stated.
createdAssets :: [(Nid 'System, Int)]
createdAssets =
  [ (n, p) | (n, p) <- Map.toList (snd generated)
           , n `notElem` [Nid nB, Nid nS] ]

-- ---------------------------------------------------------------------------

-- | __The structural step and the grounding it derives__
-- ("Spyderisk.Model.Generate").
--
-- Checks: that the model it produces is the one
-- 'Spyderisk.Model.System.applyStructuralRules' produces, so the grounding is
-- all that is added; that a created asset's population is the number of tuples
-- of the assets the rule matched, which along an @AnyAny@ relation is their
-- product; that the modeller's own populations survive the step untouched; and
-- that with no rules at all the step is the identity on both halves.
tests :: [Test]
tests =
  [ ( "structural/THE-MODEL-IS-THE-ONE-THE-PLAIN-STEP-BUILDS"
    , assertEqual "same graph"
        (Map.keys (qArrows (tgBase (applyStructuralRules completingDomain danglingModel))))
        (Map.keys (qArrows (tgBase (fst generated))))
    )

  , ( "structural/A-CREATED-ASSET-IS-A-TUPLE-OF-THE-MATCHED-ONES"
    , do
        -- One firing: the dangling relation is completed once, and the space
        -- it now points at is the one new asset.
        assertEqual "one asset created" 1 (length createdAssets)
        -- The rule matched the boundary (3) and the space (5), joined by an
        -- AnyAny relation, so every boundary instance sees every space
        -- instance: 15 tuples, and one created space per tuple.
        assertEqual "three boundaries times five spaces"
          [15] (map snd createdAssets)
    )

  , ( "structural/THE-STATED-POPULATIONS-SURVIVE"
    , do
        assertEqual "the boundary is still three" 3
          (populationOf (snd generated) (Nid nB))
        assertEqual "the space is still five" 5
          (populationOf (snd generated) (Nid nS))
    )

  , ( "structural/NO-RULES-IS-THE-IDENTITY"
    , do
        let (m, g) = grounded spacesDomain statedPopulations
        assertEqual "the graph is untouched"
          (Map.keys (qArrows (tgBase danglingModel)))
          (Map.keys (qArrows (tgBase m)))
        assertEqual "and so is the grounding"
          statedPopulations g
    )

  , ( "structural/AN-EMPTY-GROUNDING-IS-ALL-UNITS"
    , do
        -- Every matched asset is a unit, so the tuple count is one and the
        -- created space is a unit too.
        let (_, g) = grounded completingDomain (noGrounding :: Grounding Int)
        assertEqual "one times one"
          [1] [ p | (n, p) <- Map.toList g
                  , n `notElem` [Nid nB, Nid nS] ]
    )

  , ( "structural/THE-SPACES-DOMAIN-HAS-NO-STRUCTURAL-RULE-AND-SHOULD-NOT"
    , do
        -- Answered from the domain, not filled in.
        --
        -- The item read as a gap: the spaces domain is built with
        -- @mkDomainModel ... [] []@, so in the reference pipeline the
        -- structural stage is the identity.  __Both ground truths say that is
        -- correct.__
        --
        --   * The source asserts the whole structural model.  Slide 5 lists
        --     every asset and every relationship is given; none is derived from an
        --     asset or a relationship from others.  Structural inference is
        --     simply not part of this domain.
        --   * @Spyderisk_pipeline@ agrees, and more sharply: every generation
        --     rule INSERTs into @urn:spyderisk:causal_model@ and only ever
        --     READS @urn:spyderisk:structural@.  There is no stage that could
        --     add a structural element.
        --
        -- So a structural rule here would be invented modelling, and the thing
        -- worth pinning is the absence — otherwise the next reader files the
        -- same item again.  What must stay true is that the /operation/ is
        -- exercised, and it is: @completingDomain@ above declares one and the
        -- five tests before this run it.
        assertEqual "the spaces domain declares no structural rule"
          0 (length (structuralRules spacesDomain))
        assertBool "while the domain built here declares one"
          (not (null (structuralRules completingDomain)))
        -- and the consequence, stated directly: the stage is the identity on
        -- the reference model, so nothing downstream is being skipped
        assertEqual "so the structural model IS the tangible model, node for node"
          (Set.toList (qObjects (tgBase test1TangibleModel)))
          (Set.toList (qObjects (tgBase
             (applyStructuralRules spacesDomainFull test1TangibleModel))))
        assertEqual "and edge for edge"
          (Map.keys (qArrows (tgBase test1TangibleModel)))
          (Map.keys (qArrows (tgBase
             (applyStructuralRules spacesDomainFull test1TangibleModel))))
    )
  ]
