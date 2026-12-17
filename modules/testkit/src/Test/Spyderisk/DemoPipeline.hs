{-# LANGUAGE DataKinds #-}

-- | __The end-to-end demo__: a case study in, a value for every class of the
-- derived causal model out.
--
-- 'runDemoPipeline' runs the whole chain — structural rules, causal rules,
-- 'Spyderisk.Model.Generate.generateCausalModel', 'Spyderisk.Infer.Solver.Translate.toNetwork',
-- 'Spyderisk.Infer.junctionTree' — and prints the result.  It is what
-- the @spyderisk-demo@ executable calls.
--
-- The same model runs through every 'Impl' without change: the choice of
-- carrier and value algebra is a parameter, not a rebuild.
module Test.Spyderisk.DemoPipeline
  ( Impl
  , allImpls
  , runDemoPipeline
  , deriveCausalModel
  , groundedOf
  , toOlik
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.IntMap.Strict as IntMap
import Data.Maybe (fromMaybe)
import Text.Printf (printf)
import qualified Math.Graph as BT
import Data.Map.Strict (Map)

import Prettyprinter

import Math.TypedGraph (NodeId(..))
import Spyderisk.Model.Sort (Sort(..), Nid(..))
import Spyderisk.Model.Domain (getCausalRule)
import Spyderisk.Model.Generate (widenToSystem, narrowToCausal)
import Spyderisk.Model.System (applyStructuralRules, SystemModel, CausalModel, systemNodeType)
import Spyderisk.Model.Pretty
import qualified Spyderisk.Infer.Solver.Network  as K
import Spyderisk.Infer
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Model.Generate (generateCausalClosure, generateCausalPass)
import Spyderisk.Likelihood.Input.Grounding (groundingByType, groundWith)
import Spyderisk.Likelihood.Input.Grounding
  (Grounding, noGrounding, withPopulations)
import Spyderisk.Model.Arity (CausalArities, noCausalArities)
import Spyderisk.Infer.Solver.Translate (toNetworkIndependent)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), opopOf)
import Spyderisk.Catalogue (facSolver)
import Math.TypedGraph.Rewrite (closure, applyRules)

import Test.Spyderisk.Spaces.Rules.AssetProperty (assetPropertyRules)
import Test.Spyderisk.Spaces.Rules.ThreatRules (threatCausalRules)
import Test.Spyderisk.Pipeline (spacesDomainFull)
import Test.Spyderisk.CaseStudy (CaseStudy(..), Probability(..))

-- ---------------------------------------------------------------------------
-- Causal model derivation (two-phase, shared by all case studies)

deriveCausalModel :: SystemModel -> CausalModel
deriveCausalModel sm =
  let propRules = map getCausalRule assetPropertyRules
      thrRules  = map getCausalRule threatCausalRules
      cm1 = case closure   propRules sm of
              Right x -> x
              Left  e -> error ("asset-property closure: " ++ e)
      cm2 = case applyRules thrRules cm1 of
              Right x -> x
              Left  e -> error ("threat applyRules: " ++ e)
  in narrowToCausal spacesDomainFull cm2

-- | __The two-phase derivation, grounded__: the causal model together with the
-- populations and arities derived as the rules fired.
--
-- __Why grounded rather than reconstructed.__  The populations a user states
-- are per __asset__ — this Office, that Barn — and generation carries them
-- down to everything the rules create, deriving each causal edge's
-- 'Spyderisk.Vocab.Cardinality.Arity' along the way.
-- 'Spyderisk.Likelihood.Input.Grounding.groundingByType' cannot: it has no firings to
-- read, so it gives every class of a type the same population, and it derives
-- no arities at all — every edge then falls back to its @OneToOne@ default,
-- and no @ManyToOne@ or @AnyAny@ can appear whatever the model says.
--
-- 'deriveCausalModel' is this without the grounding, kept for the callers that
-- want the graph alone.
groundedOf :: CaseStudy -> (CausalModel, CausalArities, Grounding Int)
groundedOf cs = (cm2, cas, g2)
  where
    -- The user's input: a population per tangible asset.
    g0 = withPopulations (Map.toList (csPopulations cs)) noGrounding

    -- The spaces domain declares no structural rules, so the structural model
    -- is the tangible one and its grounding is g0 unchanged.
    sm = widenToSystem spacesDomainFull (applyStructuralRules spacesDomainFull (csTangible cs))

    -- Neither stage reads a population: each records how to count the classes
    -- it created, and the recipes of the two stages concatenate in firing
    -- order.
    (cm1, rs1, _) = either (error . ("asset-property closure: " ++) . show) id
                      (generateCausalClosure spacesDomainFull
                         (map getCausalRule assetPropertyRules)
                         (csRelationArities cs) sm)
    (cmWide, rs2, cas) = either (error . ("threat pass: " ++) . show) id
                        (generateCausalPass spacesDomainFull
                           (map getCausalRule threatCausalRules)
                           (csRelationArities cs) cm1)
    cm2 = narrowToCausal spacesDomainFull cmWide

    -- The grounding, evaluated against the user's tangible populations.
    gDerived = either (error . ("grounding: " ++) . show) id
                 (groundWith (rs1 ++ rs2) g0)

    -- A case study may also PIN a class's population by domain type, and a
    -- pin wins over the derivation: a user saying "there are five sprinkler
    -- heads here" directly rather than letting the cardinality decide.
    -- Absent types are left alone, so a case study that pins nothing is purely
    -- derived.
    g2 = withPopulations
           (Map.toList (groundingByType spacesDomainFull cm2 (csNodePopulations cs)))
           gDerived

-- ---------------------------------------------------------------------------
-- Pretty-printing helpers for user inputs

-- | The two maps have different key sorts: the priors are keyed by domain
-- type, the populations by tangible-model node.  'Test.Spyderisk.CaseStudy'
-- says so of its fields, and this is where the difference shows.
ppInputs :: Map (Nid 'Domain) Probability -> Map (Nid 'System) Int -> Doc ann
ppInputs exogProbs popSizes = vsep
  [ pretty ("Exogenous priors (keyed by domain type):" :: String)
  , indent 2 $ vsep
      [ pretty nid <> pretty (" => " :: String) <> ppProb (getProbability p)
      | (Nid (NodeId nid), p) <- Map.toAscList exogProbs
      ]
  , pretty ("Population sizes:" :: String)
  , indent 2 $ vsep
      [ pretty nid <> pretty (" => " :: String) <> pretty n
      | (Nid (NodeId nid), n) <- Map.toAscList popSizes
      ]
  ]

-- ---------------------------------------------------------------------------
-- Runner

-- | Run one case study through one implementation, printing the causal model
-- and the value it gives each class.
runDemoPipeline :: Impl -> CaseStudy -> IO ()
runDemoPipeline impl cs = do
  let tm = csTangible cs
      sm = applyStructuralRules spacesDomainFull tm
      cm = deriveCausalModel (widenToSystem spacesDomainFull sm)

  section "Domain model (spacesDomainFull)"
  putStrLn (renderPretty (ppDomainModel spacesDomainFull))

  section ("Tangible model (" ++ csName cs ++ ")")
  putStrLn (renderPretty (ppModelGraph spacesDomainFull tm))

  section "System model"
  putStrLn (renderPretty (ppModelGraph spacesDomainFull sm))

  section "Causal model"
  putStrLn (renderPretty (ppCausalModel spacesDomainFull cm))

  section "User inputs"
  putStrLn (renderPretty (ppInputs (csExogenous cs) (csPopulations cs)))

  -- The graph walk is shared; only the values differ per implementation.
  let priorProb dt = fromMaybe (Probability 0.5) (Map.lookup dt (csExogenous cs))

  section ("Likelihoods -- " ++ implName impl)
  mapM_ putStrLn (runImpl impl cm priorProb (csNodePopulations cs))


section :: String -> IO ()
section title = do
  putStrLn ""
  putStrLn (replicate 70 '=')
  putStrLn ("=== " ++ title)
  putStrLn (replicate 70 '=')

-- ---------------------------------------------------------------------------
-- Which implementation computes the likelihoods
--
-- The causal model, the gates and the wiring are the same whichever is chosen:
-- only the values differ.  'toNetwork' does the graph walk once and is handed
-- the two implementation-specific pieces — how to build a prior, and how to
-- encode a population.

-- | Which carrier and value algebra to solve with.
data Impl
  = ImplExact     -- ^ 'Spyderisk.Likelihood.Impl.Carrier.Table.Tab' over probabilities: exact, exponential in treewidth.
  | ImplFactored  -- ^ 'Spyderisk.Likelihood.Impl.Carrier.Factored.Fac' over probabilities: linear, independent.
  | ImplOrdinal    -- ^ The ordinal scale of "Spyderisk.Likelihood.Impl.Value.LevelFrame".

-- | Every implementation, by the name the @--impl@ flag accepts.
allImpls :: [(String, Impl)]
allImpls =
  [("exact", ImplExact), ("factored", ImplFactored), ("ordinal", ImplOrdinal)]

implName :: Impl -> String
implName ImplExact    = "Tab P:   the exact table, (+, x).  2^|domain| per factor"
implName ImplFactored = "Fac over P at width 4: mini-buckets.  Linear, approximate"
implName ImplOrdinal   = "Tab Poss: the ordinal scale, (max, min).  Exact, idempotent"

-- | Every class of the causal model, with the value the chosen implementation
-- gives it.
-- The model here was rebuilt by 'deriveCausalModel' rather than generated, so
-- there are no derived arities to go with it and every edge takes the
-- 'Spyderisk.Vocab.Cardinality.OneToOne' default --- the same limitation
-- 'groundingByType' carries on the population side.
runImpl
  :: Impl -> CausalModel -> (Nid 'Domain -> Probability) -> Map (Nid 'Domain) Int
  -> [String]
runImpl impl cm priorProb pops = case impl of
  ImplExact ->
    let prior n = getProbability (priorOfNode n)
        (net, back) = toNetworkIndependent cm noCausalArities prior (facts pops)
        ans = (resValues . runSolverOn (junctionTree @(Tab P))) net
    in  table back net (\n -> showD (Map.findWithDefault 0 n ans))

  ImplFactored ->
    let prior n = getProbability (priorOfNode n)
        (net, back) = toNetworkIndependent cm noCausalArities prior (facts pops)
        ans = (resValues . runSolverOn (facSolver @P (Width 4))) net
    in  table back net (\n -> showD (Map.findWithDefault 0 n ans))

  ImplOrdinal ->
    let prior n = toOlik (getProbability (priorOfNode n))
        (net, back) = toNetworkIndependent cm noCausalArities prior
                        (facts (Map.map opopOf pops))
        ans = (resValues . runSolverOn (junctionTree @(Tab Poss))) net
    in  table back net (\n ->
          show (Map.findWithDefault LNegligible n ans))
  where
    -- The demo states one probability per domain type; every instance of a
    -- type starts from it.
    priorOfNode = priorProb . systemNodeType cm

    facts m = groundingByType spacesDomainFull cm m

    table back net render =
      let header = fill' 34 "Node" ++ "Likelihood"
      in  header : replicate 60 '-' :
          [ fill' 34 (nameOf back n) ++ render n | n <- K.allClasses net ]

    nameOf back n = case IntMap.lookup (BT.unNodeId n) back of
      Just (Nid (NodeId s)) -> s
      Nothing         -> "<synthetic:" ++ show (BT.unNodeId n) ++ ">"

fill' :: Int -> String -> String
fill' k s = s ++ replicate (max 1 (k - length s)) ' '

showD :: Double -> String
showD = printf "%.4f"

-- | Crude bucketing of a probability onto the ordinal scale, for the demo only.
toOlik :: Double -> Olik
toOlik p | p < 0.1   = LNegligible
         | p < 0.35  = LLow
         | p < 0.65  = LMedium
         | p < 0.9   = LHigh
         | otherwise = LVeryHigh

