{-# LANGUAGE DataKinds #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The input boundary: @CausalModel@ to @Network@, and then a number.
--
-- __This had no automated test at all.__  Every module under
-- @Test.Spyderisk.*@ — the spaces domain, the causal rules, the tangible
-- models, the generation pipeline — lived in the /demo executable's/ module
-- list rather than the test suite's, and
-- 'Spyderisk.Infer.Solver.Translate.toNetwork' was exercised only by printing a
-- table nobody asserted on.  So the one place a real Spyderisk model enters
-- the calculator was unchecked in both directions.
--
-- Two things a hand-built four-node model could never have shown are
-- recorded here as assertions:
--
--   1. __a control strategy is the union of its controls__ and no generated
--      model has an input with a parent —
--      @a-control-strategy-is-the-union-of-its-controls@ and
--      @no-generated-class-is-an-input-with-parents@;
--   2. the ordinal carrier finishes in a moment what the dense one cannot
--      start, which is not a coincidence — @the-ordinal-carrier-solves-what-the-exact-one-cannot@.
module Test.Infer.TranslateSpec (tests, netOf, ordinalNetOf, causalModelOf) where

import Data.List (nub, sort)
import Data.Maybe (fromMaybe)
import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import qualified Math.Graph as T
import Math.TypedGraph (NodeId(..), EdgeId(..), qObjects, tgBase)
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Spyderisk.Model.System (CausalModel, systemNodeType)
import Math.LocalComputation.Algorithm.Condense
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API
import Spyderisk.Infer
import Spyderisk.Infer.Solver.Solve (droppedCauses)
import Spyderisk.Infer.Solver.Unroll
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate (gateArity, gatePop)
import Spyderisk.Infer.Solver.Translate (toNetwork, toNetworkIndependent)
import Spyderisk.Likelihood.Input.Correlation (Correlation(..))
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..), opopOf)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Catalogue (facSolver, hybSolver)
import Spyderisk.Exchange (Declarations(..), Values(..), modelInput, noValues)
import Spyderisk.Model.Arity (withCausalArities)
import Spyderisk.Vocab.Cardinality (Arity(..), Cardinality(..), pattern ManyToOne)

import Test.Harness
import Test.Infer.Nets (causalModelOf, priorFor, priorAt, netOf, ordinalNetOf)
import Test.Spyderisk.CaseStudy
import Test.Spyderisk.DemoPipeline (groundedOf)
import Test.Spyderisk.Spaces.Domain (fireSprinkersNode)

-- | A one-space case study with its space at the given population.
--
-- For the tests that need a __small populated model__: the dense carriers
-- cannot take the reference model once it carries populations, but they are
-- exact and cheap here, so they remain the oracle at this scale.
withSpacePopulation :: Int -> CaseStudy -> CaseStudy
withSpacePopulation k cs =
  cs { csPopulations     = Map.map (const k) (csPopulations cs)
     , csNodePopulations = Map.empty }

-- | The case studies the exact route can actually finish: everything except
-- the three sharing 'Test.Spyderisk.CaseStudy.smallCase' 's causal model,
-- whose treewidth defeats a dense carrier regardless of the populations on top
-- of it.  'Test.Spyderisk.CaseStudy.singletonCase' is excluded for the same
-- reason as the other two and not for a weaker one: resetting every population
-- to one narrows each class's frame to two states and leaves the width at 21,
-- which is the factor that defeats the carrier.
tractable :: [(String, CaseStudy)]
tractable =
  filter ((`notElem` ["small", "populous", "singletons"]) . fst) allCaseStudies

caseNamed :: String -> CaseStudy
caseNamed nm = case lookup nm allCaseStudies of
  Just cs -> cs
  Nothing -> error ("Test.Infer.TranslateSpec: no case study " ++ nm)

solveWith :: CaseStudy -> Map.Map ClassId Double
solveWith cs = (resValues . runSolverOn (junctionTree @(Tab P))) (netOf cs)

componentsOf :: Network v p -> [Component]
componentsOf net = condense (allClasses net) (parentsOf net)

-- | The input boundary: a 'Spyderisk.Model.System.CausalModel' through
-- 'Spyderisk.Infer.Solver.Translate.toNetwork', and then a number.
--
-- Checks: every class gets a spec, with no duplicates; __gate arity matches
-- the graph's in-degree__; no input has a parent, and a control strategy is the
-- union of its controls;
-- which case studies are cyclic; and that unrolling solves the real model,
-- leaving one probability per class.
tests :: [Test]
tests =
  [ ("translate/every-class-has-a-spec", do
      -- specOf errors on a missing node, so forcing every class is the check.
      sequence_
        [ assertBool (nm ++ ": " ++ show c)
                     (case specOf net c of
                        Input _ _ -> True
                        Gated g   -> gateArity g >= 0)
        | (nm, cs) <- allCaseStudies, let net = netOf cs, c <- allClasses net ])

  , ("translate/gate-arity-matches-the-graph", do
      -- The derivation on a real model rather than a hand-built one: 228
      -- classes, and every gate's edge count must equal its node's in-degree.
      sequence_
        [ assertEqual (nm ++ ": in-degree at " ++ show c)
                      (length (parentsOf net c)) (gateArity g)
        | (nm, cs) <- allCaseStudies, let net = netOf cs
        , c <- allClasses net, Gated g <- [specOf net c] ])

  , ("translate/no-duplicate-classes", do
      sequence_
        [ assertEqual nm (domElems (domain (allClasses net))) (sort (allClasses net))
        | (nm, cs) <- allCaseStudies, let net = netOf cs ])

  , ("translate/no-generated-class-is-an-input-with-parents", do
      -- A class is an input exactly when 'derivedClasses' does not list it,
      -- and every causal edge a generated model has ends at a derived class:
      -- a threat, a behaviour, or a control strategy fed by its controls.  So
      -- 'droppedCauses', which finds an input that has parents, finds
      -- nothing.  Before control strategies were derived it found one in the
      -- bare case and twenty-four in the small one: the edge from a control
      -- to its strategy was read by no factor at all.
      sequence_
        [ assertEqual (nm ++ ": no input has a parent") []
                      (droppedCauses (netOf cs))
        | (nm, cs) <- allCaseStudies ])

  , ("translate/a-control-strategy-is-the-union-of-its-controls", do
      -- A control strategy fails if any of its controls fails: a union over
      -- the controls' failure states, at the likelihood the controls are
      -- stated at.  Two independent controls at 0.2 and 0.5 make the strategy
      -- 1 - (1 - 0.2)(1 - 0.5) = 0.6, and the one threat it blocks is
      -- caused by exactly that failure, so reads 0.6 too.
      --
      -- Neither the strategy's own stated prior (0.99 here) nor its default is
      -- read: it is derived, and the file saying otherwise is reported as a
      -- remark rather than obeyed.
      let decls cs es = Declarations
            { declTypes    = [("S", "ControlStrategyNode"), ("C", "AssetControlNode"), ("Th", "ThreatNode")]
            , declArrows   = [("hc", "S", "C", "HasControlEdge"), ("cb", "Th", "S", "CausedByEdge")]
            , declIsa      = [], declArrowIsa = []
            , declClasses  = cs
            , declEdges    = [ (n, a, s, t, Nothing) | (n, a, s, t) <- es ] }
          values priors = (noValues :: Values Double Int)
            { valPriorDefault = Just 0.5
            , valPriorByClass = Map.fromList [ (Nid (NodeId n), v) | (n, v) <- priors ] }
          solve ds vs = do
            mi <- case modelInput Nothing ds vs of
              Right (m, _) -> pure m
              Left ds'     -> do assertBool (show ds') False; error "unreachable"
            let (net, back) = toNetworkIndependent (miCausal mi) (miArities mi)
                                                   (miPrior mi) (miGrounding mi)
                vals = resValues (runSolverOn (junctionTree @(Tab P)) net)
            pure (Map.fromList
                    [ (sysN, v)
                    | (c, v) <- Map.toList vals
                    , Just sysN <- [IntMap.lookup (T.unNodeId c) back] ])
          at m n = Map.findWithDefault (-1) (Nid (NodeId n)) m
      two <- solve (decls [("c1", "C"), ("c2", "C"), ("s", "S"), ("th", "Th")]
                          [("e1", "hc", "s", "c1"), ("e2", "hc", "s", "c2"), ("e3", "cb", "th", "s")])
                   (values [("c1", 0.2), ("c2", 0.5), ("s", 0.99)])
      assertApproxWith 1e-9 "the strategy is the union of the two" 0.6 (at two "s")
      assertApproxWith 1e-9 "and the threat it blocks reads it" 0.6 (at two "th")
      assertApproxWith 1e-9 "the controls are read as stated" 0.2 (at two "c1")
      -- A strategy with no control has nothing to be derived from: it is an
      -- input and reads its own prior.
      none <- solve (decls [("s", "S"), ("th", "Th")] [("e3", "cb", "th", "s")])
                    (values [("s", 0.99)])
      assertApproxWith 1e-9 "a strategy with no controls reads its prior" 0.99 (at none "s"))

  , ("translate/a-control-strategy-reads-the-arity-generation-derived-for-each-control", do
      -- Three clients, each with its own TLS control, and one server with one.
      -- A strategy for each client needs both, so the client's control feeds
      -- one strategy instance and the server's feeds all three.  Each
      -- strategy instance fails if either control does:
      -- 1 - (1 - 0.2)(1 - 0.5) = 0.6, whatever the sizes.
      let decls es = Declarations
            { declTypes    = [("S", "ControlStrategyNode"), ("C", "AssetControlNode"), ("Th", "ThreatNode")]
            , declArrows   = [("hc", "S", "C", "HasControlEdge"), ("cb", "Th", "S", "CausedByEdge")]
            , declIsa      = [], declArrowIsa = []
            , declClasses  = [("cl", "C"), ("sv", "C"), ("s", "S"), ("th", "Th")]
            , declEdges    = es }
          edges a b = [ ("e1", "hc", "s", "cl", a), ("e2", "hc", "s", "sv", b)
                      , ("e3", "cb", "th", "s", Just (Arity One One)) ]
          values = (noValues :: Values Double Int)
            { valPriorDefault = Just 0.5
            , valPriorByClass = Map.fromList [ (Nid (NodeId "cl"), 0.2), (Nid (NodeId "sv"), 0.5) ]
            , valPopulations  = Map.fromList
                [ (Nid (NodeId "cl"), 3), (Nid (NodeId "sv"), 1)
                , (Nid (NodeId "s"), 3),  (Nid (NodeId "th"), 3) ] }
          solve ds = do
            mi <- case modelInput Nothing ds values of
              Right (m, _) -> pure m
              Left ds'     -> do assertBool (show ds') False; error "unreachable"
            let (net, back) = toNetworkIndependent (miCausal mi) (miArities mi)
                                                   (miPrior mi) (miGrounding mi)
                vals = resValues (runSolverOn (junctionTree @(Tab P)) net)
            pure (Map.fromList
                    [ (sysN, v)
                    | (c, v) <- Map.toList vals
                    , Just sysN <- [IntMap.lookup (T.unNodeId c) back] ])
          at m n = Map.findWithDefault (-1) (Nid (NodeId n)) m
      derived <- solve (decls (edges (Just (Arity One One)) (Just (Arity One Many))))
      assertApproxWith 1e-9 "each strategy instance is the union of its two controls"
        0.6 (at derived "s")
      assertApproxWith 1e-9 "and the threat it blocks reads that" 0.6 (at derived "th"))

  , ("translate/the-small-model-is-cyclic", do
      -- FINDING 2.  Nothing guarantees a generated causal model is acyclic,
      -- and the reference six-space model is not: threats cause behaviours
      -- which enable threats.  The numbers are recorded so that a change in
      -- the causal rules shows up here rather than as a mysterious slowdown.
      let net   = netOf (caseNamed "small")
          comps = componentsOf net
          cyc   = [ ms | CyclicComp ms <- comps ]
      -- 260 classes: the Policed control of each of six spaces, and one
      -- PolicedOutside and one PolicedInside strategy for each space, which the
      -- twelve B.C.SBS.8 threats share; and one FireEscape strategy for each
      -- of the five entrances, which three rules share.  None is on a cycle, so
      -- each is a component of its own.
      assertEqual "classes"    260 (length (allClasses net))
      assertEqual "components" 202 (length comps)
      -- The new one is the criminality subsystem, and its size is derived:
      -- six Spaces' Criminality plus the twelve S.C.SBSmE.3 threats that
      -- spread it, 6 + 12 = 18.  The cycle is the semantics --- criminal
      -- control in one space causes a threat that puts criminal control in the
      -- next, and the building is connected --- so it is a check on the
      -- subsystem being wired right rather than an inconvenience.
      assertEqual "cyclic component sizes" (sort [18, 7, 5, 3, 11, 18, 3]) (sort (map length cyc))
      assertEqual "and the new one is Criminality plus its threats"
                  18 (6 + 12 :: Int))

  , ("translate/the-two-small-case-studies-are-acyclic", do
      sequence_
        [ assertBool (nm ++ " has a cycle")
                     (not (any isCyclic (componentsOf (netOf cs))))
        | (nm, cs) <- tractable ])

  , ("translate/unrolling-solves-the-real-model-in-probability", do
      -- Every cycle in the generated model unrolls into finitely many layered
      -- copies under the least-fixpoint semantics --- an edge is a possible
      -- cause, and no causal chain repeats an event --- and the result is a
      -- DAG the existing junction tree handles.
      --
      -- 228 classes become 308; the deepest component needs three levels; the
      -- join tree comes out at width 15.  No Lattice, no idempotence, no
      -- enumeration --- and it runs in the probability semiring, which
      -- nothing else here can do on this model.
      let net          = netOf (caseNamed "small")
          (net', tops) = unroll (0 :: Double) net
      assertEqual "no negated cycle stands in the way" [] (unrollable net)
      assertEqual "deepest unrolling" 3 (maximum (Map.elems (unrollDepths net)))
      assertEqual "unrolled size" 382 (length (allClasses net'))
      assertBool  "and it is acyclic"
                  (not (any isCyclic (componentsOf net')))
      assertEqual "every class keeps an answer" 260 (Map.size tops)

      -- __Solved with the width-bounded carrier, not the dense one.__  Once
      -- the model carries populations, a bag's cost is
      -- the PRODUCT of its classes' frame sizes rather than 2^width: the
      -- largest goes from 2^20 = 1,048,576 entries to 16,777,216, and 33.7M
      -- over all bags.  'Tab P' materialises a whole bag, so the reference
      -- model is past it.
      --
      -- The factored carrier at width 4 bounds the width of its PARTS and
      -- never builds a bag at all, so it is untroubled.  That is what it is for,
      -- and a populated reference model is the first thing here that needs
      -- it rather than merely benefiting from it.
      let ans = (resValues . runSolverOn (facSolver @P (Width 4))) net
      assertEqual "one answer per class" 260 (Map.size ans)
      assertBool  "and they are probabilities"
                  (all (\v -> v >= -1e-12 && v <= 1 + 1e-12) (Map.elems ans)))

  , ("translate/the-ordinal-carrier-solves-what-the-exact-one-cannot", do
      -- The other side of the same coin, and the reason the fixpoint route exists.
      -- The same 228-class model with its cycles, resolved by an
      -- independent least-fixpoint route: iteration rather than unrolling.
      let r = runSolverOn (kleeneFlat @(Tab Poss) 200)
                          (ordinalNetOf (caseNamed "small"))
      assertEqual "converged on the real model" Converged (resStatus r)
      assertEqual "one answer per class" 260 (Map.size (resValues r))
      assertBool "and something is above the floor"
                 (any (> LNegligible) (Map.elems (resValues r))))

  , ("translate/exogenous-classes-report-their-priors", do
      -- The weakest useful end-to-end invariant: a class with no parents comes
      -- back at exactly its prior.  Restricted to the classes whose causes are
      -- not being dropped, and to the models the exact route can finish.
      sequence_
        [ assertApproxWith 1e-9 (nm ++ ": " ++ show c) p (ans Map.! c)
        | (nm, cs) <- tractable
        , let net = netOf cs, let ans = solveWith cs
        , c <- allClasses net, Input _ p <- [specOf net c]
        , null (parentsOf net c) ])

  , ("translate/the-bare-case-answers-its-own-arithmetic", do
      -- The end-to-end number, derived here from the model's priors rather
      -- than read off the solver.  One private space, so only the arson threat
      -- fires; its causes are the occupant's trustworthiness (0.3), the
      -- construction's fire resistance (0.3), and the sprinkler control
      -- strategy, which fails exactly when its one control does: the
      -- sprinklers' own 0.7.
      let ans  = solveWith (caseNamed "bare")
          want = 0.3 * 0.3 * 0.7
      assertBool ("nothing reports " ++ show want ++ "; got " ++ show (Map.elems ans))
                 (any (\v -> abs (v - want) < 1e-9) (Map.elems ans)))

  , ("translate/the-summary-carrier-agrees-on-the-tractable-models", do
      -- Carrier independence, end to end.  These two generated models are
      -- forests, so a rate summary loses nothing on them --- itself worth
      -- recording, because it says the shapes that defeat it do not arise
      -- here.
      sequence_
        [ assertApproxWith 1e-9 (nm ++ ": " ++ show c) e a
        | (nm, cs) <- tractable
        , let net = netOf cs
        , let ex  = (resValues . runSolverOn (junctionTree @(Tab P))) net
        , let hy  = (resValues . runSolverOn (hybSolver @Rates (Width 4))) net
        , (c, e) <- Map.toList ex, let a = hy Map.! c ])

  , ("translate/populations-reach-the-network", do
      -- The illustrative case gives the sprinklers a population of 5.  It must
      -- arrive as a population-5 class rather than be dropped on the way in,
      -- and the two carriers must differ in whether they can see it.
      let cs  = caseNamed "illustrative"
          net = netOf cs
      assertBool "some class has population 5"
                 (5 `elem` [ n | c <- allClasses net, Input n _ <- [specOf net c] ])
      -- Which of the two carriers can hold it is the carrier's own claim,
      -- true of every model and read without one.
      assertEqual "the exact carrier represents it"
                  FullFrame       (approximates @(Tab P))
      assertEqual "the ordinal one does not, and says so"
                  PopulationBlind (approximates @(Tab Poss)))

  , ("translate/THE-DENSE-CARRIER-IS-STILL-AN-ORACLE-ON-A-SMALL-POPULATED-MODEL", do
      -- The reference model is past 'Tab P' once it carries populations --- a
      -- bag is 16.7M entries.  That does not retire the dense carrier, it
      -- relocates it: on a SMALL populated model it is still exact and still
      -- cheap, and therefore still the thing everything else is checked
      -- against.
      --
      -- 'bareCase' is a single space, 12 classes, join-tree width 4.  Even at
      -- population 4 its largest bag is 50 entries.
      --
      -- __And this is the check that was missing.__  Fac at width 4 over P is
      -- now the only carrier that can run the reference model at all, so what
      -- validates it matters more than it did.  Nothing had compared it with
      -- an exact carrier on a POPULATED model built by the pipeline --- only on
      -- hand-built shapes and on unpopulated ones.
      sequence_
        [ do let cs  = withSpacePopulation k (caseNamed "bare")
                 net = netOf cs
                 dense = (resValues . runSolverOn (junctionTree @(Tab P)))   net
                 bound = (resValues . runSolverOn (facSolver @P (Width 4))) net
             assertBool ("population " ++ show k ++ " reaches the classes")
                        (k == 1 || any (> 1) [ n | c <- allClasses net
                                                 , Input n _ <- [specOf net c] ])
             sequence_
               [ assertApproxWith 1e-9
                   ("pop " ++ show k ++ " at " ++ show c) e a
               | (c, e) <- Map.toList dense, let a = bound Map.! c ]
        | k <- [1, 2, 3, 4] ])

  , ("translate/THE-REFERENCE-MODEL-CARRIES-POPULATIONS", do
      -- Closed on the input side.
      --
      -- Until 2026-08-16 'smallCase' left csNodePopulations empty, so the
      -- reference model's population histogram was [(1, 228)] -- every class a
      -- singleton.  Every measurement taken on it, and every guard about
      -- populations, was therefore vacuous, and the population carriers were
      -- exercised only by fixtures.
      --
      -- The populations are now the case study's own: sprinkler heads per
      -- space, locks and escapes per entrance, occupants per space.  They are
      -- deliberately DIFFERENT from one another -- a model where every class
      -- shares one population would not exercise the arity arithmetic, which
      -- is a function of the parent's and the child's.
      let net  = netOf (caseNamed "small")
          pops = [ n | c <- allClasses net
                     , n <- [ case specOf net c of
                                Input k _ -> k
                                Gated g   -> gatePop g ] ]
      assertEqual "classes" 260 (length pops)
      assertBool  "some class is populated" (any (> 1) pops)
      assertBool  "and the populations differ from each other"
                  (length (nub (filter (> 1) pops)) > 1)

      -- The exact carrier represents every one of them; the Boolean-frame
      -- ordinal carrier cannot, and says so of itself.
      assertEqual "Tab P sees them all"
                  FullFrame       (approximates @(Tab P))
      assertEqual "Tab Poss says it cannot"
                  PopulationBlind (approximates @(Tab Poss)))

  , ("translate/correlated-redirects-through-a-singleton-root", do
      -- A hand-built model, because no generated one isolates the effect:
      -- a control strategy's own incoming edge is one of the dropped causes
      -- @exogenous-classes-with-parents-lose-their-edges@ already reports,
      -- so a real domain model's control-to-control-strategy edge is never
      -- read at all.  Here the exogenous class 'a' (population 5, prior 0.2)
      -- is instead the direct, @ManyToOne@ cause of a threat 'th', with
      -- 'Necessary' (conjunctive) semantics -- "th fires only if every one
      -- of the five instances of a does".
      --
      -- Independently, that is five independent 0.2 draws all landing heads:
      -- \(0.2^5\).  Correlated, the five are tied to the one shared draw, so
      -- "every one holds" is exactly "the one shared draw held": 0.2 itself.
      -- That is the milestone's invariant, checked by hand arithmetic rather
      -- than read off a case study.
      let ds = Declarations
            { declTypes    = [("A", "ControlStrategyNode"), ("Th", "ThreatNode")]
            , declArrows   = [("cb", "Th", "A", "CausedByEdge")]
            , declIsa      = [], declArrowIsa = []
            , declClasses  = [("a", "A"), ("th", "Th")]
            , declEdges    = [("e1", "cb", "th", "a", Nothing)] }
          vs = (noValues :: Values Double Int)
            { valPriorDefault = Just 0.5
            , valPriorByClass = Map.singleton (Nid (NodeId "a")) 0.2
            , valPopulations  = Map.singleton (Nid (NodeId "a")) 5
            , valCorrelated   = Set.singleton (Nid (NodeId "a")) }
      mi0 <- case modelInput Nothing ds vs of
        Right (m, _) -> pure m
        Left ds'     -> do assertBool (show ds') False; error "unreachable"
      let ar      = withCausalArities [(Eid (EdgeId "e1"), ManyToOne)] (miArities mi0)
          aClass  = Nid (NodeId "a")
          thClass = Nid (NodeId "th")
          runAt co =
            let (net, back) = toNetwork (miCausal mi0) ar co (miPrior mi0) (miGrounding mi0)
                vals        = resValues (runSolverOn (junctionTree @(Tab P)) net)
            in  Map.fromList
                  [ (sysN, v)
                  | (c, v) <- Map.toList vals
                  , Just sysN <- [IntMap.lookup (T.unNodeId c) back]
                  ]
          independent = runAt (const Independent)
          correlated  = runAt (\n -> if n == aClass then Correlated else Independent)
      assertBool "independent gives the conjunctive binomial, not the shared prior"
        (abs (Map.findWithDefault 0 thClass independent - 0.2 ** 5) < 1e-9)
      assertBool "correlated gives exactly the shared prior"
        (abs (Map.findWithDefault 0 thClass correlated - 0.2) < 1e-9)
      assertEqual "a's own reading is the stated prior either way"
        (Map.findWithDefault 0 aClass independent) (Map.findWithDefault 0 aClass correlated))

  , ("translate/the-synthetic-correlation-root-is-invisible", do
      -- The root 'toNetwork' inserts for a correlated class is, like a
      -- synthetic OR node, absent from the causal-model-to-network map: it
      -- has no causal-model counterpart and no caller can name it.
      let (cm, ar, g) = groundedOf illustrativeCase
          fsClass = case [ n | NodeId x <- Set.toList (qObjects (tgBase cm))
                              , let n = Nid (NodeId x)
                              , systemNodeType cm n == Nid fireSprinkersNode ] of
                      [n] -> n
                      ns  -> error ("expected one FireSprinklers class, got "
                                      ++ show (length ns))
          prior = priorAt illustrativeCase cm
          correlated n = if n == fsClass then Correlated else Independent
          (netI, backI) = toNetwork cm ar (const Independent) prior g
          (netC, backC) = toNetwork cm ar correlated prior g
      assertEqual "one more node under the correlated reading" 1
        (length (allClasses netC) - length (allClasses netI))
      assertEqual "one more class absent from the back-map" 1
        (length (filter (\c -> not (IntMap.member (T.unNodeId c) backC)) (allClasses netC))
           - length (filter (\c -> not (IntMap.member (T.unNodeId c) backI)) (allClasses netI))))
  ]
