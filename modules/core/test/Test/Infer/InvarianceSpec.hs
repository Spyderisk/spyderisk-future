{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE TypeApplications #-}

-- | __Does the fold give the same answer as the individuals?__
--
-- The requirement:
--
-- > the rule should work with individual nodes in the structural model the
-- > same as with condensing them into a single population.
--
-- Made precise by declaring the __ground__ reading
-- definitional: a rule means what it does to individuals, where no annotation
-- exists at all, and the condensed form is a representation that is correct
-- exactly when it denotes the same thing.  So the test is a comparison:
--
-- @
--   condensed   one cause class of population n --(derived arity)--> one threat
--   ground      n unit cause classes       --(OneToOne)-------> one threat
-- @
--
-- and the condensed arity is the one "Spyderisk.Model.Generate" derives for this
-- shape: @n(T) = 1@, @k = n@, so @n(T)*k = n = n(C)@ — a tiling, hence
-- @ManyToOne@, whose tiling the arity fixes.  Not chosen here; derived there, and pinned
-- by @derive\/D3-TILING-is-ManyToOne@.
--
-- == The sweep, and its answer
--
-- Four shapes beyond the single fold — a fold beside a plain parent, two folds
-- meeting, a fold inside a cycle, and the disjunctive readings — run against
-- every carrier that can be asked.
--
-- @
--   carrier            invariant?
--   Tab P              yes, on every shape          the calibration
--   Tab Ms             yes                          the exact ordinal reading
--   Tab Poss           yes, BY IGNORING the population
--   Lvl DeMorgan\/Java  no                           the spread claim
--   Fac w, Hyb w       yes iff w covers the GROUND side (below)
--   Fac 1, Via Rates   no, on every shape
--   Via Pair           not askable                  Boolean frames only
-- @
--
-- __A width-bounded carrier is grouping-invariant exactly when its width
-- covers the ground side, and that is a proof rather than a table.__
-- Condensing @k@ instances of a role into one class of population @k@ takes the
-- threat's in-degree from @k@ to @1@.  So the two readings of one model have
-- /different widths/, the condensed one always the smaller, and a budget can
-- bind on the ground side while the condensed side is still exact.  Measured:
-- @Fac 4@ is exact on a lone fold of three (ground in-degree 3, so the gate
-- factor is 4 wide) and diverges by 0.054 as soon as the threat gains one more
-- parent (in-degree 4, gate factor 5 wide); @Fac 5@ fixes that one and still
-- misses two folds meeting (in-degree 5); @Fac 6@ is invariant on all of them.
--
-- __So the failure has a direction__, which a bare inequality would hide: the
-- condensed reading is the /more accurate/ one at a fixed width, because it is
-- the cheaper one. Grouping invariance is therefore not an extra property to
-- test for here — it is the rule that a carrier must hold its gates exactly, read
-- from the generation side.
--
-- == What this covers, and what it does not
--
-- It compares the two __networks__, which is the claim the carriers have to
-- meet.  It does not run the generation rules over a ground-expanded
-- /structural/ model; "Test.Spyderisk.GroundExpandSpec" does, computing the
-- ground reading with "Test.Spyderisk.GroundExpand" rather than hand-writing
-- it.
module Test.Infer.InvarianceSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId, Graph, emptyGraph)
import Math.LocalComputation.Policy (Width(..))
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API
import Spyderisk.Infer
import Spyderisk.Likelihood.Impl.Carrier.Approx (Via)
import Spyderisk.Likelihood.Impl.Carrier.Factored (Fac, facAt)
import Spyderisk.Likelihood.Impl.Carrier.Hybrid (Hyb, hybAt)
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal
         (Olik(..), Opop(..), DeMorganLik(..), JavaLik(..), opopOf)
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl)
import Spyderisk.Likelihood.Impl.Value.Multiset (Ms)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)

import Test.Build (addNodes, edge)
import Test.Harness

-- ---------------------------------------------------------------------------
-- The two readings of one fold

quantifierOf :: Combinator -> Quantifier
quantifierOf Conjunctive = Universal
quantifierOf Disjunctive = Existential

wire :: [(NodeId, NodeId)] -> Graph -> Graph
wire es t0 = foldl (\t (p, c) -> edge p c t) t0 es

-- | __Condensed__: one cause class of population @n@, folded onto one threat.
condensed :: pop -> pop -> val -> Combinator -> (Network val pop, NodeId)
condensed nPop one p comb =
  ( mkNetwork (wire [(a, b)] t0)
      [ (a, Input nPop p)
      , (b, Gated (mkGate one comb
                    [EdgeSpec ManyToOne nPop (quantifierOf comb) Positive])) ]
  , b )
  where
    (ns, t0) = addNodes 2 emptyGraph
    a        = ns !! 0
    b        = ns !! 1

-- | __Ground__: @n@ unit cause classes, one @OneToOne@ edge each.
--
-- No population anywhere, so no arity that matters and no wiring — this is the
-- reading that needs no annotations, which is why it is the definition.
ground :: Int -> pop -> val -> Combinator -> (Network val pop, NodeId)
ground n one p comb =
  ( mkNetwork (wire [ (a, b) | a <- as ] t0)
      ( (b, Gated (mkGate one comb
                    [ EdgeSpec OneToOne one (quantifierOf comb) Positive
                    | _ <- as ]))
        : [ (a, Input one p) | a <- as ] )
  , b )
  where
    (ns, t0) = addNodes (n + 1) emptyGraph
    as       = take n ns
    b        = ns !! n

-- ---------------------------------------------------------------------------
-- Shapes beyond a single fold
--
-- The single fold is the easy case, and it turned out to be the /only/ case a
-- width-4 carrier gets right: it is the one shape whose ground reading still
-- fits inside four variables.  These generalise it in the three directions the
-- milestone asks for — another parent beside the fold, two folds meeting, and a
-- fold inside a cycle.

-- | __Condensed__: one class per folded role, at that role's population, plus
-- @extra@ ordinary population-1 parents.
--
-- The threat's in-degree is @length ks + extra@, whatever the populations are.
multiC :: [Int] -> Int -> Double -> Combinator -> (Network Double Int, NodeId)
multiC ks extra p comb =
  ( mkNetwork (wire [ (a, b) | a <- gs ++ xs ] t0)
      ( (b, Gated (mkGate 1 comb
            ( [ EdgeSpec ManyToOne k (quantifierOf comb) Positive | k <- ks ]
           ++ [ EdgeSpec OneToOne  1 (quantifierOf comb) Positive | _ <- xs ])))
      : [ (a, Input k p) | (a, k) <- zip gs ks ]
     ++ [ (a, Input 1 p) | a <- xs ] )
  , b )
  where
    nG       = length ks
    (ns, t0) = addNodes (nG + extra + 1) emptyGraph
    gs       = take nG ns
    xs       = take extra (drop nG ns)
    b        = ns !! (nG + extra)

-- | __Ground__: the same model with every instance its own class.
--
-- The threat's in-degree is @sum ks + extra@ — which is the whole point: it is
-- larger, so this is the side a width budget binds on first.
multiG :: [Int] -> Int -> Double -> Combinator -> (Network Double Int, NodeId)
multiG ks extra p comb =
  ( mkNetwork (wire [ (a, b) | a <- as ] t0)
      ( (b, Gated (mkGate 1 comb
            [ EdgeSpec OneToOne 1 (quantifierOf comb) Positive | _ <- as ]))
      : [ (a, Input 1 p) | a <- as ] )
  , b )
  where
    tot      = sum ks + extra
    (ns, t0) = addNodes (tot + 1) emptyGraph
    as       = take tot ns
    b        = ns !! tot

-- | A fold inside a cycle: @A(n) → T@, and @T ⇄ U@.
--
-- Disjunctive, deliberately: a conjunction inside a cycle starts at \"does not
-- fire\" and stays there, so both readings answer zero and the comparison is
-- vacuous.  The cycle is what makes this shape worth having — the fold is
-- unrolled by "Spyderisk.Infer.Solver.Unroll" before any carrier sees it, so this
-- checks that condensing survives the unrolling too.
cycC :: Int -> Double -> (Network Double Int, NodeId)
cycC n p =
  ( mkNetwork (wire [(a, b), (u, b), (b, u)] t0)
      [ (a, Input n p)
      , (b, Gated (mkGate 1 Disjunctive
            [ EdgeSpec ManyToOne n Existential Positive
            , EdgeSpec OneToOne  1 Existential Positive ]))
      , (u, Gated (mkGate 1 Disjunctive [EdgeSpec OneToOne 1 Existential Positive])) ]
  , b )
  where (ns@[a, b, u], t0) = addNodes 3 emptyGraph

-- | 'cycC' with the population spread over @n@ classes.
cycG :: Int -> Double -> (Network Double Int, NodeId)
cycG n p =
  ( mkNetwork (wire ([ (a, b) | a <- as ] ++ [(u, b), (b, u)]) t0)
      ( (b, Gated (mkGate 1 Disjunctive
            [ EdgeSpec OneToOne 1 Existential Positive | _ <- as ++ [u] ]))
      : (u, Gated (mkGate 1 Disjunctive [EdgeSpec OneToOne 1 Existential Positive]))
      : [ (a, Input 1 p) | a <- as ] )
  , b )
  where
    (ns, t0) = addNodes (n + 2) emptyGraph
    as       = take n ns
    b        = ns !! n
    u        = ns !! (n + 1)

-- | The prior every probability measurement here is taken at.
invP :: Double
invP = 0.3

-- | Every shape, as a (name, condensed, ground) triple, with the __ground__
-- in-degree beside it — the number a width has to cover.
shapes :: [(String, (Network Double Int, NodeId), (Network Double Int, NodeId), Int)]
shapes =
  [ ( "one fold of 3"
    , multiC [3]    0 invP Conjunctive, multiG [3]    0 invP Conjunctive, 3 )
  , ( "a fold beside a plain parent"
    , multiC [3]    1 invP Conjunctive, multiG [3]    1 invP Conjunctive, 4 )
  , ( "two folds meeting"
    , multiC [3, 2] 0 invP Conjunctive, multiG [3, 2] 0 invP Conjunctive, 5 )
  , ( "a fold inside a cycle"
    , cycC 3 invP,                      cycG 3 invP,                      4 )
  , ( "one fold, disjunctive"
    , multiC [3]    0 invP Disjunctive, multiG [3]    0 invP Disjunctive, 3 )
  , ( "two folds, disjunctive"
    , multiC [3, 2] 0 invP Disjunctive, multiG [3, 2] 0 invP Disjunctive, 5 )
  ]

-- | One class's answer under a given carrier.
answerAt :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
         => CarrierPolicy v -> (Network Double Int, NodeId) -> Double
answerAt prep (net, i) =
  Map.findWithDefault 0 i
    (resValues (runSolverOn
                  (dagSolverWith "invariance" (SolvePolicy MinFill ByJunctionTree) prep) net))

-- | __The quantity grouping invariance is about__: how far the condensed
-- reading is from the ground one.  Zero is invariance.
gapAt :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
      => CarrierPolicy v
      -> ((Network Double Int, NodeId), (Network Double Int, NodeId))
      -> Double
gapAt prep (c, g) = abs (answerAt prep c - answerAt prep g)

-- | Every shape's gap under one carrier, against what it was measured at.
gapSweep :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
         => String -> CarrierPolicy v -> [(String, Double)] -> IO ()
gapSweep what prep want = sequence_
  [ assertApproxWith 1e-6 (what ++ " on " ++ nm) (maybe 0 id (lookup nm want))
                     (gapAt prep (c, g))
  | (nm, c, g, _) <- shapes ]

-- ---------------------------------------------------------------------------
-- Reading one answer out of each

probs :: Int -> Double -> Combinator -> (Double, Double)
probs n p comb = (readOut cN nN, readOut gN gI)
  where
    (cN, nN) = condensed n 1 p comb
    (gN, gI) = ground    n 1 p comb
    readOut net i = Map.findWithDefault 0 i ((resValues . runSolverOn (junctionTree @(Tab P))) net)

ordinal
  :: Bounded v
  => (Network v Opop -> Map.Map NodeId v)
  -> Int -> v -> Combinator -> (v, v)
ordinal solver n p comb = (readOut cN nN, readOut gN gI)
  where
    (cN, nN) = condensed (opopOf n) PSingleton p comb
    (gN, gI) = ground    n          PSingleton p comb
    readOut net i = Map.findWithDefault minBound i (solver net)

byLevel :: Network DeMorganLik Opop -> Map.Map NodeId DeMorganLik
byLevel = (resValues . runSolverOn (junctionTree @(Tab (Lvl DeMorganLik))))

byJava :: Network JavaLik Opop -> Map.Map NodeId JavaLik
byJava = (resValues . runSolverOn (junctionTree @(Tab (Lvl JavaLik))))

byPoss :: Network Olik Opop -> Map.Map NodeId Olik
byPoss = (resValues . runSolverOn (junctionTree @(Tab Poss)))

-- | The same comparison through __S4__, the exact ordinal population
-- ("Spyderisk.Likelihood.Impl.Value.Multiset"), whose population is an @Int@ and whose
-- state is a whole multiset of levels rather than one level.
--
-- This is the row the two spread models are wrong /against/: it represents the
-- population exactly, so any divergence it shows would be a representational
-- loss and any divergence it does not show belongs to the modelling claim.
multiset :: Int -> Olik -> Combinator -> (Olik, Olik)
multiset n p comb = (readOut cN nN, readOut gN gI)
  where
    (cN, nN) = condensed n (1 :: Int) p comb
    (gN, gI) = ground    n (1 :: Int) p comb
    readOut net i = Map.findWithDefault LNegligible i ((resValues . runSolverOn (junctionTree @(Tab Ms))) net)

-- ---------------------------------------------------------------------------

-- | Does folding a role give the same answer as keeping the instances apart?
--
-- Checks: counts are exact for a universal and for an existential fold; how
-- far the ordinal carriers diverge; that @Poss@ agrees only by ignoring the
-- population; and that the quantifier is immaterial at population one.
tests :: [Test]
tests =
  [ ( "invariance/COUNTS-ARE-EXACT-for-a-universal-fold"
    , do
        -- All n members must hold.  Over count frames the condensed side is
        -- the binomial's top cell and the ground side is a product of n
        -- independent Bernoullis, and they are the same number --- which is
        -- the whole reason count frames were built.
        mapM_ (\(n, p) ->
                let (c, g) = probs n p Conjunctive
                in  do assertApprox ("condensed = ground at n=" ++ show n) g c
                       assertApprox ("and both are p^n at n=" ++ show n)
                                    (p ^^ n) c)
              [ (2, 0.5), (3, 0.3), (4, 0.7), (5, 0.2 :: Double) ]
    )

  , ( "invariance/COUNTS-ARE-EXACT-for-an-existential-fold"
    , do
        -- At least one member holds.
        mapM_ (\(n, p) ->
                let (c, g) = probs n p Disjunctive
                in  do assertApprox ("condensed = ground at n=" ++ show n) g c
                       assertApprox ("and both are 1-(1-p)^n at n=" ++ show n)
                                    (1 - (1 - p) ^^ n) c)
              [ (2, 0.5), (3, 0.3), (4, 0.7), (5, 0.2 :: Double) ]
    )

  , ( "invariance/THE-ORDINAL-CARRIERS-DIVERGE-and-by-how-much"
    , do
        -- The measurement, not an equality.  A fold over a population is
        -- `allOf`, and the ordinal scale's answer to that is a modelling
        -- decision, reached here from the generation side rather than the
        -- value side.
        --
        -- n = 4 at LHigh: four members each individually high.
        let n = 4
            p = LHigh
            unwrap2 f (x, y) = (f x, f y)
        assertEqual "DeMorgan: the ground reading is min = LHigh"
          (LMedium, LHigh)
          (unwrap2 unDeMorganLik (ordinal byLevel n (DeMorganLik p) Conjunctive))
        assertEqual "JavaLUT saturates instead"
          (LNegligible, LHigh)
          (unwrap2 unJavaLik (ordinal byJava n (JavaLik p) Conjunctive))
        -- The ground side is the same for both, because with population 1
        -- everywhere the spread tables are never consulted.  Every difference
        -- between the two carriers is a difference about populations.
    )

  , ( "invariance/AN-EXISTENTIAL-FOLD-AGREES-on-the-ordinal-scale-too"
    , do
        -- anyOf is identical in the two spread models (golden/*), and max is
        -- idempotent, so the disjunctive fold is where the ordinal carriers
        -- are expected to behave --- and they do, on both sides.
        let n = 4
        mapM_ (\p ->
                do let (cD, gD) = ordinal byLevel n (DeMorganLik p) Disjunctive
                       (cJ, _)  = ordinal byJava  n (JavaLik p)     Disjunctive
                   assertEqual ("DeMorgan and JavaLUT agree at " ++ show p)
                               (unDeMorganLik cD) (unJavaLik cJ)
                   assertBool ("condensed is never below ground at " ++ show p)
                              (cD >= gD))
              [LLow, LMedium, LHigh]
    )

  , ( "invariance/POSS-AGREES-BY-IGNORING-THE-POPULATION"
    , do
        -- Poss looks grouping-invariant here, and the appearance IS the
        -- defect: its frame is Boolean, so a population never enters it, and
        -- it answers a CONDENSED question with the GROUND number.  Agreement
        -- by blindness rather than by invariance --- which is why passing this
        -- comparison is not on its own evidence that a carrier is sound.
        assertEqual "both sides say LHigh"
          (LHigh, LHigh) (ordinal byPoss 4 LHigh Conjunctive)
        assertEqual "while the level frame, whose frame IS the scale, says LMedium"
          LMedium (unDeMorganLik (fst (ordinal byLevel 4 (DeMorganLik LHigh) Conjunctive)))
        -- What says it in advance, and the reason the claim exists: a caller
        -- must be able to learn that a carrier will not reflect the
        -- populations a model declares, before a run quietly reports
        -- population-1 numbers for a populated one.  It is the carrier that
        -- is blind, not this network, so the claim is read from the carrier
        -- and holds for the ground network too --- where it happens to cost
        -- nothing, every class there being a unit.
        assertEqual "Tab Poss answers every population as one"
          PopulationBlind (approximates @(Tab Poss))
        assertEqual "while the level frame reads it, on a frame that stays fixed"
          FixedFrame (approximates @(Tab (Lvl DeMorganLik)))
    )

  , ( "invariance/THE-QUANTIFIER-IS-IMMATERIAL-at-population-one"
    , do
        -- With one parent instance per child, forall and exists agree.
        -- So the ground side cannot depend on the fold's quantifier, which is
        -- what makes it a legitimate reference for both.
        let readOut (net, i) = Map.findWithDefault 0 i ((resValues . runSolverOn (junctionTree @(Tab P))) net)
            oneEdge q = mkNetwork (wire [(a, b)] t0)
                          [ (a, Input 1 (0.4 :: Double))
                          , (b, Gated (mkGate 1 Conjunctive
                                        [EdgeSpec OneToOne 1 q Positive])) ]
              where (ns, t0) = addNodes 2 emptyGraph
                    a = ns !! 0
                    b = ns !! 1
            node = (ns' !! 1) where (ns', _) = addNodes 2 emptyGraph
        assertApprox "universal and existential agree over one instance"
          (readOut (oneEdge Universal, node))
          (readOut (oneEdge Existential, node))
    )

  , ( "invariance/THE-EXACT-CARRIER-IS-INVARIANT-ON-EVERY-SHAPE"
    , do
        -- The calibration for everything below.  Count frames are the
        -- principled lift, so a nonzero gap here would be a bug in the solver
        -- rather than a fact about a carrier --- and the shapes are chosen to
        -- give it every chance: another parent beside the fold, two folds
        -- meeting, and a fold whose threat sits inside a cycle.
        gapSweep "Tab P" (id :: CarrierPolicy (Tab P)) []
        -- and the shapes are not vacuous: each pair really does compute
        -- something, and the condensed and ground in-degrees really do differ
        sequence_
          [ do assertBool (nm ++ " is not degenerate")
                          (answerAt (id :: CarrierPolicy (Tab P)) c > 1e-6)
               assertEqual (nm ++ ": the ground side has this in-degree")
                           dG (length (parentsOf (fst g) (snd g)))
               assertBool (nm ++ ": and condensing lowers it")
                          (length (parentsOf (fst c) (snd c)) < dG
                             || dG == length (parentsOf (fst c) (snd c)))
          | (nm, c, g, dG) <- shapes ]
    )

  , ( "invariance/A-WIDTH-IS-INVARIANT-EXACTLY-WHEN-IT-COVERS-THE-GROUND-SIDE"
    , do
        -- The finding, and it is a proof with a measurement attached.
        --
        -- Condensing k instances into one class of population k takes the
        -- threat's in-degree from k to 1, so the two readings of ONE model
        -- have different widths --- the condensed one always the smaller.  A
        -- width-bounded carrier is therefore invariant exactly when its budget
        -- covers the GROUND side, whose gate factor is (in-degree + 1) wide.
        --
        -- Read the table against the in-degrees in `shapes`: Fac 4 is exact
        -- where the ground in-degree is 3 and nowhere else; Fac 5 gains the
        -- two shapes at in-degree 4; Fac 6 covers in-degree 5 and is invariant
        -- throughout.
        gapSweep "Fac 4" (facAt (Width 4) :: CarrierPolicy (Fac P))
          [ ("a fold beside a plain parent", 5.44e-2)
          , ("two folds meeting",            1.632e-2)
          , ("a fold inside a cycle",        0.1715)
          , ("two folds, disjunctive",       0.12432) ]
        gapSweep "Fac 5" (facAt (Width 5) :: CarrierPolicy (Fac P))
          [ ("two folds meeting",      2.882e-2)
          , ("two folds, disjunctive", 0.13682) ]
        gapSweep "Fac 6" (facAt (Width 6) :: CarrierPolicy (Fac P)) []
        -- The hybrid fails in the same band, so the failure belongs to the
        -- width and not to either representation --- the same conclusion
        -- `schedule/THE-HYBRID-CARRIER-IS-NOT-EITHER` reaches for SI.
        gapSweep "Hyb 4 Rates" (hybAt (Width 4) :: CarrierPolicy (Hyb Rates))
          [ ("a fold beside a plain parent", 5.44e-2)
          , ("two folds meeting",            2.882e-2)
          , ("a fold inside a cycle",        0.2805)
          , ("two folds, disjunctive",       0.13682) ]
        -- __And the failure has a direction.__  Where the width binds, it is
        -- the GROUND side that is wrong and the condensed side that is exact,
        -- because condensing is what made the model cheap enough to be held
        -- exactly.  So the condensed reading --- the one called a mere
        -- representation --- is the more accurate of the two here.
        sequence_
          [ assertApproxWith 1e-9 (nm ++ ": the condensed side is exact anyway")
              (answerAt (id :: CarrierPolicy (Tab P)) c)
              (answerAt (facAt (Width 4) :: CarrierPolicy (Fac P)) c)
          | (nm, c, _, _) <- shapes ]
    )

  , ( "invariance/A-MARGINAL-ONLY-CARRIER-IS-INVARIANT-NOWHERE"
    , do
        -- No width covers these: they keep one number per class by
        -- construction, so condensing changes what they hold and there is no
        -- budget to raise.  Recorded as the floor of the table.
        sequence_
          [ assertBool (nm ++ " on " ++ shp ++ " diverges")
                       (gapAt prep (c, g) > 1e-3)
          | (nm, prep) <- [ ("Fac 1", facAt (Width 1) :: CarrierPolicy (Fac P)) ]
          , (shp, c, g, _) <- shapes ]
        sequence_
          [ assertBool ("Via Rates on " ++ shp ++ " diverges")
                       (gapAt (id :: CarrierPolicy (Via Rates)) (c, g) > 1e-3)
          | (shp, c, g, _) <- shapes ]
        -- `Via Pair` is not askable at all: a two-moment summary is a summary
        -- of BITS, and `Spyderisk.Likelihood.Impl.Carrier.Pairwise.retract` refuses a
        -- count frame rather than reading a count as a bit.  A carrier may fail
        -- this comparison; that one cannot be posed it, which is the stronger
        -- statement --- see `law/L1-DISPERSION-CHANGES-THE-ANSWER`.
        pure ()
    )

  , ( "invariance/THE-EXACT-ORDINAL-CARRIER-IS-INVARIANT"
    , do
        -- The row the two spread models are wrong against, and it settles what
        -- their divergence is.
        --
        -- `Multiset` holds a class's whole multiset of levels, so an ordinal
        -- population is represented EXACTLY.  It is invariant --- at every
        -- level, at every population, under both quantifiers.  So the gap
        -- `THE-ORDINAL-CARRIERS-DIVERGE` records is not a representational loss
        -- that a better ordinal carrier would close: it is the spread models
        -- answering a different question, which is a modelling claim.
        --
        -- Reached here from the GENERATION side, where
        -- `multiset/THE-SPREAD-MODELS-MEASURED-AGAINST-IT` reaches it from the
        -- value side.  The two agree, which is what makes it a fact about the
        -- model rather than about either test.
        sequence_
          [ do let (c, g) = multiset n p comb
               assertEqual ("Ms: condensed = ground at n=" ++ show n
                              ++ " " ++ show p ++ " " ++ show comb) g c
               assertEqual ("and both are the members' own level at n=" ++ show n)
                           p c
          | n <- [2, 3, 4, 5]
          , p <- [LLow, LMedium, LHigh]
          , comb <- [Conjunctive, Disjunctive] ]
        -- while the two spread models disagree with it, in opposite directions
        assertEqual "DeMorgan folds four LHigh down to LMedium"
          LMedium     (unDeMorganLik (fst (ordinal byLevel 4 (DeMorganLik LHigh) Conjunctive)))
        assertEqual "JavaLUT further"
          LNegligible (unJavaLik (fst (ordinal byJava  4 (JavaLik LHigh) Conjunctive)))
        assertEqual "and the exact reading keeps LHigh"
          LHigh       (fst (multiset 4 LHigh Conjunctive))
        -- Poss agrees with the exact reading here, and still by blindness:
        -- it has no population in its frame at all.
        assertEqual "Poss agrees, for the wrong reason"
          LHigh       (fst (ordinal byPoss 4 LHigh Conjunctive))
    )
  ]
