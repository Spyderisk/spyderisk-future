{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __A total carrier for one value per class, and the two gate evaluators
-- that sit on it.__
--
-- "Spyderisk.Likelihood.Impl.Carrier.PerClass" makes
-- 'Math.ValuationAlgebra.combine' and 'Math.ValuationAlgebra.marginalise'
-- total for a carrier holding a single independent value per class.  Two
-- carriers are built on it and differ in one method,
-- 'Spyderisk.Likelihood.Impl.Carrier.PerClass.evGate':
--
--   * "Spyderisk.Likelihood.Impl.Carrier.TripleTot" reads a parent's summarised
--     \"all fire\" / \"any fire\" pair, computed once at the parent's own
--     population;
--   * "Spyderisk.Likelihood.Impl.Carrier.LevelFac" recomputes both at every edge,
--     from the parent's level and that edge's own effective population.
--
-- These tests fix four things: that the totalisation changed no answer the
-- partial carrier already gave, that the shapes it refused now have answers,
-- which of V1--V5 survive, and exactly where the two gate evaluators part
-- company.
module Test.Infer.PerClassSpec (tests) where

import Control.Exception (SomeException, evaluate, try)
import Data.List (permutations)
import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..), emptyGraph)
import Math.LocalComputation.Approx (include, retractAt)
import Math.LocalComputation.Carrier.Table (Tab)
import Math.ValuationAlgebra
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Likelihood.API.GateEval (GateEval(..))
import Spyderisk.Likelihood.Impl.Carrier.LevelFac (LevelFac, Lev(..))
import Spyderisk.Likelihood.Impl.Carrier.PerClass
import Spyderisk.Likelihood.Impl.Carrier.TripleFac (TripleFac)
import Spyderisk.Likelihood.Impl.Carrier.TripleTot (TripleTot)
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (firesL)
import Spyderisk.Likelihood.Impl.Value.Triple (Triple, tTypical)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal
import Spyderisk.Vocab.Population (share)
import Test.Build (addNodes, edge)
import Test.Harness

type V = DeMorganLik

lik :: Olik -> V
lik = DeMorganLik

allL :: [Olik]
allL = [minBound .. maxBound]

-- ---------------------------------------------------------------------------
-- Networks

-- | @A -> B@ through one edge of the given shape.
oneEdge :: Olik -> Opop -> Opop -> Arity -> Quantifier
        -> (ClassId, Network V Opop)
oneEdge p nP nC m q = (b, mkNetwork t
  [ (a, Input nP (lik p))
  , (b, Gated (mkGate nC Disjunctive [EdgeSpec m nP q Positive])) ])
  where
    ([a, b], t0) = addNodes 2 emptyGraph
    t            = edge a b t0

-- | @A -> B -> C@, the chain the partial carrier's own tests use.
chainL :: Quantifier -> Opop -> Olik -> Network V Opop
chainL q k p = mkNetwork t
  [ (a, Input k (lik p))
  , (b, Gated (mkGate k Disjunctive [e]))
  , (c, Gated (mkGate k Disjunctive [e])) ]
  where
    e             = EdgeSpec OneToOne k q Positive
    ([a, b, c], t0) = addNodes 3 emptyGraph
    t             = edge b c (edge a b t0)

-- | @E -> A@, @A <-> B@: a two-parent disjunctive cycle driven from outside.
cycleL :: Olik -> Network V Opop
cycleL p = mkNetwork t
  [ (e, Input PSingleton (lik p))
  , (a, Gated (mkGate PSingleton Disjunctive [ex, ex]))
  , (b, Gated (mkGate PSingleton Disjunctive [ex])) ]
  where
    ex            = EdgeSpec OneToOne PSingleton Existential Positive
    ([e, a, b], t0) = addNodes 3 emptyGraph
    t             = edge a b (edge b a (edge e a t0))

-- | @A -> B@, @A -> C@, @D = B and C@ — a shared cause read twice.
diamondL :: Olik -> Network V Opop
diamondL p = mkNetwork t
  [ (a, Input PSingleton (lik p))
  , (b, Gated (mkGate PSingleton Disjunctive [one1]))
  , (c, Gated (mkGate PSingleton Disjunctive [one1]))
  , (d, Gated (mkGate PSingleton Conjunctive [one1, one1])) ]
  where
    one1               = EdgeSpec OneToOne PSingleton Existential Positive
    ([a, b, c, d], t0) = addNodes 4 emptyGraph
    t = edge c d (edge b d (edge a c (edge a b t0)))

-- ---------------------------------------------------------------------------
-- Routes

byTripleFac :: Network V Opop -> Map.Map ClassId V
byTripleFac n = mustConverge (runSolverOn (kleeneFlat @(TripleFac V) 100) n)

byTripleTot :: Network V Opop -> Map.Map ClassId V
byTripleTot n = mustConverge (runSolverOn (kleeneFlat @(TripleTot V) 100) n)

byLevelFac :: Network V Opop -> Map.Map ClassId V
byLevelFac n = mustConverge (runSolverOn (kleeneFlat @(LevelFac V) 100) n)

byLevelTable :: Network V Opop -> Map.Map ClassId V
byLevelTable = resValues . runSolverOn (junctionTree @(Tab (Lvl V)))

-- ---------------------------------------------------------------------------
-- Raw valuations, for the shapes a network never builds

va, vb, vc, vd :: ClassId
[va, vb, vc, vd] = map NodeId [0, 1, 2, 3]

-- | A gate on @[p]@ with child @a@, at the given edge shape.
gate1 :: Arity -> Opop -> Opop -> Quantifier -> Gate Opop
gate1 m nP nC q = mkGate nC Disjunctive [EdgeSpec m nP q Positive]

-- | A two-parent conjunctive gate at unit populations.
gate2 :: Gate Opop
gate2 = mkGate PSingleton Conjunctive
          [ EdgeSpec OneToOne PSingleton Existential Positive
          , EdgeSpec OneToOne PSingleton Existential Positive ]

-- | Did evaluating this throw?
throws :: a -> IO Bool
throws x = do
  r <- try (evaluate x >> pure ()) :: IO (Either SomeException ())
  pure (either (const True) (const False) r)

-- ---------------------------------------------------------------------------
-- The tests

-- | Checks the totalisation against the partial carrier it replaces and
-- against the old bespoke sweep; exercises the three shapes the partial
-- carrier refused, and the gate that never becomes ready; records which of
-- V1--V5 hold; checks 'Math.LocalComputation.Approx.retractAt' against
-- 'Math.LocalComputation.Approx.include' exhaustively over the scale; and
-- measures, over every edge shape, where the two gate evaluators diverge.
tests :: [Test]
tests =
  [ ("tripletot/AGREES-WITH-TRIPLEFAC-ON-KLEENES-SCHEDULE", do
      -- The totalisation must change no answer the partial carrier already
      -- gave.  Same networks its own tests use -- a chain at both quantifiers
      -- over a spread of populations, and a cycle -- read on every class.
      sequence_
        [ assertEqual (nm ++ " at " ++ show c)
                      (byTripleFac net Map.! c) (byTripleTot net Map.! c)
        | (nm, net) <- [ ("chain " ++ show (q, k, p), chainL q k p)
                       | q <- [Existential, Universal]
                       , k <- [minBound .. maxBound]
                       , p <- [LLow, LMedium, LHigh] ]
                    ++ [ ("cycle " ++ show p, cycleL p) | p <- allL ]
                    ++ [ ("diamond " ++ show p, diamondL p) | p <- allL ]
        , c <- allClasses net ])

  , ("tripletot/AND-SO-DOES-THE-OLD-JAVA-SWEEP", do
      -- Through the bespoke sweep rather than the generic solver, so the
      -- agreement is with the algorithm and not only with its repackaging.
      sequence_
        [ assertEqual (show (q, k, p) ++ " at " ++ show c)
                      (old Map.! c) (byTripleTot net Map.! c)
        | q <- [Existential, Universal]
        , k <- [PSingleton, PFew, PSome]
        , p <- [LLow, LMedium, LHigh]
        , let net = chainL q k p
              old = Map.map tTypical
                      (mustConverge (runSolverOn (triples 100) net))
        , c <- allClasses net ])

  , ("perclass/IS-TOTAL-WHERE-TRIPLEFAC-REFUSES", do
      -- The three shapes the partial carrier has no definition for.  Each is
      -- checked twice: that the partial carrier throws, and that this one
      -- gives the answer independence dictates.
      let pA = priorOf va PSingleton (lik LHigh)   :: TripleTot V
          pB = priorOf vb PSingleton (lik LMedium) :: TripleTot V
          gC = gateFactor [va] vc (gate1 OneToOne PSingleton PSingleton Existential)
                 :: TripleTot V
          gD = gateFactor [vb] vd (gate1 OneToOne PSingleton PSingleton Existential)
                 :: TripleTot V

          fA = priorOf va PSingleton (lik LHigh)   :: TripleFac V
          fB = priorOf vb PSingleton (lik LMedium) :: TripleFac V
          fD = gateFactor [vb] vd (gate1 OneToOne PSingleton PSingleton Existential)
                 :: TripleFac V

      -- 1. two priors of different classes
      bad1 <- throws (vDomain (combine fA fB))
      assertBool "TripleFac refuses two priors" bad1
      let two = combine pA pB
      assertEqual "domain is the union" (domain [va, vb]) (vDomain two)
      assertEqual "A survives" (lik LHigh)   (readAt two va PSingleton)
      assertEqual "B survives" (lik LMedium) (readAt two vb PSingleton)

      -- 2. a gate combined with a prior of a class that is not its parent
      bad2 <- throws (vDomain (combine fD fA))
      assertBool "TripleFac refuses a bystander" bad2
      let bys = combine (combine gD pB) pA
      assertEqual "the bystander is untouched" (lik LHigh) (readAt bys va PSingleton)
      assertEqual "and the gate still fires"   (lik LMedium) (readAt bys vd PSingleton)

      -- 3. two gate factors, different gates
      let twoG = combine (combine gC gD) (combine pA pB)
      assertEqual "domain is the union"
                  (domain [va, vb, vc, vd]) (vDomain twoG)
      assertEqual "C from A" (lik LHigh)   (readAt twoG vc PSingleton)
      assertEqual "D from B" (lik LMedium) (readAt twoG vd PSingleton))

  , ("perclass/A-GATE-MISSING-A-PARENT-READS-IT-AT-THE-FLOOR", do
      -- The stated answer for a gate that never becomes ready: the missing
      -- parent is "not known to fire".  A disjunctive gate over one absent
      -- parent is therefore at the floor, and this is what makes marginalise
      -- total rather than partial.
      let gC = gateFactor [va] vc (gate1 OneToOne PSingleton PSingleton Existential)
                 :: TripleTot V
      assertEqual "no parent, so the floor"
                  (lik LNegligible) (readAt gC vc PSingleton)
      -- and with the parent present it is the parent's level
      let withP = combine gC (priorOf va PSingleton (lik LHigh) :: TripleTot V)
      assertEqual "with a parent" (lik LHigh) (readAt withP vc PSingleton))

  , ("perclass/marginalise-is-always-single-valued", do
      -- Every result of marginalise is a product of independent per-class
      -- values, with no gate left to apply.  This is the invariant that makes
      -- the projection lossless on everything a marginalise-after-combine
      -- schedule builds.
      let fs = [ priorOf va PSingleton (lik LHigh) :: TripleTot V
               , priorOf vb PSingleton (lik LLow)
               , gateFactor [va, vb] vc gate2
               , gateFactor [vc] vd (gate1 OneToOne PSingleton PSingleton Existential) ]
          whole = combineAll fs
      assertBool "the combination still carries gates"
                 (not (singleValued whole))
      sequence_
        [ assertBool ("marginalise " ++ show x)
                     (singleValued (marginalise x whole))
        | x <- map domain [[va], [vc], [vd], [va, vb], [va, vb, vc, vd]] ])

  , ("perclass/COMBINE-IS-ORDER-INDEPENDENT", do
      -- Exhaustive, not sampled: the factors below are combined in every one
      -- of the 5! orders and the results compared as values, then read at
      -- every class.  Combine is a merge of maps under a commutative,
      -- associative and idempotent join and applies no gate, so this is a
      -- finite check of a property that holds by construction.
      let fs = [ priorOf va PSingleton (lik LHigh) :: TripleTot V
               , priorOf vb PSingleton (lik LLow)
               , gateFactor [va, vb] vc gate2
               , gateFactor [vc] vd (gate1 OneToOne PSingleton PSingleton Existential)
               , priorOf vd PSingleton (lik LNegligible) ]
          ref = combineAll fs
      sequence_
        [ do assertEqual ("order " ++ show i) ref (combineAll p)
             sequence_
               [ assertEqual ("order " ++ show i ++ " at " ++ show c)
                             (readAt ref c PSingleton) (readAt (combineAll p) c PSingleton)
               | c <- [va, vb, vc, vd] ]
        | (i, p) <- zip [(0 :: Int) ..] (permutations fs) ]
      -- and the same for the other gate evaluator
      let gs = [ priorOf va PSingleton (lik LHigh) :: LevelFac V
               , priorOf vb PSingleton (lik LLow)
               , gateFactor [va, vb] vc gate2
               , gateFactor [vc] vd (gate1 OneToOne PSingleton PSingleton Existential)
               , priorOf vd PSingleton (lik LNegligible) ]
          gref = combineAll gs
      sequence_
        [ assertEqual ("level order " ++ show i) gref (combineAll p)
        | (i, p) <- zip [(0 :: Int) ..] (permutations gs) ])

  , ("perclass/V1-labelling-and-V2-commutative-semigroup", do
      let fs = [ priorOf va PSingleton (lik LHigh) :: TripleTot V
               , priorOf vb PSingleton (lik LLow)
               , gateFactor [va, vb] vc gate2
               , gateFactor [vc] vd (gate1 OneToOne PSingleton PSingleton Existential) ]
      sequence_
        [ do assertEqual "V1" (vDomain f `domUnion` vDomain g)
                              (vDomain (combine f g))
             assertEqual "V2 commutative" (combine f g) (combine g f)
        | f <- fs, g <- fs ]
      sequence_
        [ assertEqual "V2 associative"
                      (combine f (combine g h)) (combine (combine f g) h)
        | f <- fs, g <- fs, h <- fs ])

  , ("perclass/V3-projection-and-V4-transitivity", do
      let whole = combineAll
                    [ priorOf va PSingleton (lik LHigh) :: TripleTot V
                    , priorOf vb PSingleton (lik LLow)
                    , gateFactor [va, vb] vc gate2
                    , gateFactor [vc] vd (gate1 OneToOne PSingleton PSingleton Existential) ]
      sequence_
        [ assertEqual ("V3 " ++ show x) x (vDomain (marginalise x whole))
        | x <- map domain [[va], [vc], [va, vc], [va, vb, vc, vd]] ]
      sequence_
        [ assertEqual ("V4 " ++ show (y, z))
                      (marginalise z whole) (marginalise z (marginalise y whole))
        | (y, z) <- map (\(a, b) -> (domain a, domain b))
                        [ ([va, vb, vc], [va])
                        , ([va, vb, vc, vd], [vc])
                        , ([va, vb, vc, vd], [va, vb]) ] ])

  , ("perclass/V5-HOLDS-WHERE-A-GATES-PARENTS-SURVIVE-AND-FAILS-WHERE-THEY-DO-NOT", do
      -- The one axiom this carrier gives up, with the condition that says
      -- exactly where.  f is a gate on {A, B, C}; g supplies A and B.
      let f = gateFactor [va, vb] vc gate2 :: TripleTot V
          g = combine (priorOf va PSingleton (lik LHigh))
                      (priorOf vb PSingleton (lik LLow)) :: TripleTot V
          x = vDomain f
          y = vDomain g
      -- Marginalising g onto x n y keeps A and B, which are all f's gate
      -- reads, so V5 holds -- observationally, on every class.
      let lhs = marginalise x (combine f g)
          rhs = combine f (marginalise (x `domMeet` y) g)
      sequence_
        [ assertEqual ("V5 at " ++ show c)
                      (readAt lhs c PSingleton) (readAt rhs c PSingleton)
        | c <- [va, vb, vc] ]
      -- And where a projection removes a parent the gate still reads, it does
      -- not: D's gate reads C, and marginalising C away floors it.
      let f'  = gateFactor [vc] vd (gate1 OneToOne PSingleton PSingleton Existential)
                  :: TripleTot V
          g'  = priorOf vc PSingleton (lik LHigh) :: TripleTot V
          kept    = readAt (combine f' g') vd PSingleton
          dropped = readAt (combine f' (marginalise (domEmpty) g')) vd PSingleton
      assertEqual "with C present"  (lik LHigh)       kept
      assertEqual "with C dropped"  (lik LNegligible) dropped
      assertBool  "so V5 is not unconditional" (kept /= dropped))

  , ("levelfac/AGREES-WITH-THE-EXACT-LEVEL-TABLE", do
      -- The level-framed value carrier against the level-framed table, on
      -- every shape including the ones where the summarised triple does not
      -- agree.  O(1) per class against 5^k per factor, same answers.
      sequence_
        [ assertEqual (nm ++ " at " ++ show c)
                      (byLevelTable net Map.! c) (byLevelFac net Map.! c)
        | (nm, net) <- [ ("chain " ++ show (q, k, p), chainL q k p)
                       | q <- [Existential, Universal]
                       , k <- [PSingleton, PFew, PSome]
                       , p <- [LLow, LMedium, LHigh] ]
                    ++ [ ("cycle " ++ show p, cycleL p) | p <- allL ]
                    ++ [ ("diamond " ++ show p, diamondL p) | p <- allL ]
                    ++ [ ("edge " ++ show (m, q, nP, nC, p)
                         , snd (oneEdge p nP nC m q))
                       | m  <- [OneToOne, OneToMany, ManyToOne, AnyAny]
                       , q  <- [Existential, Universal]
                       , nP <- [PSingleton, PFew, PSome]
                       , nC <- [PSingleton, PFew]
                       , p  <- [LLow, LMedium, LHigh] ]
        , c <- allClasses net ])

  , ("levelfac/THE-RETRACTION-LAW-HOLDS-ON-SINGLE-VALUED-VALUES", do
      -- rho . iota = id on the family's own image, exhaustively over the
      -- scale.  Single-valued means no open gate: those are the values every
      -- marginalise returns, and the ones the law is claimed for.
      sequence_
        [ assertEqual ("one class at " ++ show p) v
                      (retractAt () (include v :: Tab (Lvl V)))
        | p <- allL, let v = priorOf va PSingleton (lik p) :: LevelFac V ]
      sequence_
        [ assertEqual ("two classes at " ++ show (p, q)) v
                      (retractAt () (include v :: Tab (Lvl V)))
        | p <- allL, q <- allL
        , let v = combine (priorOf va PSingleton (lik p))
                          (priorOf vb PSingleton (lik q)) :: LevelFac V ]
      sequence_
        [ assertEqual ("three classes at " ++ show (p, q, r)) v
                      (retractAt () (include v :: Tab (Lvl V)))
        | p <- allL, q <- allL, r <- allL
        , let v = combineAll [ priorOf va PSingleton (lik p)
                             , priorOf vb PSingleton (lik q)
                             , priorOf vc PSingleton (lik r) ] :: LevelFac V ])

  , ("levelfac/A-COMPLETE-GATE-RETRACTS-TO-THE-LEVEL-IT-DETERMINES", do
      -- iota then rho on a gate whose parents are all known: the table says
      -- exactly one level is admissible for the child, and rho reads it back.
      -- This is the step a Kleene sweep performs, done through the exact
      -- table rather than by the gate evaluator.
      sequence_
        [ assertEqual ("gate at " ++ show (p, q))
                      (readAt v vc PSingleton)
                      (unLev (pcVals (retractAt () (include v :: Tab (Lvl V))) Map.! vc))
        | p <- allL, q <- allL
        , let v = combineAll [ priorOf va PSingleton (lik p)
                             , priorOf vb PSingleton (lik q)
                             , gateFactor [va, vb] vc gate2 ] :: LevelFac V ])

  , ("perclass/AN-EDGE-WHOSE-SHARE-IS-THE-PARENT-POPULATION-CANNOT-SEPARATE-THEM", do
      -- The sufficient condition, exhaustively.  A summarised triple computes
      -- the spread once at the parent's own population; a level-framed edge
      -- recomputes it at that edge's own effective population.  Where the two
      -- populations coincide there is nothing left to differ about.
      sequence_
        [ assertEqual (show (m, q, nP, nC, p) ++ " must agree")
                      (byLevelFac net Map.! b) (byTripleTot net Map.! b)
        | m  <- [OneToOne, OneToMany, ManyToOne, AnyAny]
        , q  <- [Existential, Universal]
        , nP <- [PSingleton, PFew, PSome]
        , nC <- [PSingleton, PFew, PSome]
        , p  <- [LLow, LMedium, LHigh]
        , share m nP nC == nP
        , let (b, net) = oneEdge p nP nC m q ])

  , ("perclass/AND-OTHERWISE-THEY-AGREE-EXACTLY-WHEN-THE-SPREAD-SATURATES", do
      -- The exact condition, which is not the converse of the one above: the
      -- scale is finite, so two different effective populations can shift a
      -- level to the same place.  What decides agreement at an edge is
      -- therefore not whether the two populations are equal but whether the
      -- spread reaches the same level from each of them -- and equalities
      -- between saturated quantities are not evidence of anything else.
      sequence_
        [ assertEqual (show (m, q, nP, nC, p) ++ " agreement")
                      (firesL (share m nP nC) q Positive (lik p)
                         == firesL nP q Positive (lik p))
                      (byTripleTot net Map.! b == byLevelFac net Map.! b)
        | m  <- [OneToOne, OneToMany, ManyToOne, AnyAny]
        , q  <- [Existential, Universal]
        , nP <- [PSingleton, PFew, PSome, PMany]
        , nC <- [PSingleton, PFew, PSome, PMany]
        , p  <- allL
        , let (b, net) = oneEdge p nP nC m q ])

  , ("perclass/AND-A-SINGLE-EDGE-IS-ENOUGH-TO-SEPARATE-THEM", do
      -- Named separately because the difference needs no interaction at all:
      -- one OneToOne edge out of a non-singleton parent already parts them,
      -- the summarised triple applying a whole class's spread to an edge that
      -- asks about one instance.
      let (b, net) = oneEdge LMedium PSome PSingleton OneToOne Existential
      assertEqual "the level table"   (lik LMedium)   (byLevelTable net Map.! b)
      assertEqual "and LevelFac"      (lik LMedium)   (byLevelFac   net Map.! b)
      assertEqual "the summary triple" (lik LVeryHigh) (byTripleTot net Map.! b)
      -- universally it parts the other way
      let (b', net') = oneEdge LMedium PSome PSingleton OneToOne Universal
      assertEqual "universally, the table" (lik LMedium) (byLevelTable net' Map.! b')
      assertEqual "universally, the triple"
                  (lik LNegligible) (byTripleTot net' Map.! b'))

  , ("gateeval/E1-THE-FLOOR-IS-THE-LEAST-VALUE-EVERY-PRIOR-REACHES", do
      -- kleeneValues starts its ascent at evFloor, so evFloor must be below
      -- everything the ascent can reach.  Checked at both shipped evaluators,
      -- over every prior the scale and the population scale admit.
      sequence_
        [ assertBool ("Triple " ++ show (k, p)) (evFloor @(Triple V) <= evPrior k (lik p))
        | k <- [minBound .. maxBound], p <- allL ]
      sequence_
        [ assertBool ("Lev " ++ show (k, p)) (evFloor @(Lev V) <= evPrior k (lik p))
        | k <- [minBound .. maxBound], p <- allL ])

  , ("gateeval/E2-THE-GATE-IS-MONOTONE-IN-ITS-PARENTS", do
      -- The ascent terminates because each step is monotone on a finite
      -- lattice.  One parent is enough to falsify monotonicity, and every
      -- edge shape is covered: if raising the parent ever lowered the child,
      -- kleeneValues would not be computing a least fixpoint.
      sequence_
        [ assertBool (show (m, q, nP, nC, lo, hi)) (child lo <= child hi)
        | m  <- [OneToOne, OneToMany, ManyToOne, AnyAny]
        , q  <- [Existential, Universal]
        , nP <- [PSingleton, PFew, PSome, PMany]
        , nC <- [PSingleton, PFew, PSome, PMany]
        , lo <- allL, hi <- allL, lo <= hi
        , let g = mkGate nC Disjunctive [EdgeSpec m nP q Positive]
              child :: Olik -> Triple V
              child v = evGate g [evPrior nP (lik v)] ])
  ]
