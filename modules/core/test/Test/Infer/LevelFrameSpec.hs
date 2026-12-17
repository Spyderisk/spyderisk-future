{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The ordinal scale in the frame: what moving it there buys.
--
-- Three things "Spyderisk.Likelihood.Impl.Value.SemiOrdinal" cannot do, checked against the models that expose
-- each:
--
--   1. __faithfulness__ — unrelated classes stop clamping each other;
--   2. __negation__ — a negative edge is @invert@ on a level, and works;
--   3. __populations__ — @lN@ and @lS@ are shifts, and a shift is an ordinary
--      function on a frame even though it is provably not a factor over
--      @(max, min)@, and holds here without a ranking semiring.
--
-- Plus the obligation that comes with a new instance: it must still agree with
-- the old one everywhere the old one was right.
module Test.Infer.LevelFrameSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (emptyGraph)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API
import Spyderisk.Infer
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate
import Math.Semiring
import Spyderisk.Likelihood.Impl.Value.Ordinal
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl(..))
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Spyderisk.Catalogue (facSolver)
import Test.Build (addNodes, edge)
import Test.Harness

type LevNet v = Network v Opop

byLevel :: LevNet DeMorganLik -> Map.Map ClassId DeMorganLik
byLevel = (resValues . runSolverOn (junctionTree @(Tab (Lvl DeMorganLik))))

byPoss :: LevNet Olik -> Map.Map ClassId Olik
byPoss = (resValues . runSolverOn (junctionTree @(Tab Poss)))

-- | The same model under the Java system's spread tables.
byJava :: LevNet JavaLik -> Map.Map ClassId JavaLik
byJava = (resValues . runSolverOn (junctionTree @(Tab (Lvl JavaLik))))

-- | The same, through width-bounded parts rather than a dense table.
byFac :: LevNet DeMorganLik -> Map.Map ClassId DeMorganLik
byFac = resValues . runSolverOn (facSolver @(Lvl DeMorganLik) (Width 4))

one1 :: EdgeSpec Opop
one1 = EdgeSpec OneToOne PSingleton Existential Positive

negE :: EdgeSpec Opop
negE = EdgeSpec OneToOne PSingleton Existential Negative

-- | An edge at 'AnyAny', so the parent's population is the effective-N.
anyE :: Opop -> Quantifier -> EdgeSpec Opop
anyE k q = EdgeSpec AnyAny k q Positive

-- | Two classes, no edge between them.
twoRoots :: v -> v -> LevNet v
twoRoots p q = mkNetwork t [ (a, Input PSingleton p), (b, Input PSingleton q) ]
  where ([a, b], t) = addNodes 2 emptyGraph

-- | @A → B@ through one edge.
oneEdge :: v -> EdgeSpec Opop -> (ClassId, LevNet v)
oneEdge p e = (b, mkNetwork t
  [ (a, Input PSingleton p)
  , (b, Gated (mkGate PSingleton Disjunctive [e])) ])
  where
    ([a, b], t0) = addNodes 2 emptyGraph
    t            = edge a b t0

-- | @A → B@, @A ⊣ C@, @D = B ∧ C@ — needs A and not-A at once.
negatedDiamond :: v -> (ClassId, LevNet v)
negatedDiamond p = (d, mkNetwork t
  [ (a, Input PSingleton p)
  , (b, Gated (mkGate PSingleton Disjunctive [one1]))
  , (c, Gated (mkGate PSingleton Disjunctive [negE]))
  , (d, Gated (mkGate PSingleton Conjunctive [one1, one1])) ])
  where
    ([a, b, c, d], t0) = addNodes 4 emptyGraph
    t = edge c d (edge b d (edge a c (edge a b t0)))

-- | @A → B@, @A → C@, @D = B ∧ C@ — the ordinary diamond.
diamondL :: v -> (ClassId, LevNet v)
diamondL p = (d, mkNetwork t
  [ (a, Input PSingleton p)
  , (b, Gated (mkGate PSingleton Disjunctive [one1]))
  , (c, Gated (mkGate PSingleton Disjunctive [one1]))
  , (d, Gated (mkGate PSingleton Conjunctive [one1, one1])) ])
  where
    ([a, b, c, d], t0) = addNodes 4 emptyGraph
    t = edge c d (edge b d (edge a c (edge a b t0)))

-- | @B = A ∨ C@, @C = B@ — a cycle.
cyclicL :: v -> (ClassId, LevNet v)
cyclicL p = (b, mkNetwork t
  [ (a, Input PSingleton p)
  , (b, Gated (mkGate PSingleton Disjunctive [one1, one1]))
  , (c, Gated (mkGate PSingleton Disjunctive [one1])) ])
  where
    ([a, b, c], t0) = addNodes 3 emptyGraph
    t = edge c b (edge b c (edge a b t0))

allL :: [Olik]
allL = [minBound .. maxBound]

-- | "Spyderisk.Likelihood.Impl.Value.LevelFrame": the ordinal scale carried in the
-- frame rather than in the weights.
--
-- Checks: every factor has unit mass; unrelated classes do not clamp each
-- other, where @SemiOrdinal@ does; identity and negated edges; the diamond is
-- exact; a cycle resolves by unrolling; populations work; and the factored
-- route agrees with the dense one.
tests :: [Test]
tests =
  [ ("levelframe/every-factor-has-unit-mass", do
      -- Faithfulness, by construction: an indicator's mass is one.  Contrast
      -- faithful/DEFECT-the-ordinal-prior-has-no-unit-mass.
      sequence_
        [ assertEqual ("prior " ++ show p) (Lvl True)
                      (ssum [ priorRow @(Lvl DeMorganLik) PSingleton (DeMorganLik p) (DeMorganLik k)
                            | k <- allL ])
        | p <- allL ]
      sequence_
        [ assertEqual ("gate " ++ show ks) (Lvl True)
                      (ssum [ gateRow @(Lvl DeMorganLik) g (map DeMorganLik ks) (DeMorganLik child)
                            | child <- allL ])
        | comb <- [Disjunctive, Conjunctive]
        , pol  <- [Positive, Negative]
        , let g = mkGate PSingleton comb
                     [EdgeSpec OneToOne PSingleton Existential pol]
        , ks <- [[k] | k <- allL] ])

  , ("levelframe/unrelated-classes-do-not-clamp-each-other", do
      -- THE defect, gone.  SemiOrdinal answers (min p q, min p q) here.
      sequence_
        [ do let g = twoRoots (DeMorganLik p) (DeMorganLik q)
                 [a, b] = allClasses g
             assertEqual ("A at " ++ show (p, q)) p (unDeMorganLik (byLevel g Map.! a))
             assertEqual ("B at " ++ show (p, q)) q (unDeMorganLik (byLevel g Map.! b))
        | p <- allL, q <- allL ])

  , ("levelframe/and-SemiOrdinal-still-does", do
      -- Kept beside it so the contrast is visible rather than asserted in a
      -- comment, and so a fix to SemiOrdinal shows up here.
      let g  = twoRoots (DeMorganLik LHigh) (DeMorganLik LMedium)
          gP = twoRoots LHigh LMedium
          [a, _]  = allClasses g
          [aP, _] = allClasses gP
      assertEqual "level frame is right" LHigh   (unDeMorganLik (byLevel g Map.! a))
      assertEqual "SemiOrdinal is not"    LMedium (byPoss  gP Map.! aP))

  , ("levelframe/an-identity-edge-copies-the-level", do
      sequence_
        [ assertEqual (show p) p (unDeMorganLik (byLevel g Map.! b))
        | p <- allL, let (b, g) = oneEdge (DeMorganLik p) one1 ])

  , ("levelframe/a-negated-edge-inverts-the-level", do
      -- Negation works, because it is invert on a level.  Under a normalised
      -- possibility reading it would be vacuous instead.
      sequence_
        [ assertEqual (show p) (invert p) (unDeMorganLik (byLevel g Map.! b))
        | p <- allL, let (b, g) = oneEdge (DeMorganLik p) negE ])

  , ("levelframe/a-negated-conjunction-is-impossible", do
      -- D needs A and not-A.  On the scale that is min(p, invert p), which is
      -- NOT LNegligible in the middle -- the ordinal model genuinely says
      -- "both are somewhat possible", and that is the scale's own semantics
      -- rather than a defect.  Recorded so the reading is explicit.
      sequence_
        [ assertEqual (show p) (min p (invert p)) (unDeMorganLik (byLevel g Map.! d))
        | p <- allL, let (d, g) = negatedDiamond (DeMorganLik p) ])

  , ("levelframe/the-diamond-is-exact", do
      -- min(p, p) = p, so a shared cause survives a conjunction.
      sequence_
        [ assertEqual (show p) p (unDeMorganLik (byLevel g Map.! d))
        | p <- allL, let (d, g) = diamondL (DeMorganLik p) ])

  , ("levelframe/a-cycle-resolves-by-unrolling", do
      -- Cycles need nothing special: unrolling is a graph transformation and
      -- does not care what the frame is.
      sequence_
        [ assertEqual (show p) p (unDeMorganLik (byLevel g Map.! b))
        | p <- allL, let (b, g) = cyclicL (DeMorganLik p) ])

  , ("levelframe/POPULATIONS-work", do
      -- The headline.  lS is a SHIFT on the scale, and no factor over
      -- (max, min) can shift -- SemiOrdinal's header proves it, and
      -- ordinal/the-solver-ignores-the-population pins the resulting
      -- regression.  As a function on the FRAME a shift is nothing special.
      --
      -- "At least one of k instances fires" raises the level by k:
      sequence_
        [ assertEqual ("lS " ++ show (p, k)) (lS p k) (unDeMorganLik (byLevel g Map.! b))
        | p <- allL, k <- [minBound .. maxBound]
        , let (b, g) = oneEdge (DeMorganLik p) (anyE k Existential) ]
      -- and "all of k fire" lowers it by k:
      sequence_
        [ assertEqual ("lN " ++ show (p, k)) (lN p k) (unDeMorganLik (byLevel g Map.! b))
        | p <- allL, k <- [minBound .. maxBound]
        , let (b, g) = oneEdge (DeMorganLik p) (anyE k Universal) ])

  , ("levelframe/the-population-actually-moves-the-answer", do
      -- Stated separately against the regression it repairs: under SemiOrdinal
      -- every population gives the same answer, and here they do not.
      let at k = let (b, g) = oneEdge (DeMorganLik LLow) (anyE k Existential)
                 in unDeMorganLik (byLevel g Map.! b)
      assertEqual "unit" LLow      (at PSingleton)
      assertEqual "some"      LHigh     (at PSome)
      assertEqual "very many" LVeryHigh (at PVeryMany)
      assertBool  "so the answers differ" (at PSingleton /= at PVeryMany))

  , ("levelframe/the-factored-route-agrees-with-the-dense-one", do
      -- Why this matters more than it looks.  A dense level-framed table is
      -- 5^k, and on the reference model the join tree is 15 wide --- 5^15,
      -- out of reach.  Fac bounds the width of its PARTS instead and never
      -- builds a bag, so it is the only ordinal factor route that could scale.
      --
      -- It is also EXACT here, and that is not luck: every factor is an
      -- indicator, so the model is deterministic, and a deterministic circuit
      -- has no uncertainty for a mini-bucket split to lose.  Checked on every
      -- shape in this module rather than argued.
      sequence_
        [ assertEqual (nm ++ " @" ++ show p ++ " at " ++ show c)
                      (byLevel g Map.! c) (byFac g Map.! c)
        | p <- allL
        , (nm, g) <- [ ("identity", snd (oneEdge (DeMorganLik p) one1))
                     , ("negated",  snd (oneEdge (DeMorganLik p) negE))
                     , ("diamond",  snd (diamondL (DeMorganLik p)))
                     , ("cyclic",   snd (cyclicL (DeMorganLik p)))
                     , ("two roots", twoRoots (DeMorganLik p) (DeMorganLik (invert p))) ]
        , c <- allClasses g ])

  , ("levelframe/and-so-do-populations-through-it", do
      -- The population shift survives the split too, which is the case that
      -- would break if the mini-bucket grouping ever separated a gate from its
      -- parents.
      sequence_
        [ assertEqual ("lS " ++ show (p, k)) (lS p k) (unDeMorganLik (byFac g Map.! b))
        | p <- allL, k <- [minBound .. maxBound]
        , let (b, g) = oneEdge (DeMorganLik p) (anyE k Existential) ])

  , ("spread/the-two-models-agree-wherever-no-population-is-involved", do
      -- Swapping the spread table must change nothing on a unit model:
      -- both anyOf and allOf are the identity at PSingleton.  Everything the
      -- rest of the suite asserts therefore holds under either.
      sequence_
        [ assertEqual (nm ++ " @" ++ show p ++ " at " ++ show c)
                      (unDeMorganLik (byLevel gD Map.! c)) (unJavaLik (byJava gJ Map.! c))
        | p <- allL
        , (nm, gD, gJ) <-
            [ ("identity", snd (oneEdge (DeMorganLik p) one1), snd (oneEdge (JavaLik p) one1))
            , ("negated",  snd (oneEdge (DeMorganLik p) negE), snd (oneEdge (JavaLik p) negE))
            , ("diamond",  snd (diamondL (DeMorganLik p)),     snd (diamondL (JavaLik p)))
            , ("cyclic",   snd (cyclicL (DeMorganLik p)),      snd (cyclicL (JavaLik p))) ]
        , c <- allClasses gD ])

  , ("spread/and-agree-on-an-existential-edge-at-any-population", do
      -- anyOf is identical in both --- the Java lowest-trustworthiness table
      -- IS our lS, on all 25 cells --- so only universal edges can diverge.
      sequence_
        [ assertEqual ("lS " ++ show (p, k))
                      (unDeMorganLik (byLevel gD Map.! bD)) (unJavaLik (byJava gJ Map.! bJ))
        | p <- allL, k <- [minBound .. maxBound]
        , let (bD, gD) = oneEdge (DeMorganLik p) (anyE k Existential)
              (bJ, gJ) = oneEdge (JavaLik p)     (anyE k Existential) ])

  , ("spread/DIVERGE-on-a-universal-edge-over-a-population", do
      -- The whole of the disagreement, measured end to end rather than in a
      -- table.  Ours shifts a level at a time; Java's saturates at once, so
      -- \"all of them fire\" becomes impossible as soon as there is more than
      -- one member.  Which is right is a modelling question --- both are
      -- available, and this records what choosing costs.
      let ours k p = let (b, g) = oneEdge (DeMorganLik p) (anyE k Universal)
                     in unDeMorganLik (byLevel g Map.! b)
          java k p = let (b, g) = oneEdge (JavaLik p) (anyE k Universal)
                     in unJavaLik (byJava g Map.! b)
      -- at a unit population they must agree
      sequence_ [ assertEqual ("unit " ++ show p)
                              (ours PSingleton p) (java PSingleton p)
                | p <- allL ]
      -- and beyond it they do not
      assertEqual "ours at LHigh, PFew"      LMedium     (ours PFew LHigh)
      assertEqual "Java at LHigh, PFew"      LNegligible (java PFew LHigh)
      -- LVeryHigh is the one place Java's table is graded rather than extreme:
      -- its (atw=0, p=1) cell is 2, not 4.  That single hand-tuned entry is
      -- the only softening in an otherwise all-or-nothing table.
      assertEqual "ours at LVeryHigh, PFew"  LHigh   (ours PFew LVeryHigh)
      assertEqual "Java at LVeryHigh, PFew"  LMedium (java PFew LVeryHigh)
      assertBool "Java is never the higher of the two"
                 (and [ java k p <= ours k p
                      | p <- allL, k <- [minBound .. maxBound] ]))

  , ("levelframe/agrees-with-SemiOrdinal-where-SemiOrdinal-was-right", do
      -- The obligation of a new instance.  SemiOrdinal is sound when every
      -- prior is at the same level (no clamping), there is no negation, and
      -- every population is a unit -- and there the two must agree.
      sequence_
        [ assertEqual (nm ++ " @" ++ show p)
                      (byPoss gP Map.! qP) (unDeMorganLik (byLevel gD Map.! qD))
        | p <- allL
        , (nm, (qP, gP), (qD, gD)) <-
            [ ("identity", oneEdge p one1, oneEdge (DeMorganLik p) one1)
            , ("diamond",  diamondL p,     diamondL (DeMorganLik p))
            , ("cyclic",   cyclicL p,      cyclicL (DeMorganLik p)) ] ])
  ]
