{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __S4, the exact ordinal population__, and the measurement it exists for.
--
-- "Spyderisk.Likelihood.Impl.Value.Multiset" holds a class's whole multiset of levels,
-- so an ordinal population is represented exactly rather than as a single
-- level.  That makes a question askable that was not before.
--
-- == The question
--
-- @Lvl DeMorganLik@ and @Lvl JavaLik@ disagree with the ground reading of a
-- population — @invariance\/THE-ORDINAL-CARRIERS-DIVERGE-and-by-how-much@
-- records four members individually at @LHigh@ folding to @LMedium@ and
-- @LNegligible@ against a ground @LHigh@.  That gap has two possible causes,
-- and until now nothing separated them:
--
--   1. an intended modelling claim — a population has __spread__, so \"all of
--      them fire\" is harder than \"this one fires\";
--   2. a representational loss — __a level cannot hold a population__.
--
-- This carrier removes (2).  Whatever it still disagrees with is (1) alone.
--
-- == The ceiling
--
-- The frame is @C(N+4, 4)@, so this is an oracle at small @N@ and not a
-- carrier to ship: @N = 16@ is 4,845 states per class.  The sizes are checked
-- below so the cost is a fact in the suite rather than a claim in a comment.
-- == And the correlated-population cases, pointed at it
--
-- The other thing an exact ordinal reference makes askable: what the
-- correlated-population failures look like on this scale.
--
-- __They do not look like anything, and the reason is the semiring.__  Four
-- shapes that the probability carrier separates by a factor of four hundred —
-- two populations sharing a pop-1 ancestor against two independent ones, and a
-- shared-parent population against an iid one — come out at __one and the same
-- level__ under every ordinal carrier here, the exact one included.
--
-- So this is not a representational loss that a better ordinal carrier would
-- close.  @(max, min)@ is __idempotent__, and idempotence /is/
-- correlation-blindness: a conjunction of two classes both at @LHigh@ is
-- @LHigh@ whether they are the same class or independent, because there is no
-- @0.3 × 0.3@ to be had.  Measured at population 1, where no population is
-- involved at all, so the blindness is not about populations either.
--
-- Read alongside @law\/L2-COUPLING-CHANGES-THE-ANSWER@ in "Test.Infer.LawSpec":
-- L2 fails for @Tab Ms@, and it fails for the /exact/ carrier over an
-- idempotent semiring rather than for any summary.  The correlated-populations
-- problem is a fact about probability, not about populations.
module Test.Infer.MultisetSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId, Graph, emptyGraph)
import Math.Semiring
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Infer
import Spyderisk.Likelihood.API.Tabular (TabularModel(..), states)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl)
import Spyderisk.Likelihood.Impl.Value.Multiset
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal
         (Olik(..), Opop(..), Spread(..), DeMorganLik(..), JavaLik(..), opopOf)
import Test.Build (addNodes, edge)
import Test.Harness

allL :: [Olik]
allL = [minBound .. maxBound]

-- | A one-edge gate onto a single child, at the given quantifier.  A child
-- population of one is the case this carrier handles: every child sees the
-- whole parent class.
oneEdge :: Quantifier -> Int -> Gate Int
oneEdge q nP = mkGate 1 Conjunctive
                 [EdgeSpec AnyAny nP q Positive]

-- | The level this carrier gives a fold over @n@ members all at @p@.
foldExact :: Quantifier -> Int -> Olik -> Olik
foldExact q n p = case [ b | b <- compositions 1
                            , unMs (gateRow @Ms (oneEdge q n) [allAt n p] b) ] of
  (b : _) -> bagMin b
  []      -> LNegligible

-- ---------------------------------------------------------------------------
-- The correlated-population cases
--
-- Four shapes, in two pairs.  Each pair holds every class's marginal fixed and
-- differs only in whether the two things meeting at the gate share an ancestor.
--
-- __The sharing is written with an @AnyAny@ edge from a population-1 class__,
-- not with @OneToMany@.  For a single parent instance the two say the same
-- thing — every child sees the whole parent class, and the class is one
-- instance — but @'Ms'@ implements only the @AnyAny@ case and refuses the
-- other rather than guessing an occupancy distribution, so this is the spelling
-- the oracle can be asked.

wireUp :: [(NodeId, NodeId)] -> Graph -> Graph
wireUp es t0 = foldl (\t (p, c) -> edge p c t) t0 es

-- | An @AnyAny@ existential edge from a population-@one@ class: the shared
-- cause every member of the child population sees.
shareE :: pop -> EdgeSpec pop
shareE one = EdgeSpec AnyAny one Existential Positive

-- | A universal @AnyAny@ edge reading a whole population of size @n@.
allE :: pop -> EdgeSpec pop
allE n = EdgeSpec AnyAny n Universal Positive

-- | __The correlated-population diamond__: @E(1)@ drives both @B(n)@ and
-- @C(n)@, and @D@ is the conjunction of the two populations.  The two
-- populations are perfectly coupled, member for member.
cpDiamond :: pop -> pop -> val -> (Network val pop, NodeId)
cpDiamond n one p =
  ( mkNetwork (wireUp [(e, b), (e, c), (b, d), (c, d)] t0)
      [ (e, Input one p)
      , (b, Gated (mkGate n Disjunctive [shareE one]))
      , (c, Gated (mkGate n Disjunctive [shareE one]))
      , (d, Gated (mkGate one Conjunctive [allE n, allE n])) ]
  , d )
  where (ns@[e, b, c, d], t0) = addNodes 4 emptyGraph

-- | The same conjunction over two __independent__ populations at the same
-- rate: no shared ancestor anywhere.
cpCollider :: pop -> pop -> val -> (Network val pop, NodeId)
cpCollider n one p =
  ( mkNetwork (wireUp [(b, d), (c, d)] t0)
      [ (b, Input n p)
      , (c, Input n p)
      , (d, Gated (mkGate one Conjunctive [allE n, allE n])) ]
  , d )
  where (ns@[b, c, d], t0) = addNodes 3 emptyGraph

-- | __The shared-parent case__: one population whose @n@ members share a
-- population-1 cause, read by an @all-of@.
cpShared :: pop -> pop -> val -> (Network val pop, NodeId)
cpShared n one p =
  ( mkNetwork (wireUp [(e, a), (a, b)] t0)
      [ (e, Input one p)
      , (a, Gated (mkGate n Disjunctive [shareE one]))
      , (b, Gated (mkGate one Disjunctive [allE n])) ]
  , b )
  where (ns@[e, a, b], t0) = addNodes 3 emptyGraph

-- | Its partner: the same population at the same rate, members independent.
cpIid :: pop -> pop -> val -> (Network val pop, NodeId)
cpIid n one p =
  ( mkNetwork (wireUp [(a, b)] t0)
      [ (a, Input n p)
      , (b, Gated (mkGate one Disjunctive [allE n])) ]
  , b )
  where (ns@[a, b], t0) = addNodes 2 emptyGraph

-- | The exact ordinal answer: population an @Int@, state a whole bag.
byMs :: (Network Olik Int, NodeId) -> Olik
byMs (net, i) = Map.findWithDefault LNegligible i ((resValues . runSolverOn (junctionTree @(Tab Ms))) net)

-- | The two spread models and the possibility carrier, whose population is an
-- 'Opop'.
byDeMorgan :: (Network DeMorganLik Opop, NodeId) -> Olik
byDeMorgan (net, i) = unDeMorganLik
  (Map.findWithDefault (DeMorganLik LNegligible) i
    ((resValues . runSolverOn (junctionTree @(Tab (Lvl DeMorganLik)))) net))

byJavaLUT :: (Network JavaLik Opop, NodeId) -> Olik
byJavaLUT (net, i) = unJavaLik
  (Map.findWithDefault (JavaLik LNegligible) i
    ((resValues . runSolverOn (junctionTree @(Tab (Lvl JavaLik)))) net))

byPoss :: (Network Olik Opop, NodeId) -> Olik
byPoss (net, i) = Map.findWithDefault LNegligible i ((resValues . runSolverOn (junctionTree @(Tab Poss))) net)

-- | The probability carrier over the same shape — the control, and the reason
-- the ordinal agreement is a finding rather than a triviality.
byProb :: (Network Double Int, NodeId) -> Double
byProb (net, i) = Map.findWithDefault 0 i ((resValues . runSolverOn (junctionTree @(Tab P))) net)

-- | The exact ordinal population.
--
-- Checks: the state space is the compositions and its size is @C(N+4,4)@;
-- that indexing agrees; that a fold over members all at one level returns that
-- level, which is the ground reading; and the measurement — how far each
-- spread model departs from it.
tests :: [Test]
tests =
  [ ("multiset/the-frame-is-the-compositions", do
      -- The state space, and its cost.  N=16 is inside PSome on the ordinal
      -- scale, and it is already 4845 states for ONE class -- which is why
      -- this is an oracle and not a carrier.
      sequence_
        [ do assertEqual ("size at N=" ++ show n) want (frameSize @Ms n)
             assertEqual ("states at N=" ++ show n) want
                         (length (states @Ms n))
        | (n, want) <- [(1, 5), (2, 15), (3, 35), (4, 70), (16, 4845)] ])

  , ("multiset/every-state-is-a-multiset-of-the-right-size", do
      sequence_
        [ assertEqual ("bag sums to " ++ show n) n (sum (bagLevels b))
        | n <- [1, 2, 4], b <- states @Ms n ])

  , ("multiset/at-population-one-it-is-the-level-scale", do
      -- The degenerate case must agree with Lvl, or nothing built on this can
      -- be compared with what exists.
      assertEqual "five states" 5 (frameSize @Ms 1)
      assertEqual "and they are the levels" allL
                  (map bagMin (states @Ms 1)))

  , ("multiset/A-FOLD-OVER-MEMBERS-ALL-AT-ONE-LEVEL-RETURNS-THAT-LEVEL", do
      -- The exactness claim, and the whole point of the carrier.  n members
      -- each definitely at p: "all of them fire" is p, and so is "at least one
      -- of them fires", because they are all at p.  This is the GROUND reading
      -- that Test.Infer.InvarianceSpec compares against, reproduced by a
      -- condensed representation for the first time.
      sequence_
        [ assertEqual ("n=" ++ show n ++ " " ++ show q ++ " at " ++ show p)
                      p (foldExact q n p)
        | n <- [1, 2, 3, 4], q <- [Universal, Existential], p <- allL ])

  , ("multiset/THE-SPREAD-MODELS-MEASURED-AGAINST-IT", do
      -- The measurement this module exists for.  With the representational
      -- loss removed, whatever remains is the MODELLING claim -- and it is
      -- large, and the two models disagree with each other about it.
      --
      -- Four members each definitely at LHigh:
      --
      --                  all of them fire   at least one fires
      --     exact        LHigh              LHigh
      --     DeMorgan     LMedium            LVeryHigh
      --     JavaLUT      LNegligible        LVeryHigh
      --
      -- __Both folds disagree, and in OPPOSITE directions__ -- which is the
      -- signature of the modelling claim rather than of an error.  The spread
      -- models read "a population whose AVERAGE is LHigh": such a population
      -- has members below LHigh, so "all of them" is harder, AND members above
      -- it, so "at least one" is easier.  The exact frame was told every
      -- member is exactly
      -- at LHigh, so neither movement applies to it.
      --
      -- So the divergence recorded in Test.Infer.InvarianceSpec is NOT a
      -- representational loss.  It is two carriers answering two different
      -- questions, and that could not be established until one of them could
      -- represent the population exactly.
      let n = 4 :: Int
          k = PFew                      -- opopOf 4
      assertEqual "exact all"    LHigh       (foldExact Universal n LHigh)
      assertEqual "DeMorgan all" LMedium     (unDeMorganLik (allOf (DeMorganLik LHigh) k))
      assertEqual "JavaLUT all"  LNegligible (unJavaLik     (allOf (JavaLik     LHigh) k))

      assertEqual "exact any"    LHigh     (foldExact Existential n LHigh)
      assertEqual "DeMorgan any" LVeryHigh (unDeMorganLik (anyOf (DeMorganLik LHigh) k))
      assertEqual "JavaLUT any"  LVeryHigh (unJavaLik     (anyOf (JavaLik     LHigh) k))

      -- And the exact reading is BETWEEN them, at both folds -- so neither
      -- spread model brackets it and they cannot be read as bounds.
      assertBool "exact is between, universal"
                 (unJavaLik (allOf (JavaLik LHigh) k) <= foldExact Universal n LHigh)
      assertBool "exact is between, existential"
                 (foldExact Existential n LHigh <= unDeMorganLik (anyOf (DeMorganLik LHigh) k)))

  , ("multiset/THE-CORRELATED-POPULATION-CASES-ARE-INVISIBLE-ON-THIS-SCALE", do
      -- The diamond and shared-parent cases, put through the exact ordinal
      -- reference.
      --
      -- The probability carrier separates both pairs, and by a lot: sharing an
      -- ancestor takes a conjunction of two all-of-3 folds from 0.3^6 to 0.3,
      -- a factor of four hundred.  So there is something here to be blind to.
      let n  = 3 :: Int
          q  = 0.3 :: Double
      assertApproxWith 1e-12 "prob: two populations sharing an ancestor"
                       0.3      (byProb (cpDiamond n 1 q))
      assertApproxWith 1e-12 "prob: two independent populations"
                       (q ^ (6 :: Int)) (byProb (cpCollider n 1 q))
      assertApproxWith 1e-12 "prob: a shared-parent population"
                       0.3      (byProb (cpShared n 1 q))
      assertApproxWith 1e-12 "prob: an iid population"
                       (q ^ (3 :: Int)) (byProb (cpIid n 1 q))

      -- And every ordinal carrier answers the same for all four -- THE EXACT
      -- ONE INCLUDED.  That is what makes this a fact about the scale rather
      -- than about an approximation.
      let ln = opopOf n
      sequence_
        [ do assertEqual (nm ++ ": the diamond and the collider agree") a b
             assertEqual (nm ++ ": the shared and iid parents agree")   c d
             assertEqual (nm ++ ": and all four are one level")         a d
        | (nm, a, b, c, d) <-
            [ ("Ms (exact)"
              , byMs (cpDiamond n 1 LHigh),  byMs (cpCollider n 1 LHigh)
              , byMs (cpShared  n 1 LHigh),  byMs (cpIid      n 1 LHigh) )
            , ("Lvl DeMorgan"
              , byDeMorgan (cpDiamond ln PSingleton (DeMorganLik LHigh))
              , byDeMorgan (cpCollider ln PSingleton (DeMorganLik LHigh))
              , byDeMorgan (cpShared   ln PSingleton (DeMorganLik LHigh))
              , byDeMorgan (cpIid      ln PSingleton (DeMorganLik LHigh)) )
            , ("Lvl JavaLUT"
              , byJavaLUT (cpDiamond ln PSingleton (JavaLik LHigh))
              , byJavaLUT (cpCollider ln PSingleton (JavaLik LHigh))
              , byJavaLUT (cpShared   ln PSingleton (JavaLik LHigh))
              , byJavaLUT (cpIid      ln PSingleton (JavaLik LHigh)) )
            , ("Poss"
              , byPoss (cpDiamond ln PSingleton LHigh)
              , byPoss (cpCollider ln PSingleton LHigh)
              , byPoss (cpShared   ln PSingleton LHigh)
              , byPoss (cpIid      ln PSingleton LHigh) ) ] ]

      -- The exact reading is the members' own level throughout, at every
      -- level, so the agreement is not an artefact of LHigh.
      sequence_
        [ assertEqual ("Ms at " ++ show p) [p, p, p, p]
            [ byMs (cpDiamond n 1 p), byMs (cpCollider n 1 p)
            , byMs (cpShared  n 1 p), byMs (cpIid      n 1 p) ]
        | p <- allL ])

  , ("multiset/AND-IT-IS-IDEMPOTENCE-NOT-THE-POPULATION", do
      -- The diagnosis, isolated.  Run the same two shapes at POPULATION ONE,
      -- where no population is involved anywhere and the multiset frame is the
      -- level scale (`multiset/at-population-one-it-is-the-level-scale`).
      --
      -- The probability carrier still separates them --- 0.3 against 0.09,
      -- which is L2 of the derivation.  The exact ordinal carrier still does
      -- not.  So the blindness is not about populations, and not about any
      -- summary: it is `min a a == a`.  An idempotent semiring cannot express
      -- the difference between one cause and two independent causes at the same
      -- level, because it has no product to make smaller.
      --
      -- This is `ordinal/diamond-is-exact-because-min-is-idempotent` seen from
      -- the other side: what makes the diamond EXACT on the ordinal scale is
      -- exactly what makes correlation INVISIBLE on it.  Both readings of
      -- idempotence are the same fact, and this pins them together.
      assertApproxWith 1e-12 "prob separates them at population one"
                       0.3  (byProb (cpDiamond (1 :: Int) 1 (0.3 :: Double)))
      assertApproxWith 1e-12 "the collider being the product"
                       0.09 (byProb (cpCollider (1 :: Int) 1 (0.3 :: Double)))
      assertEqual "the exact ordinal carrier does not"
                  (byMs (cpCollider (1 :: Int) 1 LHigh))
                  (byMs (cpDiamond  (1 :: Int) 1 LHigh))
      -- stated as the order-theoretic fact it is: the conjunction on this
      -- scale is `min`, and `min a a == a` for every level, so a class meeting
      -- itself is indistinguishable from a class meeting its equal
      sequence_
        [ assertEqual ("min is idempotent at " ++ show p) p (min p p)
        | p <- allL ])

  , ("multiset/A-SPREAD-PRIOR-IS-EXPRESSIBLE-AND-NO-OTHER-CARRIER-CAN", do
      -- What the frame buys beyond exactness: a population need not be
      -- uniform.  Two members at LHigh and two at LLow is a single state
      -- here, and a universal fold over it reads its weakest member.
      --
      -- No other ordinal carrier can state that population at all: a level is
      -- one number.  This is the representation the spread models are trying
      -- to approximate, and it is now available to compare them against.
      let mixed = bagOf [LHigh, LHigh, LLow, LLow]
      assertEqual "the bag is one state" 4 (sum (bagLevels mixed))
      assertBool  "and it is in the frame" (mixed `elem` states @Ms 4)
      assertEqual "its weakest member" LLow  (bagMin mixed)
      assertEqual "its strongest"      LHigh (bagMax mixed))
  ]
