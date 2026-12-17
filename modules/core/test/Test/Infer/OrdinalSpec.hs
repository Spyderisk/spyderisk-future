{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The ordinal instance's gate: what the ordinal scale actually computes.
--
-- The scale's own algebra is checked in "Test.Infer.SemiringSpec"; here the
-- subject is 'gateGrade' — the graded row that carries the population
-- semantics — and the claim that at 'PSingleton' it degenerates exactly to the
-- crisp indicator the probability instance uses.
--
-- That claim is what makes the ordinal and numeric instances comparable at
-- all: they must agree on population-1 models and may differ only where a
-- population is present.
module Test.Infer.OrdinalSpec (tests) where

import Math.Graph (emptyGraph)
import qualified Data.Map.Strict as Map

import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal
import Spyderisk.Likelihood.Impl.Value.SemiProb (gateOut)
import Test.Build (addNodes, edge)
import Test.Harness

allOlik :: [Olik]
allOlik = [minBound .. maxBound]

allOpop :: [Opop]
allOpop = [minBound .. maxBound]

-- | An edge at 'AnyAny', so the parent population is the effective-N directly.
ep, up :: Opop -> EdgeSpec Opop
ep k = EdgeSpec AnyAny k Existential Positive
up k = EdgeSpec AnyAny k Universal   Positive

one1 :: EdgeSpec Opop
one1 = EdgeSpec OneToOne PSingleton Existential Positive

orG, andG :: [EdgeSpec Opop] -> NodeSpec Olik Opop
orG  es = Gated (mkGate PSingleton Disjunctive es)
andG es = Gated (mkGate PSingleton Conjunctive es)

-- | Read one class out of a whole solve, over the exact ordinal carrier.
run :: Network Olik Opop -> ClassId -> Olik
run g a = (resValues . runSolverOn (junctionTree @(Tab Poss))) g Map.! a

-- | @A → B@, with the given edge.
oneEdge :: Olik -> EdgeSpec Opop -> (ClassId, Network Olik Opop)
oneEdge p e = (b, mkNetwork t [ (a, Input PSingleton p), (b, Gated (mkGate PSingleton Disjunctive [e])) ])
  where
    ([a, b], t0) = addNodes 2 emptyGraph
    t            = edge a b t0

-- | What the ordinal gate of "Spyderisk.Likelihood.Impl.Value.Ordinal" computes.
--
-- Checks: the gate is crisp at population one; a universal edge attenuates and
-- an existential edge amplifies with the population; the population shift is
-- provably neither a @max@ nor a @min@ against a constant; monotonicity in the
-- prior; conjunction is @min@ and disjunction is @max@; and the diamond is
-- exact because @min@ is idempotent.
tests :: [Test]
tests =
  [ ("ordinal/gate-grade-is-crisp-at-population-one", do
      -- gateGrade is a function of the parents' likelihoods, and not what
      -- gateRow uses (see the SemiOrdinal header: the population arithmetic is
      -- a shift, and shifts are not max/min operations).  It is the
      -- specification a ranking-semiring carrier must reproduce, and this test
      -- pins the one place it and the crisp indicator must agree: crisp inputs
      -- at population one.
      let check comb pol1 pol2 =
            let g = mkGate PSingleton comb
                      [ EdgeSpec OneToOne PSingleton Existential pol1
                      , EdgeSpec OneToOne PSingleton Existential pol2 ]
            in  sequence_
                  [ assertEqual (show (comb, pol1, pol2, bs))
                                (if gateOut g bs then LVeryHigh else LNegligible)
                                (unDeMorganLik (gateGrade g (map DeMorganLik vs)))
                  | bs <- [ [x, y] | x <- [False, True], y <- [False, True] ]
                  , let vs = [ if b then lOne else lZero | b <- bs ] ]
      sequence_
        [ check comb p1 p2
        | comb <- [Disjunctive, Conjunctive]
        , p1   <- [Positive, Negative]
        , p2   <- [Positive, Negative] ])

  , ("ordinal/a-universal-edge-attenuates-with-the-population", do
      -- "All of many instances fire" is less possible than "all of one does",
      -- even when the class itself is certain.
      assertEqual "unit"   LVeryHigh   (grade (up PSingleton) lOne)
      assertEqual "few"         LHigh       (grade (up PFew)       lOne)
      assertEqual "some"        LMedium     (grade (up PSome)      lOne)
      assertEqual "many"        LLow        (grade (up PMany)      lOne)
      assertEqual "very many"   LNegligible (grade (up PVeryMany)  lOne))

  , ("ordinal/an-existential-edge-does-not-attenuate-a-certain-parent", do
      -- "At least one of k fires" is the de Morgan dual, so a certain parent
      -- stays certain however many instances there are.
      sequence_ [ assertEqual (show k) LVeryHigh (grade (ep k) lOne)
                | k <- allOpop ])

  , ("ordinal/an-existential-edge-amplifies-an-uncertain-parent", do
      -- The other side of the same duality: more instances make "at least one"
      -- more possible.
      assertEqual "low, unit" LLow      (grade (ep PSingleton) LLow)
      assertEqual "low, some"      LHigh     (grade (ep PSome)      LLow)
      assertEqual "low, very many" LVeryHigh (grade (ep PVeryMany)  LLow))

  , ("ordinal/the-population-shift-is-not-a-max-min-operation", do
      -- The theorem in the SemiOrdinal header, as a test.  lS at PSome raises
      -- LNegligible to LMedium and LLow to LHigh: a shift of two levels.  No
      -- factor over (max, min) can do that, because combining with a constant
      -- c gives min(p, c) -- which never raises -- and joining gives max(p, c)
      -- -- which cannot leave two inputs two levels apart after raising the
      -- lower one.  This is why the population semantics is deferred to a
      -- ranking-semiring carrier rather than folded into gateRow.
      let f p = grade (ep PSome) p
      assertEqual "negligible" LMedium (f LNegligible)
      assertEqual "low"        LHigh   (f LLow)
      assertBool "no constant c has min(p,c) doing this"
                 (and [ f LNegligible /= min LNegligible c
                        || f LLow /= min LLow c
                      | c <- allOlik ])
      assertBool "no constant c has max(p,c) doing this"
                 (and [ f LNegligible /= max LNegligible c
                        || f LLow /= max LLow c
                      | c <- allOlik ]))

  , ("ordinal/the-solver-ignores-the-population", do
      -- gateRow is the crisp indicator, so two models differing only in
      -- their populations give the same answer.  Carrying the population in
      -- the frame instead is "Spyderisk.Likelihood.Impl.Value.LevelFrame".
      let at k = let (b, g) = oneEdge LLow (ep k) in run g b
      sequence_ [ assertEqual (show k) LLow (at k) | k <- allOpop ])

  , ("ordinal/monotone-in-the-prior", do
      -- What a fixpoint solver needs: a higher cause never gives a lower
      -- effect.  Checked over the whole scale on a single edge.
      let at p = let (b, g) = oneEdge p one1 in run g b
      assertBool "monotone"
        (and [ at p <= at q | p <- allOlik, q <- allOlik, p <= q ]))

  , ("ordinal/identity-edge-copies-the-prior", do
      sequence_ [ assertEqual (show p) p (let (b, g) = oneEdge p one1 in run g b)
                | p <- allOlik ])

  , ("ordinal/conjunction-is-min-and-disjunction-is-max", do
      -- The (max, min) semiring, visible end to end rather than in the
      -- semiring alone.
      let mk comb =
            let ([a, b, c], t0) = addNodes 3 emptyGraph
                t = edge b c (edge a c t0)
            in  (c, mkNetwork t
                      [ (a, Input PSingleton LLow), (b, Input PSingleton LHigh)
                      , (c, comb [one1, one1]) ])
      let (cAnd, gAnd) = mk andG
          (cOr,  gOr)  = mk orG
      assertEqual "and = min" LLow  (run gAnd cAnd)
      assertEqual "or  = max" LHigh (run gOr  cOr))

  , ("ordinal/diamond-is-exact-because-min-is-idempotent", do
      -- A shared cause reaching a conjunction: min(p, p) = p, so the ordinal
      -- instance gets the diamond right for free, where (+, x) needs the joint.
      let ([a, b, c, d], t0) = addNodes 4 emptyGraph
          t = edge c d (edge b d (edge a c (edge a b t0)))
          g = mkNetwork t
                [ (a, Input PSingleton LMedium), (b, orG [one1]), (c, orG [one1])
                , (d, andG [one1, one1]) ]
      assertEqual "P(D)" LMedium (run g d))
  ]
  where
    -- one edge's contribution, at the given parent likelihood
    grade e p = unDeMorganLik (gateGrade (mkGate PSingleton Disjunctive [e]) [DeMorganLik p])
