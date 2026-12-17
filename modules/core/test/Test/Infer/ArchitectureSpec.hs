{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The two architectures, against each other.
--
-- @
--   belief   kleeneFlat   per-class marginals, iterated to a fixpoint
--                         needs Lattice; no treewidth; no joint
--   factor   solveLeast   unroll, then the junction tree
--                         needs ValuationAlgebra; exact; keeps the joint
-- @
--
-- The first is the old Spyderisk's algorithm.  The question these tests settle
-- is when the two agree — because the belief route carries no joint at all,
-- and yet the diamond needs one.
--
-- __The answer is the threshold decomposition.__  Over a /totally ordered/
-- idempotent semiring such as @(max, min)@, a belief \"X holds at level v\"
-- decomposes into one Boolean question per level, because
--
-- @
--   min a b ≥ t   ⟺   a ≥ t  and  b ≥ t
--   max a b ≥ t   ⟺   a ≥ t  or   b ≥ t
-- @
--
-- so @min@ and @max@ /are/ conjunction and disjunction under thresholding.  At
-- each threshold the model is a deterministic Boolean circuit over the
-- exogenous inputs — and a deterministic circuit has no uncertainty to
-- correlate, so evaluating it factor by factor is evaluating it exactly.
-- Hence:
--
-- > monotone model + totally ordered idempotent semiring
-- >     ⟹ per-class beliefs lose nothing
--
-- That is why the old system's diamond comes out right without a joint, and it
-- is a theorem rather than an accident.
--
-- __Monotonicity is not optional__, and it fails for /two independent
-- reasons/ — which is worth separating, because only one of them is about
-- correlation.
--
-- [the floor]
--     'Spyderisk.Infer.kleeneFlat' starts every class at \"does not
--     fire\", which for @Poss@ is the table @(LVeryHigh, LNegligible)@, and
--     ascends by pointwise @max@.  So the /False/ component is pinned at
--     @LVeryHigh@ forever.  Under a monotone model nothing ever reads it — a
--     positive edge reads the True component — so the pinning is free.  A
--     __negated__ edge reads exactly that component, and gets @LVeryHigh@
--     whatever the model says.  Measured below: @C = ¬A@ comes back
--     @LVeryHigh@ at every prior, including where @A@ is certain.
--
-- [the missing joint]
--     Even with a correct floor, @B = A@ and @C = ¬A@ are perfectly
--     /anti/-correlated, and two per-class marginals cannot say so.  The
--     belief route would compute @min(p, invert p)@ where the truth is @⊥@.
--
-- The first defect dominates and hides the second, but both are present and
-- both are consequences of monotonicity failing.  The reference model has six
-- negated edges — none inside a cycle, but all in the acyclic part, which the
-- belief route still traverses.  So @kleeneFlat@'s answer on the real model is
-- not trustworthy, and its monotonicity precondition is not a formality.
module Test.Infer.ArchitectureSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (emptyGraph)
import Math.LocalComputation.Algorithm.Condense
import Math.LocalComputation.Algorithm.Kleene (sweepCount)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API
import Spyderisk.Infer
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Test.Build (addNodes, edge)
import Test.Harness
import Test.Infer.Models

-- | Re-type a probability model onto the ordinal scale at a fixed prior.
asOrdinal :: Olik -> Prob -> Network Olik Opop
asOrdinal prior net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input _ _ -> Input PSingleton prior
          Gated g   -> Gated (mapGatePop (const PSingleton) g))
  | c <- allClasses net ]

byBelief :: Network Olik Opop -> Map.Map ClassId Olik
byBelief g = mustConverge ((runSolverOn (kleeneFlat @(Tab Poss) 200)) g)

byFactor :: Network Olik Opop -> Map.Map ClassId Olik
byFactor = (resValues . runSolverOn (junctionTree @(Tab Poss)))

-- | The belief route with condensation: same fixpoint, one component at a time.
byComponent :: Network Olik Opop -> Map.Map ClassId Olik
byComponent g = mustConverge ((runSolverOn (kleeneCondensed @(Tab Poss) 200)) g)

-- | @A → B@, @A ⊣ C@ (negated), @D = B ∧ C@.  The one shape on which the two
-- architectures must differ.
negated :: Olik -> ([ClassId], Network Olik Opop)
negated p = (ns, mkNetwork t
  [ (a, Input PSingleton p)
  , (b, Gated (mkGate PSingleton Disjunctive [pos]))
  , (c, Gated (mkGate PSingleton Disjunctive [neg]))
  , (d, Gated (mkGate PSingleton Conjunctive [pos, pos])) ])
  where
    (ns@[a, b, c, d], t0) = addNodes 4 emptyGraph
    t   = edge c d (edge b d (edge a c (edge a b t0)))
    pos = EdgeSpec OneToOne PSingleton Existential Positive
    neg = EdgeSpec OneToOne PSingleton Existential Negative

-- | Two classes with no edge between them at all.
twoRoots :: Olik -> Olik -> Network Olik Opop
twoRoots p q = mkNetwork t [ (a, Input PSingleton p), (b, Input PSingleton q) ]
  where ([a, b], t) = addNodes 2 emptyGraph

-- | Every monotone model in the suite, ordinal, at three priors.
--
-- __Note the uniform prior.__  'asOrdinal' gives every input the same level,
-- and that is load-bearing: see
-- @architecture\/DEFECT-the-ordinal-prior-contaminates-the-joint@.  With
-- varied priors these models do not agree, and the fault is the carrier's, not
-- either architecture's.
monotoneCases :: [(String, Network Olik Opop)]
monotoneCases =
  [ (nm ++ " @" ++ show p, asOrdinal p g)
  | p <- [LLow, LMedium, LVeryHigh]
  , (nm, g) <- [ ("chain",    snd (chain 0.5))
               , ("diamond",  snd (diamond 0.5))
               , ("nested",   snd (nestedDiamond 0.5))
               , ("collider", snd (collider 0.5 0.5))
               , ("cyclic",   snd (cyclic 0.5)) ] ]

-- | The two solver architectures against each other, on every monotone model
-- and through a cycle.
--
-- Checks: that condensation does not change the answer and that it earns its
-- keep; and records two defects — the ordinal prior contaminating the joint,
-- and the Kleene floor poisoning a negated edge and the conjunction below it.
tests :: [Test]
tests =
  [ ("architecture/the-two-agree-on-every-monotone-model", do
      -- The theorem, as a check.  Per-class beliefs lose nothing over a
      -- totally ordered idempotent semiring when the model is monotone --
      -- including on the diamond, which is the case that needs a joint in
      -- every other carrier we have.
      sequence_
        [ assertEqual (nm ++ " at " ++ show c) (byFactor g Map.! c) (byBelief g Map.! c)
        | (nm, g) <- monotoneCases, c <- allClasses g ])

  , ("architecture/including-through-a-cycle", do
      -- Stated separately because it is the interesting half: the belief route
      -- resolves the cycle by iterating and the factor route by unrolling, and
      -- they still land on the same least fixpoint.
      sequence_
        [ assertEqual ("cyclic @" ++ show p ++ " at " ++ show c)
                      (byFactor g Map.! c) (byBelief g Map.! c)
        | p <- [LNegligible, LLow, LMedium, LHigh, LVeryHigh]
        , let g = asOrdinal p (snd (cyclic 0.5))
        , c <- allClasses g ])

  , ("architecture/condensation-does-not-change-the-answer", do
      -- The claim `kleeneByComponent` rests on: a belief system's least
      -- fixpoint decomposes along the condensation, so freezing the upstream
      -- components and iterating one at a time reaches exactly what global
      -- iteration reaches.  Asserted rather than argued -- and asserted on the
      -- NEGATED model too, because a schedule change must not alter even a
      -- wrong answer.
      sequence_
        [ assertEqual (nm ++ " at " ++ show c) (byBelief g Map.! c) (byComponent g Map.! c)
        | (nm, g) <- monotoneCases ++ [ ("negated @" ++ show p, snd (negated p))
                                      | p <- [LLow, LMedium, LHigh] ]
        , c <- allClasses g ])

  , ("architecture/condensation-earns-its-keep", do
      -- And what it buys.  A chain of n classes has n components of one class
      -- each, so a topological pass is n updates; global iteration needs a
      -- sweep over all n for every link it descends, so n^2.  The ratio IS the
      -- model's depth, which is the factor the Java system gives up by not
      -- condensing.
      let g     = asOrdinal LMedium (snd (nestedDiamond 0.5))
          comps = map membersOf (condense (allClasses g) (parentsOf g))
          n     = length (allClasses g)
      assertEqual "the nested diamond condenses to singletons" n (length comps)
      assertBool  "so one pass beats one sweep per class"
                  (sweepCount 1 comps < sweepCount n [domain (allClasses g)]))

  , ("architecture/DEFECT-the-ordinal-prior-contaminates-the-joint", do
      -- A recorded defect, not a design choice.  Two classes, NO edge between
      -- them, and the factor route caps each by the other:
      --
      --     priors (LHigh, LMedium)  ->  answers (LMedium, LMedium)
      --
      -- The cause is the ordinal prior's encoding.  'priorRow' writes
      -- (invert p, p), whose maximum is max(p, invert p) --- LVeryHigh only at
      -- the ends of the scale, LMedium in the middle.  In (max, min),
      -- 'combine' is pointwise MIN, so combining two priors caps the joint at
      -- the smaller of their masses, and marginalising hands that cap back.
      -- Possibilistic normalisation would require max(pi T, pi F) = 1, and
      -- this encoding does not have it --- a fact SemiOrdinal's header already
      -- notes without noticing that it breaks the factor algebra.
      --
      -- The belief route is untouched: it only ever combines a class with its
      -- own parents, so an unrelated prior never reaches it.  So on the ordinal
      -- carrier the BELIEF route is the trustworthy one and the factor route is
      -- not --- the reverse of every other carrier here.
      --
      -- The fix is a frame change, and it is the same one populations needed:
      -- an ordinal class's state is its LEVEL, not a bit, so its frame should be
      -- the five-point scale with an indicator prior (mass 1, no capping).
      -- Recorded rather than done, because it changes what the ordinal carrier
      -- means.
      sequence_
        [ do let g = twoRoots p q
                 [a, b] = allClasses g
             assertEqual ("belief is right at " ++ show (p, q))
                         (p, q) (byBelief g Map.! a, byBelief g Map.! b)
             assertEqual ("factor caps both at " ++ show (p, q))
                         (min p q, min p q)
                         (byFactor g Map.! a, byFactor g Map.! b)
        | (p, q) <- [(LHigh, LMedium), (LMedium, LHigh), (LVeryHigh, LMedium)] ])

  , ("architecture/the-kleene-floor-poisons-a-negated-edge", do
      -- The first defect, isolated.  C = not A must fall as A rises, and under
      -- the factor route it does: invert p, exactly.  The belief route reports
      -- LVeryHigh at EVERY prior, because the floor pins A's False component
      -- to LVeryHigh and a negative edge reads that component.
      sequence_
        [ do assertEqual ("factor C @" ++ show p) (invertL p) (byFactor g Map.! c)
             assertEqual ("belief C @" ++ show p) LVeryHigh   (byBelief g Map.! c)
        | p <- [LNegligible, LLow, LMedium, LHigh, LVeryHigh]
        , let ([_, _, c, _], g) = negated p ])

  , ("architecture/and-so-the-conjunction-below-it-is-wrong-too", do
      -- D needs A and not-A at once, so it is impossible whatever A is.  The
      -- factor route says so at every prior.  The belief route, having decided
      -- that not-A is always fully possible, reports D at A's own level --- an
      -- error that grows with the prior rather than vanishing.
      sequence_
        [ do assertEqual ("factor D @" ++ show p) LNegligible (byFactor g Map.! d)
             assertEqual ("belief D @" ++ show p) p           (byBelief g Map.! d)
        | p <- [LNegligible, LLow, LMedium, LHigh, LVeryHigh]
        , let ([_, _, _, d], g) = negated p ])
  ]
  where
    invertL l = toEnum (fromEnum (maxBound :: Olik) - fromEnum l)
