{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __Faithfulness__: every factor the model boundary manufactures has unit
-- mass.
--
-- @
--   ssum [ priorRow n v k       | k     <- frame ]  ==  one
--   ssum [ gateRow w g ks child | child <- frame ]  ==  one
-- @
--
-- __This is not a valuation-algebra law, and that is the point of the
-- module.__  V1--V5 constrain 'combine' and 'marginalise'; they say nothing
-- about /which/ valuations are handed to them.  A carrier can satisfy every
-- axiom, be propagated by a provably correct junction tree, and still answer
-- the wrong question — because the theorem says the algorithm computes
-- @(⊗ φᵢ)↓x@ and says nothing about whether that object is the model.
--
-- The condition is forced by V5 itself.  Marginalising a factor away leaves
-- @φ_A ⊗ mass φ_B@ behind, by distributivity.  At @mass = one@ that is a
-- no-op; otherwise an unrelated class contaminates the answer, and whether
-- that is survivable is a property of the semiring:
--
-- @
--   (+, ×)      contamination is a uniform scalar   readFrame divides it out
--   (max, min)  contamination is a CLAMP            min is not invertible
-- @
--
-- Two levels are checked, because they can fail independently:
--
--   * at 'TabularModel' — the semiring's encoding of the model;
--   * at 'LikelihoodCalculationModelSemantics' — the carrier's realisation of it, end to end.
module Test.Infer.FaithfulSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..))
import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.API.Gate
import Math.Semiring
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Spyderisk.Likelihood.Impl.Value.SemiBool (B(..))
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss(..))
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..), states)
import Test.Harness

x, y :: ClassId
[x, y] = map NodeId [1, 2]

-- | The mass of a prior: does the model boundary's factor on one class sum to
-- 'one' over that class's frame?
priorMass :: forall s. (TabularModel s, Semiring s) => MPop s -> MVal s -> s
priorMass n v = ssum [ priorRow n v k | k <- states @s n ]

-- | The mass of one row of a gate's factor, over the child's frame.
gateMass :: forall s. (TabularModel s, Semiring s) => Gate (MPop s) -> [MState s] -> s
gateMass g ks = ssum [ gateRow g ks child | child <- states @s (gatePop g) ]

-- | Every parent-count assignment a gate can be given.
parentCounts :: forall s. TabularModel s => Gate (MPop s) -> [[MState s]]
parentCounts g = sequence [ states @s p | p <- edgePops g ]

-- | Gates to check: both combinators, both polarities, both quantifiers.
gatesOf :: pop -> [pop] -> [Gate pop]
gatesOf np pops =
  [ mkGate np comb [ EdgeSpec OneToOne p q pol | p <- pops ]
  | comb <- [Disjunctive, Conjunctive]
  , q    <- [Existential, Universal]
  , pol  <- [Positive, Negative] ]

-- | The end-to-end form: a prior's factor, marginalised to nothing, must be
-- the unit valuation.
tabPriorMass :: forall s. (TabularModel s, Semiring s) => MPop s -> MVal s -> s
tabPriorMass n v =
  case Map.toList (tabVal (marginalise (domEmpty) (priorOf x n v :: Tab s))) of
    [([], m)] -> m
    other     -> error ("unexpected empty-domain table: " ++ show (length other))

-- | The faithfulness law of
-- 'Math.Semiring.TabularModel': every factor the model boundary
-- manufactures has unit mass.
--
-- Checks priors and gates under probability, Boolean and ordinal values, both
-- directly and through a carrier.  Records the one defect: the ordinal prior
-- has no unit mass, and the carrier inherits it.
tests :: [Test]
tests =
  [ ("faithful/prob-priors-have-unit-mass", do
      -- The binomial, over any population.  This is the law holding
      -- non-trivially: it is the binomial theorem.
      sequence_
        [ assertApproxWith 1e-9 ("n=" ++ show n ++ " p=" ++ show p)
                           1 (unP (priorMass @P n p))
        | n <- [1 .. 5], p <- [0, 0.2, 0.5, 0.9, 1] ])

  , ("faithful/prob-priors-have-unit-mass-through-the-carrier", do
      sequence_
        [ assertApproxWith 1e-9 ("n=" ++ show n) 1 (unP (tabPriorMass @P n p))
        | n <- [1 .. 4], p <- [0.2, 0.5, 0.9] ])

  , ("faithful/prob-gates-have-unit-mass", do
      -- Also non-trivial once populations are involved: each edge's `driven`
      -- is a distribution, so the product over edges summed over every
      -- driven-count combination is one.
      sequence_
        [ assertApproxWith 1e-9 (show ks) 1 (unP (gateMass @P g ks))
        | g <- gatesOf (2 :: Int) [1, 2]
        , ks <- parentCounts @P g ])

  , ("faithful/bool-priors-and-gates-have-unit-mass", do
      sequence_ [ assertEqual (show v) (B True) (priorMass @B 1 v)
                | v <- [False, True] ]
      sequence_
        [ assertEqual (show ks) (B True) (gateMass @B g ks)
        | g <- gatesOf (1 :: Double) [1, 1]
        , ks <- parentCounts @B g ])

  , ("faithful/ordinal-gates-have-unit-mass", do
      -- The gates are fine.  Only the prior is not, which is what makes the
      -- defect a single row of a single table rather than something
      -- structural.
      sequence_
        [ assertEqual (show ks) (Poss LVeryHigh) (gateMass @Poss g ks)
        | g <- gatesOf PSingleton [PSingleton, PSingleton]
        , ks <- parentCounts @Poss g ])

  , ("faithful/DEFECT-the-ordinal-prior-has-no-unit-mass", do
      -- The whole of the ordinal carrier's unsoundness in the factor
      -- architecture, in one line.  priorRow writes (invert p, p), whose mass
      -- is max(p, invert p) --- LVeryHigh only at the two ends of the scale.
      --
      -- Recorded rather than fixed, because fixing it is a choice about what
      -- Olik MEANS:
      --
      --   normalise to (one, p)   faithful, but negation becomes vacuous, and
      --                           that is real possibility theory, not a bug
      --   level in the frame      faithful, negation works, weights collapse
      --                           to Boolean --- the scale stops being a
      --                           semiring and becomes a 5-point frame
      --   leave it                the belief route only; the factor route
      --                           clamps unrelated classes together
      --
      -- See @architecture\\/DEFECT-the-ordinal-prior-contaminates-the-joint@
      -- for what it does to an answer.
      sequence_
        [ assertEqual ("mass at " ++ show p) (Poss (maxL p (invertL p)))
                      (priorMass @Poss PSingleton p)
        | p <- [minBound .. maxBound] ]
      -- and the two ends are the only places it is lawful
      sequence_
        [ assertEqual ("lawful at " ++ show p) (Poss LVeryHigh)
                      (priorMass @Poss PSingleton p)
        | p <- [LNegligible, LVeryHigh] ]
      sequence_
        [ assertBool ("unlawful at " ++ show p)
                     (priorMass @Poss PSingleton p /= Poss LVeryHigh)
        | p <- [LLow, LMedium, LHigh] ])

  , ("faithful/and-the-carrier-inherits-it", do
      -- The same failure observed one layer up, so it cannot be dismissed as
      -- an artefact of how the law is phrased at TabularModel.
      sequence_
        [ assertEqual ("through Tab at " ++ show p) (Poss (maxL p (invertL p)))
                      (tabPriorMass @Poss PSingleton p)
        | p <- [LLow, LMedium, LHigh] ])
  ]
  where
    invertL l = toEnum (fromEnum (maxBound :: Olik) - fromEnum l)
    maxL a b  = if a >= b then a else b
    _         = y
