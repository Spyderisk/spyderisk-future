{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __An arity is a constraint, and the calculator is what reads it at a
-- population__ — the inference half of the law
-- "Test.Spyderisk.GenerateSpec" states for generation.
--
-- Generation derives the wiring a model /permits/ and never looks at how many
-- instances a class holds, so a relation declared
-- 'Spyderisk.Vocab.Cardinality.OneToMany' between two classes holding one
-- instance apiece stays @OneToMany@ all the way to the network.  That is only
-- sound if the calculator cannot tell it from
-- 'Spyderisk.Vocab.Cardinality.OneToOne' there, which is what these tests
-- check.
--
-- The whole of the dependence is 'Spyderisk.Vocab.Population.share', the
-- effective count one child instance sees:
--
-- @
--   OneToOne   unit           OneToMany  unit
--   ManyToOne  quotient np nc  AnyAny     np
-- @
--
-- from which two laws follow, and both are checked here against a running
-- solver rather than against the table above:
--
-- [A1 at a singleton]
--     All four arities give 'Math.Residuated.unit', so no carrier can
--     separate them.  This is the one the generator used to enforce by
--     collapsing the arity, and it belongs here instead.
--
-- [A2 at equal populations]
--     @OneToOne@, @OneToMany@ and @ManyToOne@ agree; @AnyAny@ does not, and
--     must not — a child that sees the /whole/ parent class sees @n@ of them
--     however large the child class is.  A2 is the reason A1 is a statement
--     about populations of one and not about equal populations generally.
module Test.Infer.ArityInvarianceSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId, emptyGraph)
import Math.Residuated (ResiduatedMonoid(..))
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Vocab.Cardinality (Cardinality(..))
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Spyderisk.Vocab.Population (share)
import Test.Build (addNodes, edge)
import Test.Harness

-- ---------------------------------------------------------------------------
-- The four arities, and the three that collapse

everyArity :: [Arity]
everyArity = [OneToOne, OneToMany, ManyToOne, AnyAny]

-- | The three whose 'share' is 'unit' at equal populations.  'AnyAny' is
-- excluded on purpose; A2 is what says so.
collapsing :: [Arity]
collapsing = [OneToOne, OneToMany, ManyToOne]

-- ---------------------------------------------------------------------------
-- One network, parametric in the arity every edge carries
--
--   a ──┐
--       ├─(AND)→ c ──(OR)→ d
--   b ──┘
--
-- Both combinators, both quantifiers and both polarities appear, so an
-- implementation that read the arity anywhere other than through 'share'
-- would have to do so uniformly to escape notice.

fourNode
  :: pop                 -- ^ the population every class carries
  -> val -> val          -- ^ the two priors
  -> Arity
  -> (Network val pop, [ClassId])
fourNode np pa pb ar =
  ( mkNetwork t
      [ (a, Input np pa)
      , (b, Input np pb)
      , (c, Gated (mkGate np Conjunctive
                    [ EdgeSpec ar np Universal   Positive
                    , EdgeSpec ar np Existential Negative ]))
      , (d, Gated (mkGate np Disjunctive
                    [ EdgeSpec ar np Existential Positive ]))
      ]
  , [a, b, c, d] )
  where
    ([a, b, c, d], t0) = addNodes 4 emptyGraph
    t = edge c d (edge b c (edge a c t0))

-- | Every class's answer, over the exact probability carrier.
probAt :: Int -> Arity -> Map.Map ClassId Double
probAt np ar =
  resValues (runSolverOn (junctionTree @(Tab P)) net)
  where (net, _) = fourNode np 0.3 0.7 ar

-- | Every class's answer, over the exact ordinal carrier.
ordinalAt :: Opop -> Arity -> Map.Map ClassId Olik
ordinalAt np ar =
  resValues (runSolverOn (junctionTree @(Tab Poss)) net)
  where (net, _) = fourNode np LLow LHigh ar

-- ---------------------------------------------------------------------------

-- | A1 and A2, at the vocabulary level and through two exact solvers.
--
-- Checks: 'share' is 'unit' for all four arities at a singleton and for three
-- of them at any equal pair, across every population scale in the library;
-- that the probability and ordinal calculators return bit-identical answers
-- for all four arities at population one; that they still do for the three at
-- a larger equal population; and that 'AnyAny' genuinely differs there, so
-- that the agreements above are not an artefact of a network too weak to
-- separate anything.
tests :: [Test]
tests =
  [ ( "arity-invariance/A1-SHARE-IS-UNIT-FOR-EVERY-ARITY-AT-A-SINGLETON"
    , do
        sequence_
          [ assertEqual ("Int " ++ show ar)  (unit :: Int)  (share ar unit unit)
          | ar <- everyArity ]
        sequence_
          [ assertEqual ("Double " ++ show ar) (unit :: Double) (share ar unit unit)
          | ar <- everyArity ]
        sequence_
          [ assertEqual ("Opop " ++ show ar) (unit :: Opop) (share ar unit unit)
          | ar <- everyArity ]
        sequence_
          [ assertEqual ("Cardinality " ++ show ar)
              (unit :: Cardinality) (share ar unit unit)
          | ar <- everyArity ]
    )

  , ( "arity-invariance/A2-AND-THREE-OF-THEM-AGREE-AT-ANY-EQUAL-PAIR"
    , do
        sequence_
          [ assertEqual (show ar ++ " at n=" ++ show n) (unit :: Int) (share ar n n)
          | ar <- collapsing, n <- [1, 2, 5, 97 :: Int] ]
        sequence_
          [ assertEqual (show ar ++ " at " ++ show n) (unit :: Opop) (share ar n n)
          | ar <- collapsing, n <- [minBound .. maxBound :: Opop] ]
        -- And AnyAny is the one that does not, which is what it means.
        sequence_
          [ assertEqual ("AnyAny at n=" ++ show n) n (share AnyAny n (n :: Int))
          | n <- [1, 2, 5, 97] ]
        assertBool "so AnyAny is separated from the rest above a singleton"
          (share AnyAny (5 :: Int) 5 /= share OneToOne (5 :: Int) 5)
    )

  , ( "arity-invariance/THE-PROBABILITY-CALCULATOR-CANNOT-TELL-THEM-APART-AT-ONE"
    , do
        let want = probAt 1 OneToOne
        sequence_
          [ assertEqual (show ar ++ " agrees with OneToOne") want (probAt 1 ar)
          | ar <- everyArity ]
    )

  , ( "arity-invariance/NOR-CAN-THE-ORDINAL-ONE"
    , do
        let want = ordinalAt PSingleton OneToOne
        sequence_
          [ assertEqual (show ar ++ " agrees with OneToOne")
              want (ordinalAt PSingleton ar)
          | ar <- everyArity ]
    )

  , ( "arity-invariance/AND-THE-THREE-STILL-AGREE-AT-A-LARGER-EQUAL-POPULATION"
    , do
        let want = probAt 4 OneToOne
        sequence_
          [ assertEqual (show ar ++ " agrees with OneToOne") want (probAt 4 ar)
          | ar <- collapsing ]
        -- The network does separate arities when the populations let it, so
        -- the agreements above are a law and not a blind fixture.
        assertBool "and AnyAny does not, which is what makes this a test"
          (probAt 4 AnyAny /= want)
    )
  ]
