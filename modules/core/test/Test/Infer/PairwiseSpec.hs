{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The two-moment carrier — and the general lesson it confirms.
--
-- 'Spyderisk.Likelihood.Impl.Carrier.Pairwise.Pair' is the plan's third row: a family
-- not closed under the operations, made into a valuation algebra by its
-- retraction alone.  It has no hand-derived formulae, so what is worth testing
-- is whether the /family/ is rich enough for the models we care about.
--
-- __It is not, and the reason generalises.__  A gate with two parents is a
-- factor on three classes, and a three-class indicator has no two-moment
-- summary: the AND gate is precisely a third-order interaction.  So
-- @'Via' 'Pair'@ destroys every gate of arity ≥ 2 on the way in, and its
-- end-to-end answers are wrong — not slightly, but by more than the quantity
-- being estimated.
--
-- That is the same failure as
-- @'Spyderisk.Likelihood.Impl.Carrier.Factored.Fac' 1@, and together they make a design
-- rule out of what was a hunch:
--
-- __the site of approximation must never be the gate factor.__
--
-- A usable summary carrier holds the gates exactly and approximates only what
-- passes /between/ them.  @Fac w@ with @w ≥ max in-degree + 1@ is exactly
-- that, which is why it works and these do not.  What 'Pair' remains good for
-- is what it was built for — carrying a correlation between two classes — and
-- the tests below confirm it does that faithfully while recording, as
-- measured numbers, what it cannot do.
module Test.Infer.PairwiseSpec (tests) where

import qualified Data.Map.Strict as Map

import Spyderisk.Infer
import Spyderisk.Infer.Solver.Solve (factorOfNode, factorsOfNetwork)
import Spyderisk.Likelihood.Impl.Carrier.Pairwise
import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.Impl.Carrier.Approx (Via(..), include, retract)
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Test.Harness
import Test.Infer.Models
import Test.Oracle (exactAt)

viaSolve :: Prob -> Map.Map ClassId Double
viaSolve = (resValues . runSolverOn (junctionTree @(Via Pair)))

exactSolve :: Prob -> Map.Map ClassId Double
exactSolve = (resValues . runSolverOn (junctionTree @(Tab P)))

-- | "Spyderisk.Likelihood.Impl.Carrier.Pairwise", and the general lesson it confirms.
--
-- Checks: the carrier holds the correlation it exists for and is exact on two
-- classes; it cannot represent a two-parent gate; a chain is exact because
-- every gate there has one parent; and a collider and a diamond are wrong by
-- an amount measured against "Test.Oracle".
tests :: [Test]
tests =
  [ ("pairwise/carries-the-correlation-it-is-there-for", do
      -- What it is good at.  B and C are copies of the same class, so their
      -- correlation is 1, and a two-moment summary records that exactly where
      -- a product of marginals cannot.
      let ([_, b, c, _], g) = diamond 0.5
          joint = marginalise (domain [b, c])
                    (combineAll (Map.elems (factorsOfNetwork g)) :: Tab P)
          summary = retract joint :: Pair
      assertApproxWith 1e-9 "rho(B, C)" 1.0 (pairRho summary b c)
      assertApproxWith 1e-9 "P(B)"      0.5 (pairRate summary b))

  , ("pairwise/is-exact-on-two-classes", do
      -- Its declared scope: a joint over two Boolean classes has exactly four
      -- cells and three degrees of freedom after the mass, which is what a
      -- mass, two rates and one correlation carry.  So the round trip is
      -- lossless -- the family is genuinely the two-class joints.
      let ([_, b, c, _], g) = diamond 0.5
          joint = marginalise (domain [b, c])
                    (combineAll (Map.elems (factorsOfNetwork g)) :: Tab P)
          back  = include (retract joint :: Pair)
      sequence_ [ assertApproxWith 1e-9 ("cell " ++ show i) a b'
                | (i, a, b') <- zip3 [0 :: Int ..] (cellsOf joint) (cellsOf back) ])

  , ("pairwise/cannot-represent-a-two-parent-gate", do
      -- The defect, at its source rather than at the end of a pipeline.  An
      -- AND on {B, C, D} is a third-order interaction; a two-moment summary
      -- keeps the marginals and the pairs and loses the rest, so including it
      -- back gives a different factor.
      let ([_, b, c, d], g) = diamond 0.5
          gate = factorOfNode g d :: Tab P
          back = include (retract gate :: Pair)
      assertEqual "the domain is right" (domain [b, c, d]) (vDomain gate)
      assertBool "but the factor is not"
                 (or [ abs (x - y) > 1e-6
                     | (x, y) <- zip (cellsOf gate) (cellsOf back) ]))

  , ("pairwise/chain-is-exact-because-every-gate-has-one-parent", do
      -- The boundary.  Arity 1 makes a gate a factor on two classes, which IS
      -- in the family -- so a chain comes out exact and the failures below are
      -- attributable to arity and to nothing else.
      let (ns, g) = chain 0.3
      assertApproxWith 1e-9 "P(C)" (exactAt 2 (chainG 0.3))
                       (viaSolve g Map.! last ns))

  , ("pairwise/collider-is-wrong-by-a-measured-amount", do
      -- Two independent parents, one AND.  Nothing here needs a correlation
      -- at all, and the answer is still wrong -- which shows the loss is the
      -- gate's third-order structure and not a missing correlation.
      let (ns, g) = collider 0.3 0.6
          truth   = exactAt 2 (colliderG 0.3 0.6)
      assertApproxWith 1e-9 "the exact carrier agrees with the oracle"
                       truth (exactSolve g Map.! last ns)
      assertApproxWith 1e-6 "Via Pair does not" 0.2624448144 (viaSolve g Map.! last ns)
      assertBool "and the error exceeds the quantity's own scale"
                 (abs (truth - viaSolve g Map.! last ns) > 0.08))

  , ("pairwise/diamond-is-wrong-in-the-same-way", do
      -- Recorded as numbers so that a change fails rather than passes.
      sequence_
        [ assertApproxWith 1e-6 ("P(D) at prior " ++ show q) want
                           (viaSolve g Map.! last ns)
        | (q, want) <- [ (0.2, 0.1698566528)
                       , (0.5, 0.3333333333)
                       , (0.8, 0.5558091878) ]
        , let (ns, g) = diamond q ])
  ]

-- | A table's cells in a fixed order, for factor-level comparison.
cellsOf :: Tab P -> [Double]
cellsOf t = [ unP (tabAt t (\v -> maybe 0 (c !!) (lookup v ix)))
            | c <- assignments (tabDom t) ]
  where ix = zip (map fst (tabDom t)) [0 :: Int ..]
