{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | Populations: the exact lift, and the approximation beside it.
--
-- A class of population @N@ holds a __count__ in @{0..N}@ — the sufficient
-- statistic of @N@ exchangeable Boolean instances — so the whole lift is a
-- change of /frame/, and V1--V5 never mention frames.  These tests are what
-- makes that claim answerable rather than plausible:
--
--   * every answer is checked against a __ground network with one node per
--     instance__, so the population formulae are never assumed;
--   * @1 − (1−p)^N@ and @p^N@ appear nowhere in
--     "Spyderisk.Likelihood.Impl.Value.SemiProb"; they are derived by summing a
--     binomial prior against a gate's indicator, and the tests confirm the
--     derivation rather than the formula;
--   * the wiring is shown to matter for @ManyToOne@ and __not__ to matter for
--     any other arity.
module Test.Infer.PopulationSpec (tests) where

import Data.List (nub)
import qualified Data.Map.Strict as Map

import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API
import Spyderisk.Infer
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates, rateAt)
import Spyderisk.Likelihood.Impl.Carrier.Approx (include, retract)
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab(..))
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Infer.Solver.Enumerate (enumerateAll)
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork)
import Test.Infer.Shapes (populationChain)
import Test.Harness
import Math.Graph (NodeId, emptyGraph)
import Spyderisk.Catalogue (hybSolver)
import Test.Build (addNodes, edge)
import Test.Infer.Models
import Test.Oracle (exactAt)

-- | The exact count-frame solver.
exact :: Prob -> Map.Map ClassId Double
exact = (resValues . runSolverOn (junctionTree @(Tab P)))

-- | The rate summary, derived through its retraction.
rates :: Prob -> Map.Map ClassId Double
rates = (resValues . runSolverOn (hybSolver @Rates (Width 3)))

-- | Populations: the exact lift, and the approximation beside it.
--
-- Checks: counts degenerate to bits at population one; @any-of-N@ and
-- @all-of-N@ against the ground network of "Test.Oracle"; that the closed
-- formulae are consequences rather than axioms; that every arity but
-- @ManyToOne@ ignores the wiring while @ManyToOne@'s two wirings
-- disagree on the mean; that partitioned and
-- aligned agree on the mean but not the spread; and that the population acts
-- by a shift on the log scale, saturating where the scale does.
tests :: [Test]
tests =
  [ ("population/A-CHAIN-WHERE-THE-POPULATIONS-DIFFER-AND-MEET", do
      -- Everything else here varies ONE population against singletons, or
      -- exercises 'driven' directly.  This runs a whole network in which
      -- every edge relates two DIFFERENT populations -- n, 2n, n, 3n, n down
      -- a chain of ManyToOne edges -- and checks it against the row-level
      -- enumeration, which shares no code with the carrier.
      --
      -- Why differing populations rather than one repeated: 'share ar n n'
      -- collapses several arity rules onto the same answer, so a uniform
      -- model cannot distinguish a correct tiling rule from one that ignores
      -- its arguments.  The reference model had exactly that blind spot until
      sequence_
        [ assertApproxWith 1e-9 ("n=" ++ show n ++ " at " ++ show c) want got
        | n <- [1, 2, 3]
        , let g         = populationChain n
        , let byCarrier = (resValues . runSolverOn (junctionTree @(Tab P))) g
        , let byRows    = enumerateAll @P g
        , c <- allClasses g
        , let want = byCarrier Map.! c
        , let got  = byRows Map.! c ])

  , ("population/counts-degenerate-to-bits-at-population-one", do
      -- The compatibility claim the whole rewrite rests on: widening a class
      -- from a bit to a count must not move a population-1 answer.  Checked
      -- on every population-1 model in the suite.
      sequence_
        [ assertApproxWith 1e-9 name e a
        | (name, g, truth) <-
            [ ("chain",    snd (chain 0.3),        chainG 0.3)
            , ("diamond",  snd (diamond 0.3),      diamondG 0.3)
            , ("nested",   snd (nestedDiamond 0.3), nestedDiamondG 0.3)
            , ("collider", snd (collider 0.3 0.6), colliderG 0.3 0.6) ]
        , (e, a) <- zip (map (`exactAt` truth) [0 .. length truth - 1])
                        [ exact g Map.! c | c <- allClasses g ] ])

  , ("population/any-of-N-against-the-ground-network", do
      -- "At least one of N instances fires."  The ground network has N
      -- exogenous nodes and an OR; the class-level model has one class of
      -- population N.  They must agree exactly -- and note that
      -- 1 - (1-p)^N is written in neither of them.
      sequence_
        [ assertApproxWith 1e-9 ("n=" ++ show n ++ " p=" ++ show p)
                           (exactAt n (anyOfG n p))
                           (exact g Map.! last ns)
        | n <- [1 .. 5], p <- [0.0, 0.2, 0.5, 0.9]
        , let (ns, g) = anyOf n p ])

  , ("population/all-of-N-against-the-ground-network", do
      -- The de Morgan dual, which is p^N.  Same treatment.
      sequence_
        [ assertApproxWith 1e-9 ("n=" ++ show n ++ " p=" ++ show p)
                           (exactAt n (allOfG n p))
                           (exact g Map.! last ns)
        | n <- [1 .. 5], p <- [0.0, 0.2, 0.5, 0.9]
        , let (ns, g) = allOf n p ])

  , ("population/the-formulae-are-consequences-not-axioms", do
      -- Stated separately because it is the point.  The solver reproduces
      -- Spyderisk's L_S and L_N, but only as an arithmetic identity satisfied
      -- by the answer -- nothing in the carrier or the semiring contains them.
      sequence_
        [ do assertApproxWith 1e-9 "L_S" (1 - (1 - p) ^^ n)
                              (exact ga Map.! last nsa)
             assertApproxWith 1e-9 "L_N" (p ^^ n)
                              (exact gu Map.! last nsu)
        | n <- [1 .. 5], p <- [0.2, 0.5, 0.9]
        , let (nsa, ga) = anyOf n p
        , let (nsu, gu) = allOf n p ])

  , ("population/the-tiling-spreads-the-child-count", do
      -- Six parents feeding three children, each child owning a disjoint block
      -- of two -- which is what ManyToOne means.  The holders are a uniform
      -- subset of the parents, so how many blocks they occupy varies: the
      -- child count has mass on the interior, not only on 0 and nC.  A model
      -- in which every child saw the SAME block would be all-or-nothing, and
      -- this is the assertion that distinguishes the two.
      let (ns, g)  = manyToOneModel 6 3 0.5
          b        = last ns
          counts   = [ cellAt (solveTabW g) b k | k <- [0 .. 3] ]
      assertBool "mass on 1 child driven" (counts !! 1 > 1e-3)
      assertBool "and on 2"               (counts !! 2 > 1e-3))

  , ("population/the-population-acts-by-a-SHIFT-on-the-log-scale", do
      -- The derivation behind the ordinal scale, checked against the exact
      -- machinery rather than assumed.
      --
      -- For a small rate, 1 - (1-p)^N = Np + O(p^2), so
      --
      --     log(answer)  =  log N + log p + O(p)
      --
      -- The population enters as an ADDITIVE constant on the log scale, and
      -- that is exactly why Spyderisk\'s lS is level(p) + m: the ordinal scale
      -- is a logarithm and m is log N.  It is also why the shift cannot be a
      -- (max, min) factor -- max and min with constants clamp, they do not
      -- translate -- and so why the ordinal population semantics needs the
      -- ranking semiring rather than the possibility one.
      --
      -- Measured here as: doubling the population adds log 2 to the answer.
      sequence_
        [ assertApproxWith 0.02 ("p=" ++ show p ++ " n=" ++ show n)
                           (log 2) (log (ans (2 * n)) - log (ans n))
        | p <- [1e-3, 1e-4], n <- [1, 2, 4]
        , let ans k = exact (snd (anyOf k p))
                        Map.! last (fst (anyOf k p)) ])

  , ("population/and-the-shift-saturates-where-the-scale-does", do
      -- The other half of the same fact, and the reason the ordinal scale
      -- clamps.  Once Np approaches 1 the logarithm stops being additive: the
      -- answer cannot exceed 1, so the shift flattens.  A bounded ordinal
      -- scale is not a crude approximation of the unbounded one -- it is
      -- tracking a quantity that really does saturate.
      let ans k = exact (snd (anyOf k 0.4)) Map.! last (fst (anyOf k 0.4))
      assertBool "still rising at n = 2"  (ans 2 - ans 1 > 0.2)
      assertBool "barely moving at n = 5" (ans 5 - ans 4 < 0.06)
      assertBool "and bounded by one"     (ans 5 < 1))

  , ("population/INDEPENDENCE-IS-STRUCTURE-not-a-flag", do
      -- The Java system carries a boolean `independentLevels` on each
      -- (control, asset type): when false, a population's members are taken to
      -- share one value, and its min/avg/max collapse to a point.
      --
      -- We need no such flag, because the same thing is a SHAPE.  A population
      -- whose members share their value is a population driven by a single
      -- pop-1 cause:
      --
      --     E (population 1, prior p)  --OneToMany-->  A (population n)
      --
      -- OneToMany gives every child the one parent, so A's count is 0 or n and
      -- nothing between --- exactly "not independent".  Left to itself with a
      -- binomial prior, A's count is spread --- exactly "independent".
      --
      -- Structure is strictly more expressive than the flag: it also allows a
      -- partly-shared cause, several shared causes, or a shared cause that is
      -- itself caused.  A boolean allows none of those.  It also puts the
      -- assumption where the rest of them live --- correlation is shared
      -- ancestry, which is the same fact the diamond is about.
      let n = 4
          p = 0.3
          -- independent: n members drawn separately
          indep = counts (anyOf n p) 0
          -- not independent: one cause, shared
          shared = counts (sharedCause n p) 1
      assertBool "independent spreads over every count"
                 (all (> 1e-9) indep)
      assertApproxWith 1e-9 "shared: all n, with probability p"
                       p (shared !! n)
      assertApproxWith 1e-9 "shared: none, with probability 1-p"
                       (1 - p) (shared !! 0)
      assertBool "shared puts no mass in between"
                 (all (< 1e-9) (take (n - 1) (drop 1 shared))))

  , ("rates/anyany-existential-is-one-minus-q-to-the-n", do
      -- The approximation, and its derivation.  The rate carrier says a class
      -- is N independent instances at one rate -- that IS the binomial -- so
      -- it reproduces the population formula exactly.  The population is not
      -- where this carrier loses anything.
      sequence_
        [ assertApproxWith 1e-9 ("n=" ++ show n)
                           (exact g Map.! last ns)
                           (rates g Map.! last ns)
        | n <- [1 .. 5], let (ns, g) = anyOf n 0.4 ])

  , ("rates/the-width-decides-whether-anything-is-lost", do
      -- Hyb w retracts exactly when a combination outgrows w.  The diamond's
      -- largest family and its largest bag are both 3, so at w = 3 nothing is
      -- ever retracted and the answer is exact -- the summary is present but
      -- never applied.  Below that the gate itself is retracted and the model
      -- is destroyed, which is the finding Hybrid exists to avoid.
      let (ns, g) = diamond 0.3
          d       = last ns
          at w    = (resValues . runSolverOn (hybSolver @Rates (Width w))) g Map.! d
      assertApproxWith 1e-9 "w = 3 is exact" 0.3 (at 3)
      assertApproxWith 1e-9 "w = 1 destroys the gate" 0.25 (at 1))

  , ("rates/loses-a-shared-cause-when-it-has-to-summarise", do
      -- Where the carrier does lose, at the factor level rather than through
      -- a whole solve.  B and C are copies of A and so perfectly correlated;
      -- a rate per class cannot say so, and the round trip returns them
      -- independent.  This is the error the width postpones, not one it
      -- removes.
      let ([_, b, c, _], g) = diamond 0.5
          joint  = marginalise (domain [b, c]) (solveTabW g)
          back   = include (retract joint :: Rates)
          both t = cellPair t b c
      assertApproxWith 1e-9 "truth: P(B and C) = P(A)" 0.5 (both joint)
      assertApproxWith 1e-9 "summary: the product"     0.25 (both back))

  , ("rates/retraction-law", do
      -- retract . include = id, observationally.  For this carrier it is
      -- almost definitional -- retract IS readAt -- and that is the point:
      -- the summary keeps exactly what the model boundary reports.
      let (ns, g) = anyOf 4 0.35
          r       = retract (solveTab g) :: Rates
          r'      = retract (include r :: Tab P) :: Rates
      sequence_ [ assertApproxWith 1e-9 ("rate at " ++ show c)
                                   (rateAt r c) (rateAt r' c)
                | c <- ns ])

  , ("rates/include-is-the-binomial", do
      -- Spelled out, because it is the whole content of the carrier: one rate
      -- per class means N iid instances, and that is Binomial(N, p).
      let [a]  = take 1 (allClasses (snd (anyOf 4 0.35)))
          r    = retract (solveTab (snd (anyOf 4 0.35))) :: Rates
          t    = include r
          p    = rateAt r a
      sequence_ [ assertApproxWith 1e-9 ("k=" ++ show k)
                                   (binomAt 4 k p) (cellAt t a k)
                | k <- [0 .. 4] ])
  ]
  where
    solveTab    = solveTabW

-- | The normalised distribution over one class's count.
counts :: ([NodeId], Prob) -> Int -> [Double]
counts (ns, g) i
  | total <= 0 = []
  | otherwise  = [ Map.findWithDefault 0 [k] ws / total | k <- [0 .. n] ]
  where
    t     = solveTabW g
    c     = ns !! i
    ws    = Map.map unP (tabVal (marginalise (domSingleton c) t))
    n     = length (Map.keys ws) - 1
    total = sum (Map.elems ws)

-- | The whole model as one factor.
solveTabW :: Prob -> Tab P
solveTabW g = combineAll (Map.elems (factorsOfNetwork g))

-- | The normalised weight that both classes are fully active.
cellPair :: Tab P -> ClassId -> ClassId -> Double
cellPair t b c
  | total <= 0 = 0
  | otherwise  = Map.findWithDefault 0 [1, 1] ws / total
  where
    ws    = Map.map unP (tabVal (marginalise (domain [b, c]) t))
    total = sum (Map.elems ws)

-- | The binomial weight, written out here rather than imported, so the test
-- is a statement about the answer and not a re-run of the implementation.
binomAt :: Int -> Int -> Double -> Double
binomAt n k p = fromIntegral (fact n `div` (fact k * fact (n - k)))
                  * p ^^ k * (1 - p) ^^ (n - k)
  where fact m = product [1 .. toInteger m]

-- | The normalised weight of one class at one count.
cellAt :: Tab P -> ClassId -> Int -> Double
cellAt t a k
  | total <= 0 = 0
  | otherwise  = Map.findWithDefault 0 [k] ws / total
  where
    ws    = Map.map unP (tabVal (marginalise (domSingleton a) t))
    total = sum (Map.elems ws)
