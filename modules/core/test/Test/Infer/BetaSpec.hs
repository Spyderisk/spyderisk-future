{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The beta-binomial and Gaussian-copula carrier, and the one thing no other
-- summary here can do.
--
-- 'Spyderisk.Likelihood.Impl.Carrier.Beta.Beta' is two reals per
-- class whatever the population is, built as two composable sites rather than
-- as one representation, with every operation derived by
-- 'Math.LocalComputation.Approx.Via' from the two maps. What the tests below
-- are for is to say which of its claims are __theorems__, which are
-- __measurements__, and which are __failures it shares with every other
-- summary__.
--
-- == The result
--
-- @
--   claim                             status     where
--   site 1 at R = I, ρ = 0 IS Rates   theorem    exact to 1e-15
--   the two moments round-trip        theorem    exact to 1e-12
--   the retraction law                theorem    to the quadrature, 1e-4
--   L1: intra-class dispersion        PASSES     and both answers are RIGHT
--   L2: inter-class coupling          passes     gap 0.098 against a truth 0.21
--   a two-parent gate                 FAILS      like every summary carrier
--   the same, through Hyb Beta        EXACT      at width = in-degree + 1
--   schedule invariance               FAILS      up to 0.281, "Test.Infer.ScheduleSpec"
-- @
--
-- __The L1 row is what this carrier is for.__  L1 asks whether a
-- carrier can tell two populations apart when they have the same rate and a
-- different spread. 'Spyderisk.Likelihood.Impl.Carrier.Rates.Rates' cannot — one
-- number per class /is/ the independence assumption — and
-- 'Spyderisk.Likelihood.Impl.Carrier.Pairwise.Pair' cannot even be posed the
-- question, because a two-moment summary of bits has nothing to say about a
-- count. This carrier answers both models exactly right, at two reals per
-- class, and that is the whole of what the intra-class site buys.
--
-- __It fails L2's fidelity and every gate of arity ≥ 2__, which is the same
-- failure "Test.Infer.PairwiseSpec" records and for the same reason: an AND on
-- three classes is a third-order interaction and no pairwise summary holds one.
-- The rule that follows — /the site of approximation must never be the gate
-- factor/ — is not repealed by anything here, and the usable carrier is
-- @'Math.LocalComputation.Carrier.Hybrid.Hyb' Beta@ rather than
-- @'Math.LocalComputation.Approx.Via' Beta@.
module Test.Infer.BetaSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.Graph (NodeId(..))
import Math.LocalComputation.Policy (Width(..))
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Carrier.Approx (Via(..), include, retract)
import Spyderisk.Likelihood.Impl.Carrier.Beta
import Spyderisk.Likelihood.Impl.Carrier.Hybrid (Hyb, hybAt)
import Spyderisk.Likelihood.Impl.Carrier.Pairwise (Pair)
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates, ratesOf)
import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..), binom)
import Spyderisk.Infer
import Spyderisk.Infer.Solver.Solve (factorOfNode, factorsOfNetwork)
import Test.Harness
import Test.Infer.Models
import Test.Oracle (exactAt)

a0, b0 :: ClassId
a0 = NodeId 0
b0 = NodeId 1

-- | A table's cells in frame order.
cellsOf :: Tab P -> [Double]
cellsOf t = [ v | P v <- Map.elems (tabVal t) ]

-- | The largest cellwise difference between two tables on the same frame.
diffOf :: Tab P -> Tab P -> Double
diffOf s t = maximum (0 : zipWith (\p q -> abs (p - q)) (cellsOf s) (cellsOf t))

-- | The largest difference between two summaries, parameter by parameter. The
-- comparison the closed forms are judged by: a closed form is right when it
-- produces the /same summary/ as the reference, not merely a similar joint.
paramDiff :: Beta -> Beta -> Double
paramDiff s t = maximum $
  [ abs (bMass s - bMass t) ]
  ++ [ abs (betaRate s i - betaRate t i) | (i, _) <- bDom s ]
  ++ [ abs (betaRho  s i - betaRho  t i) | (i, _) <- bDom s ]
  ++ [ abs (betaCorr s i j - betaCorr t i j)
     | (i, _) <- bDom s, (j, _) <- bDom s, i < j ]
  ++ [ if map fst (bDom s) == map fst (bDom t) then 0 else 1 ]

viaSolve :: Prob -> Map.Map ClassId Double
viaSolve = (resValues . runSolverOn (junctionTree @(Via Beta)))

pairSolve :: Prob -> Map.Map ClassId Double
pairSolve = (resValues . runSolverOn (junctionTree @(Via Pair)))

exactSolve :: Prob -> Map.Map ClassId Double
exactSolve = (resValues . runSolverOn (junctionTree @(Tab P)))

-- | "Spyderisk.Likelihood.Impl.Carrier.Beta", site by site and then end to end.
--
-- Checks: that site 1 at \(ρ = 0\) is the binomial and the whole carrier at
-- \(ρ = 0, R = I\) is 'Spyderisk.Likelihood.Impl.Carrier.Rates.Rates'; that
-- \(ρ\) is unobservable at population one; that the two moments round-trip;
-- that the retraction law holds; that a deterministic copy and an
-- over-dispersed population are both carried exactly; that the two closed
-- forms agree with the reference operation by operation; that the summary is
-- constant-size in the population; that L1 passes and a two-parent gate does
-- not; and how it compares with
-- 'Spyderisk.Likelihood.Impl.Carrier.Pairwise.Pair' on the diamond.
tests :: [Test]
tests =
  [ ("beta/SITE-1-AT-WIDTH-1-IS-RATES", do
      -- The test that the two sites really are separable.  Site 1
      -- at rho = 0 is the binomial --- which is exactly what a rate MEANS ---
      -- and site 2 at R = I is the product.  So the whole carrier, at the
      -- corner of its parameter space, is the rate carrier on the nose rather
      -- than nearly.
      sequence_
        [ assertApproxWith 1e-15 ("binomial " ++ show (n, k, p))
                           (binom n k p) (betaMargin n p 0 !! k)
        | (n, p) <- [(1, 0.3), (4, 0.3), (6, 0.75)], k <- [0 .. n] ]
      -- and the whole carrier, cell for cell against Rates
      let r  = ratesOf 1 [(a0, 4, 0.3), (b0, 2, 0.7)]
          be = betaOf  1 [(a0, 4, 0.3, 0), (b0, 2, 0.7, 0)] []
      assertApproxWith 1e-15 "Rates and Beta at the corner agree"
                       0 (diffOf (include r :: Tab P) (include be :: Tab P)))

  , ("beta/RHO-IS-FREE-AT-POPULATION-ONE", do
      -- Why 'betaMoments' may report rho = 1 at N = 1 without lying.  A single
      -- instance has no second moment, so the parameter is unidentifiable ---
      -- and unobservable: every rho gives the same margin.  The Bernoulli
      -- limit is reported because that is what the parametrisation calls the
      -- pop-1 regime, and nothing downstream can tell.
      sequence_
        [ assertApproxWith 1e-15 ("margin at rho = " ++ show rho ++ ", k = " ++ show k)
                           w (betaMargin 1 0.3 rho !! k)
        | rho <- [0, 0.25, 0.5, 1], (k, w) <- zip [0 ..] [0.7, 0.3] ]
      assertEqual "and the moments report the Bernoulli limit"
                  (0.3, 1) (betaMoments 1 [0.7, 0.3]))

  , ("beta/THE-TWO-MOMENTS-ROUND-TRIP", do
      -- Site 1 alone, in both directions.  This is where the identity
      -- E[k(k-1)] = N(N-1)(p^2 + rho p(1-p)) is checked, and it is exact
      -- arithmetic rather than quadrature --- so the tolerance is machine
      -- precision and a failure here is an algebra error.
      sequence_
        [ do let (p', r') = betaMoments n (betaMargin n p rho)
             assertApproxWith 1e-12 ("p at " ++ show (n, p, rho))   p   p'
             assertApproxWith 1e-12 ("rho at " ++ show (n, p, rho)) rho r'
        | n   <- [2, 3, 5, 8]
        , p   <- [0.1, 0.3, 0.5, 0.9]
        , rho <- [0, 0.2, 0.5, 0.8, 1] ]
      -- and the margins are probability distributions throughout
      sequence_
        [ assertApproxWith 1e-12 ("sums to one at " ++ show (n, p, rho))
                           1 (sum (betaMargin n p rho))
        | n <- [1, 4, 7], p <- [0.05, 0.5, 0.95], rho <- [0, 0.3, 0.7, 1] ])

  , ("beta/THE-RETRACTION-LAW-HOLDS", do
      -- Representable values are fixed points, which is what makes
      -- this an approximation of the table rather than an unrelated algebra:
      -- error can then only enter where an operation leaves the family.
      --
      -- The tolerance is the quadrature's, not the algebra's: both moments and
      -- the correlation are recovered by inverting maps that are themselves
      -- computed by 'Math.Gaussian.mvnRect', and the second-moment inversion
      -- divides by p(1-p), so a 1e-6 cell error comes out as 1e-5 in rho.  The
      -- worst case measured over this grid is 1.5e-5.
      sequence_
        [ do let bk = retract (include b :: Tab P) :: Beta
             assertApproxWith 1e-4 ("round trip " ++ show (pa, ra, pb, rb, r))
                              0 (paramDiff b bk)
        | (pa, ra) <- [(0.3, 0.4), (0.6, 0), (0.5, 0.9)]
        , (pb, rb) <- [(0.6, 0.2), (0.25, 0.75)]
        , r        <- [-0.4, 0, 0.5]
        , let b = betaOf 1 [(a0, 3, pa, ra), (b0, 2, pb, rb)] [((a0, b0), r)] ]
      -- and the observational form the class states: every one-variable
      -- marginal survives the round trip through the table
      let b  = betaOf 1 [(a0, 3, 0.3, 0.4), (b0, 2, 0.6, 0.2)] [((a0, b0), 0.5)]
          t  = include b :: Tab P
          t' = include (retract t :: Beta) :: Tab P
      sequence_
        [ assertApproxWith 1e-5 ("marginal of " ++ show i)
                           0 (diffOf (marginalise (domSingleton i) t) (marginalise (domSingleton i) t'))
        | i <- domElems (vDomain t) ])

  , ("beta/CARRIES-A-POPULATION-NO-OTHER-SUMMARY-CAN", do
      -- The point of the intra-class site, stated on the object rather than
      -- through a solver.
      --
      -- 'sharedCause' is a population of n instances driven by one pop-1
      -- cause: its count is n with probability p and 0 otherwise --- the
      -- maximally over-dispersed population at rate p.  Rates says "binomial"
      -- and is wrong about every cell but the ends.  Beta says rho = 1 and is
      -- right about all of them.
      let ([_e, a], g) = sharedCause 3 0.3
          joint = marginalise (domSingleton a)
                    (combineAll (Map.elems (factorsOfNetwork g)) :: Tab P)
          be = retract joint :: Beta
          rt = retract joint :: Rates
      assertApproxWith 1e-9 "the rate is p"           0.3 (betaRate be a)
      assertApproxWith 1e-9 "and the dispersion is 1" 1.0 (betaRho  be a)
      assertApproxWith 1e-9 "Beta reproduces it exactly"
                       0 (diffOf joint (include be :: Tab P))
      assertBool "the rate carrier does not"
                 (diffOf joint (include rt :: Tab P) > 0.2)
      -- and a genuinely independent population comes back at rho = 0, so the
      -- parameter is measuring the dispersion and not something else
      let ([a2, _], g2) = anyOf 3 0.3
          j2 = marginalise (domSingleton a2)
                 (combineAll (Map.elems (factorsOfNetwork g2)) :: Tab P)
      assertApproxWith 1e-9 "an iid population has rho = 0"
                       0 (betaRho (retract j2 :: Beta) a2))

  , ("beta/carries-a-deterministic-copy-exactly", do
      -- The inter-class site's own best case, and the one the retired carrier
      -- got measurably wrong: B and C are copies of one cause, so their
      -- copula correlation is 1, the Cholesky pivot is zero, and the joint is
      -- computed with no quadrature at all.
      let ([_, b, c, _], g) = diamond 0.5
          joint = marginalise (domain [b, c])
                    (combineAll (Map.elems (factorsOfNetwork g)) :: Tab P)
          be = retract joint :: Beta
      assertApproxWith 1e-9 "R(B, C)" 1.0 (betaCorr be b c)
      assertApproxWith 1e-9 "P(B)"    0.5 (betaRate be b)
      assertApproxWith 1e-12 "and the joint is reproduced exactly"
                        0 (diffOf joint (include be :: Tab P)))

  , ("beta/MARGINALISE-HAS-A-CLOSED-FORM", do
      -- First form.  'betaRestrict' is O(|x|^2) and the reference is
      -- exponential; they must agree because a marginal of a Gaussian copula
      -- is the Gaussian copula of the submatrix.  Checked as an operation, not
      -- at the end of a propagation, which is the whole reason 'Approximates'
      -- exists.
      sequence_
        [ do let want = unVia (marginalise xs (Via b))
                 got  = betaRestrict xs b
             assertApproxWith 1e-4 ("marginalise onto " ++ show xs)
                              0 (paramDiff want got)
        | let b = betaOf 1 [ (a0, 3, 0.3, 0.4), (b0, 2, 0.6, 0.2)
                           , (NodeId 2, 2, 0.45, 1) ]
                           [ ((a0, b0), 0.5), ((a0, NodeId 2), -0.3)
                           , ((b0, NodeId 2), 0.2) ]
        , xs <- map domain
                    [[a0], [b0], [a0, b0], [b0, NodeId 2], [a0, b0, NodeId 2]] ])

  , ("beta/DISJOINT-COMBINE-HAS-A-CLOSED-FORM", do
      -- Second form.  A product of two copula joints on disjoint
      -- classes IS a copula joint, with the two blocks independent, so
      -- combination is the union of the parameters and zero across.
      let x = betaOf 0.8 [(a0, 3, 0.3, 0.4)] []
          y = betaOf 0.5 [(b0, 2, 0.6, 0.2)] []
          want = unVia (combine (Via x) (Via y))
          got  = betaProduct x y
      assertApproxWith 1e-4 "the closed form agrees" 0 (paramDiff want got)
      assertApproxWith 1e-12 "and the mass multiplies" 0.4 (bMass got)
      assertApproxWith 1e-4 "with no correlation across the blocks"
                       0 (betaCorr want a0 b0))

  , ("beta/BETACOMBINE-SUBSUMES-THE-DISJOINT-CLOSED-FORM", do
      -- 'betaCombine' is a total replacement for 'betaProduct', not a
      -- companion to it: where the theorem applies it delegates, so a caller
      -- never has to ask which case they are in.
      let x = betaOf 0.8 [(a0, 3, 0.3, 0.4)] []
          y = betaOf 0.5 [(b0, 2, 0.6, 0.2)] []
      assertApproxWith 0 "identical to the closed form, bit for bit"
                       0 (paramDiff (betaProduct x y) (betaCombine x y)))

  , ("beta/BETACOMBINE-IS-EXACT-ON-ONE-SHARED-CLASS", do
      -- THE PROPERTY THAT MAKES IT USABLE IN PROPAGATION.  A bag's value
      -- meeting a separator message on one class is this case, and there the
      -- approximation is not one: with a single shared class there is exactly
      -- one tilt, so applying the tilts independently drops nothing.
      --
      -- The third shape is the one that pins the TILT rather than the
      -- combination.  b0 and c0 appear in x alone and are named nowhere in y,
      -- yet both are correlated with the shared a0, so conditioning on it
      -- moves them.  Ignoring that was measured at 1.14 --- a correlation
      -- wrong by more than its own range --- which is why the tilt exists.
      sequence_
        [ assertApproxWith 1e-3 nm 0
            (paramDiff (unVia (combine (Via x) (Via y))) (betaCombine x y))
        | (nm, x, y) <-
            [ ( "both operands one class"
              , betaOf 1 [(a0, 3, 0.3, 0.4)] []
              , betaOf 1 [(a0, 3, 0.6, 0.2)] [] )
            , ( "a two-class operand meets a one-class message"
              , betaOf 1 [(a0, 3, 0.3, 0.4), (b0, 2, 0.5, 0.3)] [((a0, b0), 0.5)]
              , betaOf 1 [(a0, 3, 0.6, 0.2)] [] )
            , ( "a PAIR of unshared classes, coupled through the shared one"
              , betaOf 1 [ (a0, 2, 0.4, 0.3), (b0, 2, 0.5, 0.3)
                         , (NodeId 2, 2, 0.5, 0.3) ]
                         [ ((a0, b0), 0.7), ((a0, NodeId 2), 0.7)
                         , ((b0, NodeId 2), 0.2) ]
              , betaOf 1 [(a0, 2, 0.7, 0.2)] [] ) ] ])

  , ("beta/BETACOMBINE-IS-EXACT-WHERE-THE-OPERANDS-ARE-UNCORRELATED", do
      -- The other exact case, and the one that says WHERE the error comes
      -- from: it is the coupling among the shared classes and nothing else.
      -- At R = I each operand is a product of its own margins, so the
      -- product's marginals factorise and there is nothing to drop.
      let x = betaOf 1 [(a0, 2, 0.3, 0), (b0, 2, 0.5, 0)] []
          y = betaOf 1 [(a0, 2, 0.6, 0), (b0, 2, 0.4, 0)] []
      assertApproxWith 1e-12 "two shared classes, no correlation" 0
        (paramDiff (unVia (combine (Via x) (Via y))) (betaCombine x y)))

  , ("beta/BETACOMBINE-IS-WITHIN-ITS-TOLERANCE", do
      -- WHERE IT IS NOT EXACT, MEASURED.  Three mutually correlated shared
      -- classes is the adversarial case for independently applied tilts, and
      -- this is the sweep 'betaCombineEps' is read off.
      --
      -- Recorded as a bound and a shape rather than as golden digits: the
      -- operations run a quadrature, so a digit would pin one machine's
      -- rounding. What is asserted is that the bound HOLDS and that it is
      -- attained --- a tolerance nothing reaches would be a wrong tolerance.
      let mk r p q = betaOf 1 [ (a0, 2, p, 0.3), (b0, 2, q, 0.3)
                              , (NodeId 2, 2, 0.4, 0.3) ]
                              [ ((a0, b0), r), ((a0, NodeId 2), r)
                              , ((b0, NodeId 2), r) ]
          at r = paramDiff (unVia (combine (Via (mk r 0.3 0.5)) (Via (mk r 0.6 0.4))))
                           (betaCombine (mk r 0.3 0.5) (mk r 0.6 0.4))
          rs = [-0.9, -0.45, 0, 0.45, 0.9]
      sequence_
        [ assertBool ("within tolerance at r = " ++ show r)
                     (at r <= betaCombineEps)
        | r <- rs ]
      assertBool "and the tolerance is attained, not merely respected"
                 (maximum (map at rs) > 0.5)
      assertApproxWith 1e-12 "with the error vanishing at r = 0" 0 (at 0))

  , ("beta/BETACOMBINE-BUILDS-NO-JOINT", do
      -- The cost claim, stated the only way that cannot be faked: at these
      -- populations the product frame is 101 x 51 x 76 cells and every one of
      -- them a quadrature, so a route through 'include' does not return.
      -- This one is polynomial in the population and answers at once.
      let x = betaOf 1 [(a0, 100, 0.02, 0.3), (b0, 50, 0.10, 0.4)]
                       [((a0, b0), 0.6)]
          y = betaOf 1 [(a0, 100, 0.05, 0.2), (NodeId 2, 75, 0.20, 0.5)]
                       [((a0, NodeId 2), 0.4)]
          z = betaCombine x y
      assertEqual "the domain is the union"
                  [a0, b0, NodeId 2] (map fst (bDom z))
      assertBool "and every parameter is in range"
                 (all (\i -> betaRate z i >= 0 && betaRate z i <= 1
                          && betaRho  z i >= 0 && betaRho  z i <= 1)
                      (map fst (bDom z)))
      assertBool "the shared class is pulled between the two rates"
                 (betaRate z a0 > 0 && betaRate z a0 < 0.05))

  , ("beta/THE-SUMMARY-IS-CONSTANT-SIZE-IN-THE-POPULATION", do
      -- Why the carrier exists.  A class of a million instances has a frame of
      -- a million and one states, so no table-shaped carrier represents it at
      -- all; this one stores two reals, and the closed forms operate on it
      -- without ever building a margin.
      --
      -- Nothing here calls 'include': that is the exponential specification,
      -- and running it at this population is exactly what the carrier exists
      -- to avoid.
      let n = 1000000
          x = betaOf 1 [(a0, n, 0.001, 0.25)] []
          y = betaOf 1 [(b0, n, 0.002, 0.5)]  []
          z = betaProduct x y
      assertEqual "the domain is both classes"
                  [(a0, n), (b0, n)] (bDom z)
      assertApproxWith 1e-15 "and the parameters are carried through"
                       0.25 (betaRho z a0)
      assertApproxWith 1e-15 "restriction is still O(1)"
                       0.002 (betaRate (betaRestrict (domSingleton b0) z) b0))

  , ("beta/L1-PASSES-AND-BOTH-ANSWERS-ARE-RIGHT", do
      -- The headline, and the row no other summary carrier in the tree has.
      --
      -- L1 ("Test.Infer.LawSpec"): two populations at the same rate and
      -- opposite dispersion, read by the same all-of gate.  Truths p^n and p.
      -- Rates and Fac 1 report the same number for both, which is the law
      -- failing; Via Pair cannot be posed the question at all.  This carrier
      -- separates them by the full 0.273 and lands on both truths.
      let n = 3
          p = 0.3
          ([_,  bi], gi) = allOf n p
          ([_, _, bs], gs) = allOfShared n p
          ansI = viaSolve gi Map.! bi
          ansS = viaSolve gs Map.! bs
      assertApproxWith 1e-6 "all-of n independent instances is p^n"
                       (p ^ (3 :: Int)) ansI
      assertApproxWith 1e-6 "all-of n instances that move together is p"
                       p ansS
      assertApproxWith 1e-6 "so the L1 gap is the full amount"
                       (p - p ^ (3 :: Int)) (abs (ansI - ansS)))

  , ("beta/cannot-represent-a-two-parent-gate", do
      -- The failure it shares with every pairwise summary, recorded at its
      -- source.  An AND on {B, C, D} is a third-order interaction; two moments
      -- and a copula keep the margins and the pairs and lose the rest.
      --
      -- So the design rule "Test.Infer.PairwiseSpec" states is not repealed:
      -- the usable carrier is Hyb Beta, which holds the gates exactly.
      let ([_, b, c, d], g) = diamond 0.5
          gate = factorOfNode g d :: Tab P
          back = include (retract gate :: Beta)
      assertEqual "the domain is right" (domain [b, c, d]) (vDomain gate)
      assertBool "but the factor is not" (diffOf gate back > 1e-3))

  , ("beta/HYB-BETA-IS-THE-USABLE-CARRIER", do
      -- What the failure above means in practice, and it is not "the carrier
      -- is no good".
      --
      -- @Via@ retracts after EVERY operation, gate factors included, so it
      -- never sees an exact gate --- which is why it is a reference for
      -- operations and not a carrier for a run.  @Hyb Beta@ comes free from
      -- the same 'Approximates' instance and holds any factor narrower than
      -- its width exactly, summarising only the messages between them.
      --
      -- At width 3, which is max in-degree + 1 on these shapes, it is EXACT on
      -- all four of the models the two laws are stated over --- including the
      -- two that no rate carrier can tell apart and the two no pairwise one
      -- can.  So the intra-class site's gain survives being made usable, which
      -- is the claim that matters.
      let hyb = hybAt (Width 3) :: CarrierPolicy (Hyb Beta)
          at (ns, g) k =
            resValues (runSolverOn
                         (dagSolverWith "beta" (SolvePolicy MinFill ByJunctionTree) hyb) g)
              Map.! (ns !! k)
      assertApproxWith 1e-9 "the diamond's child, truth p"
                       0.5 (at (diamond 0.5) 3)
      assertApproxWith 1e-9 "the collider's child, truth p^2"
                       0.09 (at (collider 0.3 0.3) 2)
      assertApproxWith 1e-9 "all-of a shared-cause population, truth p"
                       0.3 (at (allOfShared 3 0.3) 2)
      assertApproxWith 1e-9 "all-of an iid population, truth p^n"
                       0.027 (at (allOf 3 0.3) 1))

  , ("beta/COMPARED-WITH-PAIR-ON-THE-DIAMOND", do
      -- Both carriers attack the inter-class site; this measures what
      -- the extra intra-class parameter and the different completion buy on
      -- the shape the correlated-populations milestone is about.
      --
      -- Two separate findings, and the first is the larger:
      --
      --   * Via Beta returns the parents' marginals EXACTLY, at every prior.
      --     Via Pair does not --- it reports 0.438 for a parent whose rate is
      --     0.5 --- because its Bahadur completion of the gate factor is not a
      --     probability distribution and the error lands on the margins.
      --   * on the child, both are wrong and Beta is nearer: 0.433 against
      --     0.333, for a truth of 0.5.
      sequence_
        [ do let ([_, b, _, d] , g) = diamond q
                 tru = exactAt 3 (diamondG q)
             assertApproxWith 1e-9 "the exact carrier agrees with the oracle"
                              tru (exactSolve g Map.! d)
             assertApproxWith 1e-6 ("Beta keeps the parent at " ++ show q)
                              q (viaSolve g Map.! b)
             assertBool ("Pair does not, at " ++ show q)
                        (abs (pairSolve g Map.! b - q) > 1e-3)
             assertApproxWith 1e-5 ("Beta on the child at " ++ show q)
                              wantB (viaSolve g Map.! d)
             assertBool ("and it is nearer the truth than Pair, at " ++ show q)
                        (abs (viaSolve g Map.! d - tru)
                           < abs (pairSolve g Map.! d - tru))
        | (q, wantB) <- [ (0.2, 0.17332198)
                        , (0.5, 0.43324488)
                        , (0.8, 0.69325834) ] ])
  ]
