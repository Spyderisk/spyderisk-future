{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE RankNTypes #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __L1 and L2, as generic tests.__  The two laws, stated over
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.LikelihoodCalculationModelSemantics' so that they run against every carrier
-- without knowing its representation.
--
-- @gateApply@ is __atomic__: a gate is applied to a /joint/, and does not
-- decompose into per-connective operations on marginals.  Two consequences
-- follow, and they are the two laws:
--
-- [L1 intraclass]  a class's answer depends on its parents' __dispersion__,
--     not only on their rates — two populations at the same rate and different
--     spread drive the same gate to different answers.
--
-- [L2 interclass]  it depends on the __coupling between parents__ — two joints
--     with the same per-class marginals and different correlation drive the
--     same gate to different answers.
--
-- Both are __vacuous exactly for an instance that keeps only a marginal__, and
-- that is the point: a carrier failing them is not buggy, it is announcing what
-- it declined to represent.
--
-- == How a law is stated without mentioning a representation
--
-- A law about "two valuations with the same marginals" needs two valuations,
-- and a carrier gives no way to build one by hand.  So each law is stated as a
-- pair of __models__ instead, chosen so that the class feeding the gate has the
-- same marginal in both and a different joint:
--
-- @
--   L1   allOf n p        A(n) iid at rate p, all-of      truth p^n
--        allOfShared n p  A(n) sharing one pop-1 cause    truth p
--   L2   collider p p     two independent parents, AND    truth p^2
--        diamond p        two copies of one cause, AND    truth p
-- @
--
-- The precondition — that the parents' marginals really do agree — is checked
-- rather than assumed, because a law comparing two models says nothing if the
-- models differ in what it holds fixed.
--
-- == The answer
--
-- @
--   carrier          L1 gap    L2 gap    keeps
--   Tab P            0.273     0.210     the joint
--   Fac 4            0.273     0.210     parts up to width 4
--   Hyb 4 Rates      0.273     0.210     the joint while narrow
--   Fac 1            0         0         one marginal per class
--   Hyb 1 Rates      0         0         one marginal per class
--   Via Rates        0         0         one rate per class
--   Via Pair         n\/a       0.057     rates and pairwise rhos
--   Via Beta         0.273     0.098     two moments per class, and a copula
-- @
--
-- at @n = 3@, @p = 0.3@, where a __gap of zero is the law failing__.
--
-- __The prediction holds, and the two-moment carrier is the interesting
-- row.__  @Via Pair@ satisfies L2 — a pairwise correlation is exactly the datum
-- L2 is about — while being wrong about both of the answers it distinguishes
-- (0.164 and 0.221 against truths of 0.09 and 0.3).  So __obeying the law and
-- getting the answer right are independent__, which is the same finding
-- "Test.Infer.ScheduleSpec" has the other half of: there, the two /lawful/
-- carriers were the two least faithful ones.
--
-- __And @Via Beta@ is the row that closes L1.__  A beta-binomial margin
-- carries a class's /dispersion/ as well as its rate, which is precisely the
-- datum L1 is about, so this carrier separates the pair by the full 0.273 —
-- and, unlike @Via Pair@ on L2, it lands on both truths exactly. It is the
-- only summary here that obeys a law and is right at the same time. It pays
-- for it in schedule invariance, where it is the worst carrier in the tree
-- ("Test.Infer.ScheduleSpec").
--
-- __L1 is not askable of @Via Pair@ at all.__  A two-moment summary is a
-- summary of a multivariate Bernoulli, and
-- 'Spyderisk.Likelihood.Impl.Carrier.Pairwise.retract' refuses a count frame rather than
-- reading a count as a bit.  A carrier may fail a law; this one cannot be posed
-- it, which is a stronger statement and is recorded as one.
module Test.Infer.LawSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.LocalComputation.Policy (Width(..))
import Spyderisk.Likelihood.Impl.Carrier.Approx (Via)
import Spyderisk.Likelihood.Impl.Carrier.Beta (Beta)
import Spyderisk.Likelihood.Impl.Carrier.Factored (Fac, facAt)
import Spyderisk.Likelihood.Impl.Carrier.Hybrid (Hyb, hybAt)
import Spyderisk.Likelihood.Impl.Carrier.Pairwise (Pair)
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Infer.Solver.Solve
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Math.Graph (NodeId)
import Test.Harness
import Test.Infer.Models

-- ---------------------------------------------------------------------------
-- The sweep

-- | A model together with the classes the law holds fixed and the class it
-- reads.  @lawParents@ are the classes whose marginals must agree between the
-- two members of a pair; @lawChild@ is the one the gate drives.
data Case = Case
  { lawNet     :: Prob
  , lawParents :: [ClassId]
  , lawChild   :: ClassId
  }

-- | @allOf n p@: a population of @n@ independent instances at rate @p@, read
-- by an @all-of@ gate.  The parent is the population; the child is the read.
l1Independent :: Int -> Double -> Case
l1Independent n p = Case g [a] b where ([a, b], g) = allOf n p

-- | @allOfShared n p@: the /same/ population at the /same/ rate, its members
-- driven by one shared pop-1 cause.  Only @A@ is held fixed — the extra
-- exogenous class @E@ is the mechanism producing the dispersion and has no
-- counterpart in 'l1Independent'.
l1Shared :: Int -> Double -> Case
l1Shared n p = Case g [a] b where ([_e, a, b], g) = allOfShared n p

-- | Two independent parents at rate @p@ meeting in an @AND@.
l2Independent :: Double -> Case
l2Independent p = Case g [a, b] c where ([a, b, c], g) = collider p p

-- | Two parents at the same rate @p@ that are copies of one cause, meeting in
-- the same @AND@.  The diamond.
l2Coupled :: Double -> Case
l2Coupled p = Case g [b, c] d where ([_a, b, c, d], g) = diamond p

-- | Every class's answer under one carrier.
answersOf :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
          => CarrierPolicy v -> Prob -> Map.Map ClassId Double
answersOf prep =
  resValues . runSolverOn (dagSolverWith "law" (SolvePolicy MinFill ByJunctionTree) prep)

readOf :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
       => CarrierPolicy v -> Prob -> NodeId -> Double
readOf prep g c = answersOf prep g Map.! c

-- | __The quantity a law is about__: how far apart the two models' child
-- answers are, under one carrier.  Zero is the law failing.
gapOf :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
      => CarrierPolicy v -> (Case, Case) -> Double
gapOf prep (x, y) =
  abs (readOf prep (lawNet x) (lawChild x) - readOf prep (lawNet y) (lawChild y))

-- | The precondition, checked under the __exact__ carrier: the two models
-- agree, class for class, on everything the law holds fixed.
--
-- Without this a nonzero gap would be consistent with the two models simply
-- being different models, and the law would have no content.
assertSameMarginals :: String -> (Case, Case) -> IO ()
assertSameMarginals what (x, y) = sequence_
  [ assertApproxWith 1e-12
      (what ++ ": parent " ++ show i ++ " has the same marginal")
      (readOf tab (lawNet x) a) (readOf tab (lawNet y) b)
  | (i, a, b) <- zip3 [0 :: Int ..] (lawParents x) (lawParents y) ]
  where tab = id :: CarrierPolicy (Tab P)

-- | A carrier's name, its embedding, and the gap it is expected to show.
--
-- Written as a list of one-off checks rather than a fold over an existential,
-- because each row needs its carrier's type at the call site and that is what
-- makes the sweep a statement about /every/ carrier rather than about a list.
sweep :: String -> (Case, Case) -> [(String, Double)] -> IO ()
sweep what pair want = do
  assertSameMarginals what pair
  let chk nm g = assertApproxWith 1e-6 (what ++ " through " ++ nm)
                                  (maybe 0 id (lookup nm want)) g
  chk "Tab P"       (gapOf (id           :: CarrierPolicy (Tab P))      pair)
  chk "Fac 4"       (gapOf (facAt (Width 4) :: CarrierPolicy (Fac P))   pair)
  chk "Hyb 4 Rates" (gapOf (hybAt (Width 4) :: CarrierPolicy (Hyb Rates)) pair)
  chk "Fac 1"       (gapOf (facAt (Width 1) :: CarrierPolicy (Fac P))   pair)
  chk "Hyb 1 Rates" (gapOf (hybAt (Width 1) :: CarrierPolicy (Hyb Rates)) pair)
  chk "Via Rates"   (gapOf (id           :: CarrierPolicy (Via Rates))  pair)
  chk "Via Beta"    (gapOf (id           :: CarrierPolicy (Via Beta))   pair)

-- ---------------------------------------------------------------------------

-- | The population and prior every measurement below is taken at.
lawN :: Int
lawN = 3

lawP :: Double
lawP = 0.3

-- | L1 and L2 as generic tests.
--
-- Checks: that each law's two models really do agree on what the law holds
-- fixed; that L1 and L2 hold for every carrier keeping a joint and fail for
-- every carrier keeping only a marginal; that @Via Pair@ satisfies L2 while
-- being wrong about both answers; and that the exact carrier's own answers are
-- the textbook ones, so the gap is a fact about the models rather than about
-- the solver.
tests :: [Test]
tests =
  [ ("law/THE-EXACT-CARRIER-GETS-BOTH-PAIRS-RIGHT", do
      -- The calibration.  Every gap below is a difference of two of these
      -- four numbers, so if any of them were wrong the laws would be measuring
      -- the solver rather than the models.  All four are closed forms.
      let tab = id :: CarrierPolicy (Tab P)
          at c = readOf tab (lawNet c) (lawChild c)
      assertApproxWith 1e-12 "all-of n independent instances is p^n"
                       (lawP ^ lawN)     (at (l1Independent lawN lawP))
      assertApproxWith 1e-12 "all-of n instances that move together is p"
                       lawP              (at (l1Shared lawN lawP))
      assertApproxWith 1e-12 "AND of two independent parents is p^2"
                       (lawP * lawP)     (at (l2Independent lawP))
      assertApproxWith 1e-12 "AND of two copies of one cause is p"
                       lawP              (at (l2Coupled lawP)))

  , ("law/L1-DISPERSION-CHANGES-THE-ANSWER", do
      -- L1.  Two populations at the SAME rate and different spread, read by
      -- the same all-of gate.
      --
      -- The independent one is a binomial: its count is spread over
      -- {0..n}.  The shared-cause one is all-or-nothing: n with probability p
      -- and 0 otherwise.  Both have rate p, so a carrier storing one number
      -- per class holds identical data in the two cases and CANNOT answer
      -- differently --- which is L1's content, stated as a measurement.
      --
      -- 0.273 = 0.3 - 0.3^3.
      sweep "L1" (l1Independent lawN lawP, l1Shared lawN lawP)
        [ ("Tab P", 0.273), ("Fac 4", 0.273), ("Hyb 4 Rates", 0.273)
        , ("Via Beta", 0.273) ])

  , ("law/L2-COUPLING-CHANGES-THE-ANSWER", do
      -- L2.  Two parents at the SAME rates and different coupling, meeting in
      -- the same AND gate.  0.21 = 0.3 - 0.3^2.
      --
      -- Note the collider is a model with no correlation in it at all, so this
      -- is not a case a carrier can be excused on the grounds that the model is
      -- hard: one of the two pairs is the easiest model in the suite.
      sweep "L2" (l2Independent lawP, l2Coupled lawP)
        [ ("Tab P", 0.21), ("Fac 4", 0.21), ("Hyb 4 Rates", 0.21)
        , ("Via Beta", 9.836045805475913e-2) ])

  , ("law/A-MARGINAL-ONLY-CARRIER-FAILS-BOTH-AND-THAT-IS-THE-POINT", do
      -- The same three carriers, stated as the positive claim rather than as a
      -- zero in a table: they return the SAME answer for two models the exact
      -- carrier separates by 0.27 and 0.21.
      --
      -- This is not a defect to be fixed.  A rate carrier says a class is N
      -- iid instances at one rate; that IS the independence assumption, and L1
      -- and L2 are the two ways of asking a model whether it holds.  What the
      -- laws buy is that the assumption is now VISIBLE at the interface
      -- instead of being a property of a formula inside a carrier.
      let same nm prep pair =
            assertApproxWith 1e-9 (nm ++ " cannot separate the pair")
                             0 (gapOf prep pair)
          l1 = (l1Independent lawN lawP, l1Shared lawN lawP)
          l2 = (l2Independent lawP, l2Coupled lawP)
      sequence_
        [ do same ("Fac 1 on "     ++ nm) (facAt (Width 1) :: CarrierPolicy (Fac P)) pr
             same ("Hyb 1 on "     ++ nm) (hybAt (Width 1) :: CarrierPolicy (Hyb Rates)) pr
             same ("Via Rates on " ++ nm) (id :: CarrierPolicy (Via Rates)) pr
        | (nm, pr) <- [("L1", l1), ("L2", l2)] ]
      -- and they are wrong as well as blind, which is a separate fact: Fac 1
      -- reports 0.25 for all four models, at every prior
      -- (`solve/factored-width-1-destroys-the-gate`).
      sequence_
        [ assertApproxWith 1e-9 ("Fac 1 says 0.25 on " ++ show i) 0.25
            (readOf (facAt (Width 1) :: CarrierPolicy (Fac P)) (lawNet c) (lawChild c))
        | (i, c) <- zip [0 :: Int ..]
            [ l1Independent lawN lawP, l1Shared lawN lawP
            , l2Independent lawP, l2Coupled lawP ] ])

  , ("law/THE-TWO-MOMENT-CARRIER-OBEYS-L2-AND-IS-WRONG-ANYWAY", do
      -- The row that separates lawfulness from fidelity, and the reason the
      -- sweep is worth running against a carrier that is neither exact nor
      -- marginal-only.
      --
      -- A pairwise correlation is EXACTLY the datum L2 is about, so Via Pair
      -- must satisfy L2, and does.  It is nevertheless wrong about both
      -- answers, and by more than the gap it reports: 0.164 against 0.09, and
      -- 0.221 against 0.3.  So a carrier can obey a law it was built for and
      -- still be the wrong carrier, which is why the laws are a regression
      -- suite and not an acceptance test.
      let pair = (l2Independent lawP, l2Coupled lawP)
          via  = id :: CarrierPolicy (Via Pair)
      assertBool "Via Pair separates the pair"
                 (gapOf via pair > 1e-3)
      assertApproxWith 1e-6 "and by this much" 5.723041336853166e-2
                       (gapOf via pair)
      -- while the two answers it separates are both a long way out
      assertApproxWith 1e-6 "the collider, truth 0.09" 0.1642249285086821
                       (readOf via (lawNet (l2Independent lawP))
                                   (lawChild (l2Independent lawP)))
      assertApproxWith 1e-6 "the diamond, truth 0.3"   0.22145534187721375
                       (readOf via (lawNet (l2Coupled lawP))
                                   (lawChild (l2Coupled lawP)))
      -- the error at each model is larger than the gap between them
      assertBool "the error dwarfs the gap"
                 (abs (0.1642249285086821 - lawP * lawP) > gapOf via pair))

  , ("law/THE-COPULA-CARRIER-OBEYS-L1-AND-IS-RIGHT", do
      -- The other half of the previous test, and the one row in the sweep
      -- where lawfulness and fidelity coincide.
      --
      -- L1 asks whether a carrier can tell a binomial population from an
      -- all-or-nothing one at the same rate.  A rate carrier holds identical
      -- data in the two cases; a two-moment summary of BITS cannot be posed the
      -- question at all.  A beta-binomial margin holds the dispersion as its
      -- second parameter, so the two models differ in the summary itself --- at
      -- rho = 0 and rho = 1, the family's two exact endpoints --- and both
      -- answers come out exactly right rather than merely different.
      let via = id :: CarrierPolicy (Via Beta)
          ind = l1Independent lawN lawP
          shr = l1Shared      lawN lawP
      assertApproxWith 1e-6 "the independent population, truth p^n"
                       (lawP ^ lawN) (readOf via (lawNet ind) (lawChild ind))
      assertApproxWith 1e-6 "the shared-cause population, truth p"
                       lawP          (readOf via (lawNet shr) (lawChild shr))
      -- so unlike Via Pair on L2, the errors do NOT dwarf the gap: they are
      -- six orders of magnitude below it
      assertBool "and the error is far below the gap"
                 (abs (readOf via (lawNet ind) (lawChild ind) - lawP ^ lawN)
                    < 1e-4 * gapOf via (ind, shr))
      -- L2 it obeys and is wrong about, in the ordinary way: the gap is 0.098
      -- against a truth of 0.21, and both answers are out.  So the two laws
      -- fall to the carrier's two sites --- L1 to the intra-class one, which
      -- is exact at both its endpoints, and L2 to the completion, which is
      -- never exact on a three-class gate.
      assertBool "L2 is separated too, and inexactly"
                 (abs (gapOf via (l2Independent lawP, l2Coupled lawP) - 0.21)
                    > 1e-2))
  ]
