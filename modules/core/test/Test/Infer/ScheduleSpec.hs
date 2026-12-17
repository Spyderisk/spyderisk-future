{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __Schedule invariance, measured per carrier.__  __SI__ is the law a
-- carrier must satisfy in place of V4\/V5 when it cannot satisfy those:
--
-- > for any two orderings of the factor list, every class's answer agrees to
-- > within a stated tolerance ε.
--
-- Without it @CausalModel → Likelihoods@ is not a function of the model.  The
-- same five orders are run through every /lax/ carrier in the tree; against
-- @'Spyderisk.Likelihood.Impl.Carrier.Table.Tab' P@, where V5 is a theorem, the same
-- check is a calibration.
--
-- == The answer
--
-- @
--   carrier          SI      why
--   Tab              yes     V5 --- the calibration
--   Fac 1            yes     the family has a CANONICAL FORM (below)
--   Hyb 1            yes     the same, through Rates
--   Fac 2, 3, 4      NO      up to 0.25 between two orders
--   Hyb 4            NO      up to 0.25
--   Via Pair         NO      up to 0.067, wherever a gate has two parents
--   Via Beta         NO      up to 0.281 --- the worst in the tree
-- @
--
-- __The two invariant points are the two canonical ones, and everything
-- between them is free.__  At width 1 every part is a single variable, so
-- eliminating one never creates a part on another: the computation is a
-- product of independent per-variable sums, and no order can change it.  At a
-- width the run never reaches, nothing is retracted and V5 applies.  In
-- between, the representation genuinely has room — which chunks exist when a
-- bucket is split is a fact about the schedule — and the schedule chooses.  So
-- fidelity and invariance are __not__ ordered together: @Fac 1@ is the least
-- faithful carrier here and one of only two lawful ones.
--
-- __What it costs.__  @Fac 4 P@ is the only carrier that runs the reference
-- model, and it is in the middle band.  Its answers are therefore a function of
-- the model /and/ the 'Math.LocalComputation.Policy.OrderPolicy', which is why
-- 'Spyderisk.Infer.Solver.Solve.defaultPolicy' being deterministic is load-bearing
-- rather than a convenience.
--
-- == The two measurements §5 asks for, alongside
--
-- §5.1 the completion — @schedule\/THE-TWO-COMPLETIONS-DIFFER@ — and §5.7
-- whether the lax interface should be metric —
-- @schedule\/THE-RETRACTION-IS-THE-ONE-EXPANSIVE-OPERATION@.
module Test.Infer.ScheduleSpec (tests) where

import Data.List (sort)
import qualified Data.Map.Strict as Map

import Math.LocalComputation.Algorithm.JunctionTree
  (Bag(..), JoinTree(..), buildJoinTreeWith)
import Math.LocalComputation.Policy
import Math.ValuationAlgebra
import Spyderisk.Likelihood.Impl.Carrier.Approx (Via, include, retract)
import Spyderisk.Likelihood.Impl.Carrier.Beta (Beta, betaEps)
import Spyderisk.Likelihood.Impl.Carrier.Factored
import Spyderisk.Likelihood.Impl.Carrier.Hybrid
import Spyderisk.Likelihood.Impl.Carrier.Pairwise
import Spyderisk.Likelihood.Impl.Carrier.Rates (Rates)
import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer
import Spyderisk.Infer.Solver.Solve
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Test.Harness
import qualified Test.Infer.Models as M
import qualified Test.Infer.Shapes as S

-- ---------------------------------------------------------------------------
-- The sweep

-- | The shapes, chosen so that the elimination order has something to choose
-- between: two of them are treewidth-1 or single-bag and are here as the
-- controls that must come out invariant for every carrier.
nets :: [(String, S.ProbNet)]
nets =
  [ ("layered-3x3", S.layered 3 3)
  , ("layered-4x2", S.layered 4 2)
  , ("binTree-4",   S.binTree 4)
  , ("diamonds-3",  S.diamonds 3)
  , ("fanIn-4",     S.fanIn 4)         -- one bag: no freedom at all
  , ("chain-6",     S.chain 6)
  , ("diamond",     snd (M.diamond 0.3))
  , ("nested",      snd (M.nestedDiamond 0.3))
  ]

-- | Five orders, all of them named rather than random, so that a number
-- recorded below can be reproduced.  Min-fill and its reverse are the blunt
-- pair; the three 'GivenOrder's are arbitrary in the sense that matters —
-- nothing about the model chose them.
orders :: S.ProbNet -> [OrderPolicy]
orders g = [ MinFill, ReverseMinFill
           , GivenOrder byNumber, GivenOrder (reverse byNumber)
           , GivenOrder interleaved ]
  where
    byNumber    = sort (allClasses g)
    interleaved = [ c | (i, c) <- zip [0 :: Int ..] byNumber, even i ]
                    ++ [ c | (i, c) <- zip [0 :: Int ..] byNumber, odd i ]

-- | Every class's answer, under one order, in a fixed class order.
answersOf :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
          => CarrierPolicy v -> OrderPolicy -> S.ProbNet -> [Double]
answersOf prep o g =
  Map.elems (resValues (runSolverOn
               (dagSolverWith "schedule" (SolvePolicy o ByJunctionTree) prep) g))

-- | __The quantity SI is about__: the largest disagreement between any two
-- schedules, at any class.  Zero is schedule invariance.
spreadOf :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
         => CarrierPolicy v -> S.ProbNet -> Double
spreadOf prep g = maximum
  [ maximum (0 : zipWith (\p q -> abs (p - q)) a b)
  | a <- runs, b <- runs ]
  where runs = [ answersOf prep o g | o <- orders g ]

-- | The measured spread of every shape, against what it was measured at.
sweep :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
      => String -> CarrierPolicy v -> [(String, Double)] -> IO ()
sweep what prep want = sequence_
  [ assertApproxWith 1e-9 (what ++ " on " ++ nm) w (spreadOf prep g)
  | (nm, g) <- nets
  , let w = maybe 0 id (lookup nm want) ]

-- | __The same sweep, recorded as an interval rather than as a digit.__
--
-- Every carrier above computes in exact rational-free arithmetic whose only
-- error is the floating-point one, so a golden number to 1e-9 pins something
-- real.  @'Via' 'Beta'@ does not: its operations run a __quadrature__
-- ("Math.Gaussian"), a spread of 0.25 is reached by amplifying its 1e-6
-- through a whole propagation, and a golden digit would pin one machine's
-- rounding rather than the carrier's behaviour.  What is worth pinning is the
-- __band__ — that a shape's spread is zero, or that it is a quarter — and this
-- states exactly that.
bandSweep :: (LikelihoodCalculationModelSemantics v, Val v ~ Double, Pop v ~ Int)
          => String -> CarrierPolicy v -> [(String, (Double, Double))] -> IO ()
bandSweep what prep want = sequence_
  [ assertBool (what ++ " on " ++ nm ++ ": " ++ show s
                     ++ " is outside " ++ show (lo, hi))
               (s >= lo && s <= hi)
  | (nm, g) <- nets
  , let (lo, hi) = maybe (0, 1e-9) id (lookup nm want)
  , let s = spreadOf prep g ]

-- ---------------------------------------------------------------------------
-- Distances, for §5.7

-- | A table's cells in domain order.
cells :: Tab P -> [Double]
cells t = [ unP (tabAt t (\v -> maybe 0 (c !!) (lookup v ix)))
          | c <- assignments (tabDom t) ]
  where ix = zip (map fst (tabDom t)) [0 :: Int ..]

-- | \(L^1\) distance between two tables on the same domain.  The candidate
-- @vDist@ of §5.7, and the right one: under it 'combine' by a factor with
-- cells in \([0,1]\) and 'marginalise' are both non-expansive, so if the
-- retraction were too, SI would follow from a per-step bound.
dL1 :: Tab P -> Tab P -> Double
dL1 t u = sum (zipWith (\a b -> abs (a - b)) (cells t) (cells u))

-- | The sup distance, for the completions, where what matters is how far one
-- cell can be out.
dSup :: Tab P -> Tab P -> Double
dSup t u = maximum (0 : zipWith (\a b -> abs (a - b)) (cells t) (cells u))

-- | A Boolean-frame table on two named classes, cells in domain order.
pairTab :: ClassId -> ClassId -> [Double] -> Tab P
pairTab i j xs = mkTab [(i, 2), (j, 2)] (\at -> P (xs !! (2 * at i + at j)))

-- ---------------------------------------------------------------------------

-- | The schedule-invariance sweep, and the two measurements that go with it.
--
-- Checks: that the five orders really do build different trees; that the exact
-- carrier is invariant under all of them; that an arbitrary order builds bags
-- no factor covers and is nevertheless answered rather than refused; that
-- 'Spyderisk.Likelihood.Impl.Carrier.Factored.Fac' and
-- 'Spyderisk.Likelihood.Impl.Carrier.Hybrid.Hyb' are invariant at width 1 and not in
-- between; that @'Via' 'Pair'@ is not invariant; that the two completions of a
-- 'Pair' differ materially; and that the retraction is the one operation that
-- is not non-expansive.
tests :: [Test]
tests =
  [ ("schedule/the-orders-build-different-trees", do
      -- The sweep's own precondition.  Without this every result below would
      -- be consistent with the orders having been silently ignored -- and
      -- 'GivenOrder' does drop classes no factor mentions, so that is a real
      -- possibility rather than a pedantic one.
      sequence_
        [ assertBool (nm ++ " has more than one tree") (treesOf g > 1)
        | (nm, g) <- nets, nm /= "fanIn-4" ]
      -- and the control: a model whose factors form a single clique has no
      -- freedom, so its one tree is not evidence of anything going wrong
      assertEqual "fanIn-4 has exactly one" 1 (treesOf (S.fanIn 4)))

  , ("schedule/THE-EXACT-CARRIER-IS-SCHEDULE-INVARIANT", do
      -- The calibration, on harder shapes than
      -- @policy/THE-ORDER-DOES-NOT-CHANGE-THE-ANSWER@ uses.  V5 is a theorem
      -- for Tab, so a failure here would be a bug in the propagation and not a
      -- fact about approximation -- which is exactly what makes it the control
      -- for every measurement below.
      sweep "Tab P" (id :: CarrierPolicy (Tab P)) [])

  , ("schedule/AN-ARBITRARY-ORDER-STILL-RUNS-AND-STILL-AGREES", do
      -- A defect this sweep found, and the reason the calibration above is not
      -- vacuous.  A clique of the triangulated graph need not be any factor's
      -- domain: under these orders binTree-4 gets bags with no factors at all
      -- and layered-4x2 gets bags whose label its factors do not cover.  The
      -- valuation there is vacuous on the missing variables, and Shenoy-Shafer
      -- would extend it by the neutral element before projecting.
      --
      -- 'Math.LocalComputation.Algorithm.JunctionTree.propagate' intersects the
      -- separator with what is actually present, which computes the same thing
      -- -- see its header.  Before that it marginalised onto a domain the value
      -- did not have, and every carrier here rejects that: a CRASH on a
      -- legitimate policy.
      let g  = S.binTree 4
          fs = Map.elems (factorsOfNetwork g) :: [Tab P]
          treeUnder o = buildJoinTreeWith (widthDecomp o (map vDomain fs)) fs
          bagsUnder o = Map.elems (jtBags (treeUnder o))
          covered b   = foldr domUnion (domEmpty) (map vDomain (bagFactors b))
          uncovered b = not (bagLabel b `domSubset` covered b)
          byNumber    = orders g !! 2
          interleaved = orders g !! 4
      assertBool "some bag's label is wider than its factors"
                 (any uncovered (bagsUnder byNumber))
      assertBool "and under another order some bag has no factors at all"
                 (any (null . bagFactors) (bagsUnder interleaved))
      -- and both are answered, and answered correctly
      sequence_
        [ assertApproxWith 1e-9 (show o ++ " at class " ++ show i) a b
        | o <- [byNumber, interleaved]
        , (i, a, b) <- zip3 [0 :: Int ..]
            (answersOf (id :: CarrierPolicy (Tab P)) MinFill g)
            (answersOf (id :: CarrierPolicy (Tab P)) o g) ])

  , ("schedule/WIDTH-1-IS-SCHEDULE-INVARIANT", do
      -- The width-1 carriers, and the one place SI holds for a lax carrier.
      --
      -- The argument, and it is a proof rather than a measurement: at width 1
      -- every part is a single variable, so the parts touching the eliminated
      -- variable v are all on {v} alone, they combine to a factor on {v}, and
      -- summing v out leaves a SCALAR.  No part on any other variable is ever
      -- created or touched.  So the whole computation is a product of
      -- independent per-variable sums, which no order can permute into a
      -- different answer.  Hyb 1 is the same statement through Rates, whose
      -- retraction is also one number per class.
      --
      -- Note what this does NOT say: Fac 1's answers are wrong by 0.2 to 0.25
      -- on these shapes (@solve/factored-width-1-destroys-the-gate@).  It is
      -- the least faithful carrier here and one of the two lawful ones.
      sweep "Fac 1" (facAt (Width 1) :: CarrierPolicy (Fac P)) []
      sweep "Hyb 1" (hybAt (Width 1) :: CarrierPolicy (Hyb Rates)) [])

  , ("schedule/THE-FACTORED-CARRIER-IS-NOT-SCHEDULE-INVARIANT-IN-BETWEEN", do
      -- The finding.  Recorded per width and per shape, as numbers, so that a
      -- change to the carrier fails this rather than passing it.
      --
      -- Which shapes divergence appears on moves with the width and is NOT
      -- monotone in it -- diamonds-3 is invariant at widths 2 and 4 and
      -- diverges by a quarter at 3.  That is the same non-monotonicity the
      -- mini-bucket i-bound has (@eliminate/AND-THE-APPROXIMATION-IS-IN-THE-
      -- SCHEDULE-NOT-THE-ALGEBRA@), and for the same reason: a width is a
      -- budget, and where the budget binds is a fact about the schedule.
      sweep "Fac 2" (facAt (Width 2) :: CarrierPolicy (Fac P))
            [ ("layered-3x3", 9.375e-2), ("binTree-4", 0.1875) ]
      sweep "Fac 3" (facAt (Width 3) :: CarrierPolicy (Fac P))
            [ ("binTree-4", 6.25e-2), ("diamonds-3", 0.25) ]
      sweep "Fac 4" (facAt (Width 4) :: CarrierPolicy (Fac P))
            [ ("layered-3x3", 1.5625e-2), ("layered-4x2", 0.125)
            , ("binTree-4", 6.25e-2) ])

  , ("schedule/THE-HYBRID-CARRIER-IS-NOT-EITHER", do
      -- The other width-bounded carrier, failing in the same band and by
      -- comparable amounts -- which says the failure belongs to the width
      -- rather than to either carrier's representation.
      sweep "Hyb 4" (hybAt (Width 4) :: CarrierPolicy (Hyb Rates))
            [ ("layered-3x3", 0.123046875), ("layered-4x2", 0.1875)
            , ("binTree-4", 6.25e-2), ("diamonds-3", 0.25) ])

  , ("schedule/VIA-PAIR-IS-NOT-SCHEDULE-INVARIANT", do
      -- The direct implementor, and the case §2.6 was written for.  It
      -- retracts after every operation, so it diverges on every shape with a
      -- gate of arity 2 and a tree to choose between; a chain and a single-bag
      -- model leave it nothing to be inconsistent about.
      sweep "Via Pair" (id :: CarrierPolicy (Via Pair))
            [ ("layered-3x3", 2.8613681115515543e-2)
            , ("layered-4x2", 3.7247294201179004e-2)
            , ("binTree-4",   1.9847194770081178e-2)
            , ("diamonds-3",  6.749757866550465e-2)
            , ("diamond",     1.3104947115500643e-2)
            , ("nested",      6.365438644990754e-2) ])

  , ("schedule/VIA-BETA-IS-NOT-SCHEDULE-INVARIANT", do
      -- The copula carrier's tolerance, measured rather than chosen,
      -- and it is the LARGEST in the tree: 0.281 on layered-3x3, against 0.25
      -- for the width-bounded carriers and 0.067 for @Via Pair@.
      --
      -- That is the price of the summary.  This carrier retracts to a
      -- two-parameter family per class plus a copula, so every marginalisation
      -- re-chooses a joint; the more the summary commits to, the further two
      -- schedules' commitments can drift apart.  Its answers are therefore a
      -- function of the model AND the 'OrderPolicy', and both must be reported
      -- --- which is what 'betaEps' says at the type level.
      --
      -- The two invariant shapes are the two with nothing to choose: a chain
      -- has one tree per order, and the diamond's single gate leaves the
      -- retraction nowhere to differ.  @fanIn-4@ is a single bag.
      --
      -- __This row is the slow one in the suite__, about twelve seconds of it
      -- on layered-3x3 alone: the reference includes through
      -- 'Math.LocalComputation.Copula.copulaJoint', which is a rectangle
      -- probability per cell and a quadrature per rectangle.  It is kept whole
      -- rather than trimmed to the cheap shapes so that the row is comparable,
      -- shape for shape, with every row above it.
      bandSweep "Via Beta" (id :: CarrierPolicy (Via Beta))
            [ ("layered-3x3", (0.22,   0.34))
            , ("layered-4x2", (1.0e-2, 1.7e-2))
            , ("binTree-4",   (0.15,   0.24))
            , ("diamonds-3",  (1.5e-2, 2.4e-2))
            , ("nested",      (4.0e-3, 7.0e-3)) ]
      -- and the tolerance the carrier claims covers what was measured
      assertBool ("betaEps " ++ show betaEps ++ " covers the sweep")
                 (betaEps >= 0.281))

  , ("schedule/BETA-UNDER-FORWARD-ORDER", do
      -- Whether a causal, parents-first schedule
      -- ('Spyderisk.Infer.forwardWith') is kinder to
      -- @Via Beta@ than min-fill. The tempting theory: a class is retracted
      -- only once its own causes are already folded in, so the completion at
      -- each step has less to guess. Measured, and the theory is wrong.
      --
      -- Against the exact answer ('Tab' @P@, order-invariant by V5), the mean
      -- per-class error under the forward order is never smaller than under
      -- min-fill, and strictly larger on every shape the two orders actually
      -- disagree on -- 30% larger on @layered-3x3@, the shape both carriers'
      -- worst case lives on. Where the shape gives the order nothing to
      -- choose (@diamonds-3@, @fanIn-4@, @chain-6@, @diamond@, @nested@) the
      -- two coincide, as they must.
      --
      -- __Why the theory fails.__ @Via Beta@\'s 'combine' and 'marginalise'
      -- always go through the dense-table round trip -- every step retracts,
      -- disjoint or not, whichever order is chosen. The closed forms that
      -- would make an early disjoint combination cheap and exact rather than
      -- retracted (@betaProduct@, @betaRestrict@,
      -- "Spyderisk.Likelihood.Impl.Carrier.Beta") are proved correct on their own
      -- but are not wired into a 'ValuationAlgebra' instance the solver
      -- dispatches to, so no order gets their benefit today.
      let meanErr a b = sum ds / fromIntegral (length ds)
            where ds = Map.elems (Map.intersectionWith (\x y -> abs (x - y)) a b)
          exactOf g = resValues (runSolverOn (junctionTree @(Tab P)) g)
          fwdOf   g = resValues (runSolverOn (forward @(Via Beta)) g)
          mfOf    g = resValues (runSolverOn (junctionTree @(Via Beta)) g)
          meansOf g = (meanErr (exactOf g) (fwdOf g), meanErr (exactOf g) (mfOf g))
      sequence_
        [ assertBool (nm ++ ": forward's mean error " ++ show mFwd
                          ++ " is not worse than min-fill's " ++ show mMf)
                     (mFwd >= mMf - 1e-9)
        | (nm, g) <- nets
        , let (mFwd, mMf) = meansOf g ]
      let (mFwd0, mMf0) = meansOf (S.layered 3 3)
      assertBool "layered-3x3: forward is measurably worse, not merely tied"
                 (mFwd0 > mMf0 + 1e-2))

  , ("schedule/THE-TWO-COMPLETIONS-DIFFER", do
      -- Two completions of the SAME retained information: the Bahadur sum and
      -- the pairwise product.  If they differ materially then "completion" is
      -- a real carrier-level freedom, not a detail of a width policy.
      --
      -- They differ by 0.5 on a three-class joint whose truth is 0.5 -- the
      -- same order as the quantity -- so the answer is yes.
      let ([_, b, c, d], g) = M.diamond 0.5
          whole   = combineAll (Map.elems (factorsOfNetwork g)) :: Tab P
          joint3  = marginalise (domain [b, c, d]) whole
          joint2  = marginalise (domain [b, c])    whole
          p3      = retract joint3 :: Pair
          p2      = retract joint2 :: Pair
      -- on two classes the moments ARE the joint, so nothing is completed and
      -- the two must agree exactly.  The calibration.
      assertApproxWith 1e-12 "two classes: nothing to complete"
                       0 (dSup (pairBahadur p2) (pairProduct p2))
      -- on three they do not, and the difference is not small
      assertApproxWith 1e-9 "three classes: the completions differ"
                       0.5 (dSup (pairBahadur p3) (pairProduct p3))
      -- and it is the product form that is wrong here: B = C = D, which the
      -- Bahadur sum reproduces exactly
      assertApproxWith 1e-9 "Bahadur is exact on this one"
                       0 (dSup joint3 (pairBahadur p3))
      assertApproxWith 1e-9 "the product form is not"
                       0.5 (dSup joint3 (pairProduct p3))
      -- on the AND gate neither is right, and they disagree about how to be
      -- wrong: 0.25 against 0.333
      let pg = retract (factorOfNode g d :: Tab P) :: Pair
      assertApproxWith 1e-9 "Bahadur on the gate"
                       0.25 (dSup (factorOfNode g d) (pairBahadur pg))
      assertApproxWith 1e-9 "the product form on the gate"
                       (1/3) (dSup (factorOfNode g d) (pairProduct pg)))

  , ("schedule/THE-RETRACTION-IS-THE-ONE-EXPANSIVE-OPERATION", do
      -- If a lax carrier supplied a distance and every operation were
      -- non-expansive, two
      -- schedules differing in k steps would differ by at most k*eps and SI
      -- would be an equation rather than an experiment.
      --
      -- Under L1 the algebra's own operations are non-expansive: combination
      -- by a factor with cells in [0,1] contracts, and marginalisation is
      -- exactly tight.  The RETRACTION is not: it is expansive with a constant
      -- of 2 on two classes, and the 2 is the number of classes whose coupling
      -- it drops.  So the metric route does not close, and it fails at
      -- precisely the one operation that is a carrier's own.
      let [x, y]  = take 2 (allClasses (S.chain 2))
          t0      = pairTab x y [1, 0, 0, 0]
          td e    = pairTab x y [1 - e, 0, 0, e]
          ratio f e = dL1 (f t0) (f (td e)) / dL1 t0 (td e)
          sigFac  = facExpand . facRetract (Width 1)
          sigRate = include . (retract :: Tab P -> Rates)
      sequence_
        [ do assertApproxWith 1e-6 ("Fac 1 at " ++ show e)  (2 - e) (ratio sigFac e)
             assertApproxWith 1e-6 ("Rates at " ++ show e)  (2 - e) (ratio sigRate e)
        | e <- [1e-1, 1e-2, 1e-3] ]
      -- the two summaries have the same constant because they are the same
      -- map: one marginal per class, and no coupling
      assertApproxWith 1e-12 "and they are the same map"
                       0 (dL1 (sigFac (td 0.1)) (sigRate (td 0.1)))
      -- while combine and marginalise stay inside the bound
      let h = pairTab x y [0.7, 0.3, 0.2, 0.8]
      assertBool "combination is non-expansive"
                 (ratio (combine h) 1e-2 <= 1 + 1e-12)
      assertBool "marginalisation is non-expansive"
                 (ratio (marginalise (domSingleton x)) 1e-2 <= 1 + 1e-12))
  ]

-- | How many distinct trees this model's five orders build.  One means the
-- model constrains the decomposition completely and no measurement over it can
-- say anything about a schedule.
treesOf :: S.ProbNet -> Int
treesOf g = length (nubOn [ wdCliques (widthDecomp o (map vDomain fs))
                          | o <- orders g ])
  where
    fs = Map.elems (factorsOfNetwork g) :: [Tab P]
    nubOn = foldr (\c acc -> if c `elem` acc then acc else c : acc) []
