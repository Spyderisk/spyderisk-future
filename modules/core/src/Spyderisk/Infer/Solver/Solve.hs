{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | __The composite.__  Every cycle unrolled to its least fixpoint, and the
-- resulting DAG propagated by a DAG solver.
--
-- @
--   factorsOfNetwork   the model becomes one factor per node        (LikelihoodCalculationModelSemantics)
--   unroll             every cycle replaced by layered copies       (no algebra)
--   the whole          propagated                                   (a DAG solver)
-- @
--
-- Unrolling ("Spyderisk.Infer.Solver.Unroll") needs no algebra at all — it is a
-- graph transformation, done once before any carrier is consulted.  What
-- remains is acyclic by construction, so the only choice left is the DAG
-- solver: 'ValuationAlgebra' is all it needs.
--
-- __What this subsumes.__
--
-- @
--                   cycles by     DAG solver      carrier
--   old Forward     ancestors only demand-driven   any
--   Java Spyderisk  NONE (global iteration)         Fac w=1 × Poss
--   here            unrolling      junction tree    any
-- @
--
-- The Java system is this algorithm with a degenerate condensation, which
-- costs it a factor of the model's depth.  That is a __policy__ here and not a
-- separate implementation:
-- @'kleeneWith' ('Math.LocalComputation.Policy.flatDep' …)@ is that row, and
-- @'kleeneWith' ('Math.LocalComputation.Policy.depDecomp' …)@ is the one below
-- it — a wholly separate architecture, for the carriers that can iterate
-- instead; see 'Spyderisk.Infer.kleeneFlat'.
--
-- __Where the dials are.__  'SolvePolicy' — the order to triangulate by, and
-- which DAG solver to run — is plain data passed at the call site, built from
-- "Math.LocalComputation.Policy" and dispatched through
-- "Math.LocalComputation.Algorithm".  Min-fill and the junction tree is what
-- the no-policy entry points use.  A carrier with a dial
-- of its own — there is one, the factored carrier's width — is served by
-- 'CarrierPolicy', a second and independent argument.
module Spyderisk.Infer.Solver.Solve
  ( -- * Turning a model into factors
    factorsOfNetwork
  , factorOfNode
    -- * Checking the model against the carrier
  , widthExceeded
  , solveWidth
  , modelDomains
  , droppedCauses
    -- * The policy
  , SolvePolicy(..)
  , DagAlg(..)
  , defaultPolicy
  , marginalsUnder
  , CarrierPolicy
    -- * Solving
  , solveAllWithCarrier
  , solveAllHugin
  , solveAllIdempotent
    -- * The other architecture
  , kleeneWith
  , kleeneCondensed
    -- * The value architecture
  , tripleAll
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.LocalComputation.Algorithm.Condense
import Math.LocalComputation.Algorithm.Kleene (Beliefs, kleeneValues)
import Math.LocalComputation.Algorithm
import Math.Lattice (IdempotentValuation)
import Math.LocalComputation.Divisible (DivisibleValuation)
import Math.LocalComputation.Idempotence (IdempotentCombination)
import Math.LocalComputation.Policy
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer.Solver.Unroll (unroll)
import Spyderisk.Likelihood.API.Gate (gatePop)
import Spyderisk.Likelihood.API.GateEval (GateEval(..))
import Spyderisk.Vocab.Population (Population)
import Math.ValuationAlgebra
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics

-- ---------------------------------------------------------------------------
-- The model becomes factors

-- | One node's factor: its prior if exogenous, its gate if not.
--
-- This is the whole of the model boundary.  Note what it does /not/ produce: a
-- conditional distribution, a function, or anything with a direction.  The
-- arrow survives inside the factor's rows and nowhere in its type, which is
-- what frees the solvers to schedule as they please.
factorOfNode :: LikelihoodCalculationModelSemantics v => Network (Val v) (Pop v) -> ClassId -> v
factorOfNode net a = case specOf net a of
  Input n v -> priorOf a n v
  Gated g   -> gateFactor (parentsOf net a) a g

-- | Every node's factor, keyed by node.
--
-- How a parent's count spreads over the child instances is fixed by each
-- edge's arity; see 'Spyderisk.Likelihood.Impl.Carrier.driven'.
factorsOfNetwork :: LikelihoodCalculationModelSemantics v
                 => Network (Val v) (Pop v) -> Map ClassId v
factorsOfNetwork net =
  Map.fromList [ (a, factorOfNode net a) | a <- allClasses net ]


-- | __The domains the factors will have__, without building any of them.
--
-- One per class: a gate's is its parents and itself, a prior's is itself alone
-- — and an exogenous class with parents gets the prior's, which is the
-- 'droppedCauses' situation and has to be mirrored here or the width would be
-- computed for a model that is not the one solved.
--
-- No carrier appears, which is the point: a width is a fact about the /shape/
-- of the model, so it can be asked before deciding what to run it with.
modelDomains :: Network val pop -> [Domain]
modelDomains net =
  [ if isInput net a then domain [a] else domain (a : parentsOf net a)
  | a <- allClasses net ]

-- | __The width the run will actually need__, along the route 'solveAllWithCarrier'
-- takes: unroll every cycle, then triangulate under the policy's order.
--
-- The number is the largest bag's __size__, which is the exponent in every
-- exact carrier's cost, and it is the same number
-- 'Math.LocalComputation.Algorithm.JunctionTree.treeWidth' reports for the tree
-- that is subsequently built — pinned by
-- @guard\/THE-PREDICTION-IS-THE-TREE-THAT-GETS-BUILT@.
--
-- Costs a triangulation and no algebra at all: __no factor is ever
-- constructed__, so this is answerable for a model far too large to run.
-- Carrier-parameterised only because unrolling needs 'vNoFire' to pin the
-- constants below a cycle's first level.
solveWidth :: forall v. LikelihoodCalculationModelSemantics v
           => SolvePolicy -> Network (Val v) (Pop v) -> Int
solveWidth p net = wdWidth (widthDecomp (spOrder p) (modelDomains net'))
  where (net', _) = unroll (vNoFire @v) net

-- | __Is this width below what the model needs?__  The third guard.
--
-- @Just (bound, needed)@ says the run will approximate and by how much room it
-- misses; 'Nothing' says the width does not bind and the answer will be the
-- exact one.  The width to ask about is whichever dial is being set — the
-- mini-bucket i-bound in a 'SolvePolicy', or a carrier's own
-- ('Math.LocalComputation.Carrier.Factored.facAt',
-- 'Math.LocalComputation.Carrier.Hybrid.hybAt') — since both are counts of
-- variables in the same convention.
--
-- __'Nothing' is a guarantee and 'Just' is not.__  A width that does not bind
-- gives the exact answer, because no bucket is ever split.  A width that binds
-- says buckets /are/ split and says nothing about whether that costs anything:
-- on a layered model of disjunctions, splitting loses nothing and the answer
-- comes out exact at a width of 1
-- (@guard\/A-WIDTH-THAT-DOES-NOT-BIND-IS-THE-EXACT-ANSWER@).  How much a
-- binding width costs is not a function of the shortfall either, and for
-- 'Math.LocalComputation.Carrier.Factored.Fac' it is not even monotone in it
-- (@schedule\/THE-FACTORED-CARRIER-IS-NOT-SCHEDULE-INVARIANT-IN-BETWEEN@).  So
-- this reports /whether the run approximates/, which is what a caller cannot
-- otherwise find out without running twice.
widthExceeded :: forall v. LikelihoodCalculationModelSemantics v
              => Width -> SolvePolicy -> Network (Val v) (Pop v)
              -> Maybe (Int, Int)
widthExceeded (Width w) p net
  | w < needed = Just (w, needed)
  | otherwise  = Nothing
  where needed = solveWidth @v p net

-- | __Which classes have causes the solver will ignore.__
--
-- An input carries a prior, and 'factorOfNode' turns it into a factor on that
-- class alone.  If the graph /also/ gives it parents, those edges are
-- mentioned by no factor and the relation is silently discarded: the class is
-- whatever prior the caller supplied, and the model's statement that something
-- causes it has no effect on any answer.
--
-- A network that "Spyderisk.Infer.Solver.Translate" builds from a causal model
-- never has one: every class with an incoming edge is derived
-- ('Spyderisk.Model.System.derivedClasses').  The guard is for networks built
-- by hand, and "Spyderisk.Infer" runs it on every solve, reporting a
-- 'Spyderisk.Infer.DroppedCauses' warning, so that a model that is not the one
-- written down is never answered in silence.  Checked by
-- @translate\/no-generated-class-is-an-input-with-parents@ and
-- @infer\/THE-GUARDS-RUN-AS-PART-OF-THE-SOLVE@.
droppedCauses :: Network val pop -> [ClassId]
droppedCauses net =
  [ a | a <- allClasses net, isInput net a, not (null (parentsOf net a)) ]

-- | The population a class declares: its prior's if exogenous, its gate's if
-- not.
--
-- Needed wherever an answer is read back out, because a factor carries a frame
-- and not a model — see 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.readAt'.
popOfClass :: Network val pop -> ClassId -> pop
popOfClass net a = case specOf net a of
  Input n _ -> n
  Gated g   -> gatePop g

-- ---------------------------------------------------------------------------
-- The policy

-- | Which DAG solver runs over the acyclic skeleton.
--
-- The three answer the same question and only 'ByMiniBucket' carries a
-- 'Width', which is the point: an approximation knob exists exactly where an
-- approximate algorithm is named, and choosing an exact solver leaves nowhere
-- to put one.  Checked by
-- @policy\/THE-THREE-DAG-SOLVERS-AGREE-WHERE-THE-WIDTH-DOES-NOT-BIND@.
data DagAlg
  = ByJunctionTree
    -- ^ 'Math.LocalComputation.Algorithm.JunctionTree' — exact, and every class's
    -- answer from two passes.  The default.
  | ByElimination
    -- ^ 'Math.LocalComputation.Algorithm.VarElim' — exact, and one elimination per
    -- class, so \(n\) times the cost for the same map.  Here as the
    -- independent implementation that keeps the junction tree honest.
  | ByMiniBucket Width
    -- ^ 'Math.LocalComputation.Algorithm.MiniBucket' — approximate above the given
    -- width, exact at or above the model's own.
  | ByLazy TreeShape
    -- ^ 'Math.LocalComputation.Algorithm.Lazy' --- exact, the junction tree's
    -- schedule and answer, with each bag's potential left as the set of
    -- factors assigned to it.  Its knob is the /shape/ of the tree and not a
    -- width: an approximation knob would have no meaning on an exact
    -- algorithm, where a 'TreeShape' only rewires it.
  | ByBinaryTree
    -- ^ 'Math.LocalComputation.Algorithm.JunctionTree' over a
    -- 'Math.LocalComputation.Policy.binaryJoinTree' --- Shenoy--Shafer
    -- unchanged, on a tree where no bag has more than three neighbours, so a
    -- bag of degree \(k\) costs \(O(k)\) combinations rather than
    -- \(O(k^2)\).
  | ByJoinGraph Width Budget ConnectPolicy
    -- ^ 'Math.LocalComputation.Algorithm.IJGP' — the same bucket split kept as
    -- a graph and iterated for the given number of rounds.  Approximate below
    -- the model's own width and exact at or above it, where the graph is a
    -- tree and the rounds only have to reach across it.
    --
    -- Three fields because it has three choices and none is derivable from the
    -- others: how wide a cluster may be, how long to iterate, and how the
    -- pieces of a split bucket are rejoined.  The last is a modelling decision
    -- --- see 'Math.LocalComputation.Policy.ConnectPolicy'.
  deriving (Eq, Show)

-- | __The calculator's policy: plain data, passed at the call site.__
--
-- Two fields, and they are independent — the order decides the /cost/ of an
-- exact answer, the solver decides /which/ answer.  Neither is a property of
-- the carrier or of the model, which is why neither is a type parameter, and
-- why this record stays the same data whatever it is run over.  A dial that
-- /is/ a property of the carrier — the factored carrier's width — is a
-- 'CarrierPolicy' and travels beside this rather than inside it.
--
-- What is deliberately __not__ here: the cycle treatment.  'solveAllWithCarrier'
-- always unrolls, unconditionally — which is a __modelling__ decision about
-- what an edge means, not a dial on one algorithm.
--
-- Also not here: the 'DepDecomp'.  It is 'kleeneWith' 's policy, for the
-- wholly separate iterative architecture.
data SolvePolicy = SolvePolicy
  { spOrder :: OrderPolicy
    -- ^ How to triangulate.  By V5 this changes the cost and not the answer.
  , spDag   :: DagAlg
    -- ^ Which solver runs over the result.
  } deriving (Eq, Show)

-- | Min-fill and the junction tree: exact, and the cheapest exact route here.
--
-- What every no-policy entry point uses, and what the guard checks
-- ("Test.Infer.GuardSpec") ask 'solveWidth' and 'widthExceeded' about.
defaultPolicy :: SolvePolicy
defaultPolicy = SolvePolicy MinFill ByJunctionTree

-- | __The carrier's own policy: how each model-boundary factor is prepared.__
--
-- 'SolvePolicy' says how the /algorithms/ are run and is the same data
-- whatever the carrier is.  A carrier may have a dial of its own, and one
-- does: "Math.LocalComputation.Carrier.Factored" stores its width in every
-- valuation, so the width of a run is chosen by preparing the factors with
-- 'Math.LocalComputation.Carrier.Factored.facAt'.  That is a function of the
-- carrier's own type and could not be a field of 'SolvePolicy' without making
-- the policy carrier-typed, so it is a separate argument.
--
-- It is applied to each factor as it leaves the model boundary and before any
-- algorithm sees it, so one dial covers the whole run.  @id@ is \"whatever the
-- carrier does by default\", which is what the entry points without a carrier
-- policy pass.
type CarrierPolicy v = v -> v

-- | Every variable's marginal from a factor collection, under a policy.
--
-- The one place a 'SolvePolicy' is interpreted.  The decomposition is built
-- once here, from the factors' domains, and handed to whichever algorithm the
-- policy names — which is the whole reason 'WidthDecomp' is factor-free.
marginalsUnder :: ValuationAlgebra v => SolvePolicy -> [v] -> Map VarId v
marginalsUnder p fs = case spDag p of
  ByJunctionTree -> runAlg @JunctionTree wd fs
  ByElimination  -> runAlg @VarElim      wd fs
  ByMiniBucket w -> runAlg @MiniBucket   (wd, w) fs
  ByLazy shape   -> runAlg @Lazy         (shapeTree shape wd) fs
  ByBinaryTree   -> runAlg @JunctionTree (binaryJoinTree wd) fs
  -- The one branch that does not triangulate: a join graph is built by
  -- bucket elimination under the same order, and 'wd' is never forced.
  ByJoinGraph w b cp ->
    runAlg @IJGP (joinGraphDecomp cp (spOrder p) w (map vDomain fs), b) fs
  where
    wd = widthDecomp (spOrder p) (map vDomain fs)

-- ---------------------------------------------------------------------------
-- Solving

-- | __The least-fixpoint answer, exactly, in any semiring.__
--
-- Unroll every cycle ("Spyderisk.Infer.Solver.Unroll") and solve the resulting
-- DAG under the given policy and carrier policy, reading each class off its
-- top level.
--
-- This is the semantics a Spyderisk model actually has: an edge is a
-- /possible/ cause, and no real causal chain uses the same event twice, so
-- @A → B@ together with @B → A@ does not make @A → B → A@ a way for @A@ to
-- happen.
--
-- The value meaning \"does not fire\" comes from
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.vNoFire'; the unrolling needs it to pin
-- the constants below its first level.
--
-- The carrier is ambiguous in the signature (@Val@ and @Pop@ are not
-- injective), so it is always given by type application at the call site —
-- see 'Spyderisk.Infer.dagSolverWith', the only caller.
--
-- __The policy is applied after unrolling__, and it has to be: unrolling
-- replaces the network, so a decomposition of the original would describe a
-- graph that no longer exists.  That is why the policy names /how/ to
-- triangulate rather than carrying a 'WidthDecomp' outright.
--
-- Unrolling leaves an acyclic network, which is exactly the DAG solver's
-- precondition.  The factors still go out in condensation's topological
-- order rather than in class-number order: a lax carrier's answer can depend
-- on the order factors are combined in (that dependence is what schedule
-- invariance measures — see "Test.Infer.ScheduleSpec"), and topological order
-- is the one every other route here uses.
solveAllWithCarrier :: forall v. LikelihoodCalculationModelSemantics v
                    => CarrierPolicy v
                    -> SolvePolicy
                    -> Network (Val v) (Pop v)
                    -> Map ClassId (Val v)
solveAllWithCarrier prep p = solveAllBy @v prep (marginalsUnder p)

-- | __The HUGIN route.__  'solveAllWithCarrier' with
-- 'Math.LocalComputation.Algorithm.Hugin' in place of the 'SolvePolicy' \'s
-- algorithm, which is why it takes an 'OrderPolicy' and not a 'SolvePolicy':
-- HUGIN has no 'DagAlg' to choose and no width to bound, so the order is the
-- whole of its policy.
--
-- __Separate from 'marginalsUnder' rather than a fourth branch of it, and that
-- is the type system's doing.__  'marginalsUnder' promises an answer for any
-- 'ValuationAlgebra'; HUGIN needs 'DivisibleValuation', which most carriers
-- here do not have.  Adding it as a case would push that constraint onto every
-- caller of every DAG algorithm, so it lives beside them instead — the same
-- shape 'kleeneWith' takes for the same reason.
solveAllHugin :: forall v. (LikelihoodCalculationModelSemantics v, DivisibleValuation v)
              => CarrierPolicy v
              -> OrderPolicy
              -> Network (Val v) (Pop v)
              -> Map ClassId (Val v)
solveAllHugin prep op = solveAllBy @v prep
  (\fs -> runAlg @Hugin (widthDecomp op (map vDomain fs)) fs)

-- | __The idempotent route.__  'solveAllHugin' 's mirror: the same in-place
-- architecture over the carriers that absorb instead of the one that divides,
-- and beside 'marginalsUnder' for the same typing reason — its constraint is
-- 'IdempotentCombination', which @Tab P@ does not satisfy, and making it a
-- branch would push that onto every caller of every DAG algorithm.
--
-- It takes a 'TreeShape' as well as an 'OrderPolicy' because the saving it
-- shares with HUGIN is at a clique of high degree, which is what the binary
-- shape also addresses; the two compose and neither implies the other.
solveAllIdempotent :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentCombination v)
                   => CarrierPolicy v
                   -> TreeShape
                   -> OrderPolicy
                   -> Network (Val v) (Pop v)
                   -> Map ClassId (Val v)
solveAllIdempotent prep shape op = solveAllBy @v prep
  (\fs -> runAlg @IdempotentArch
            (shapeTree shape (widthDecomp op (map vDomain fs))) fs)

-- | The route both of the above take, with the marginals left open.
--
-- Unroll, take the factors in condensation's topological order, hand them to
-- whichever algorithm was named, and read each class off its top level.  Only
-- the middle step differs between the architectures, so only the middle step
-- is a parameter.
solveAllBy :: forall v. LikelihoodCalculationModelSemantics v
           => CarrierPolicy v
           -> ([v] -> Map ClassId v)
           -> Network (Val v) (Pop v)
           -> Map ClassId (Val v)
solveAllBy prep marginals net = Map.map (\top -> answers Map.! top) tops
  where
    (net', tops) = unroll (vNoFire @v) net
    fmap'        = Map.map prep (factorsOfNetwork net')
    at a         = Map.findWithDefault
                     (error ("Spyderisk.Infer.Solver.Solve: no factor for " ++ show a))
                     a fmap'
    fs           = [ case c of
                        AcyclicComp a -> at a
                        CyclicComp  _ -> error
                          "Spyderisk.Infer.Solver.Solve.solveAllBy: the \
                          \unrolled network still has a cycle.  That is a bug in \
                          \Alg.Unroll, not in the model."
                    | c <- condense (allClasses net') (parentsOf net') ]
    answers      = Map.mapWithKey (\a v -> readAt v a (popOfClass net' a))
                                   (marginals fs)

-- ---------------------------------------------------------------------------
-- The other architecture

-- | __The belief architecture, under a decomposition and a budget.__
--
-- One valuation per class, swept to a least fixpoint,
-- 'Math.LocalComputation.Algorithm.Kleene' over the components the policy names.
--
-- Every class starts at the value that means "known not to fire"
-- ('Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.vNoFire' — 'Spyderisk.Likelihood.Impl.Value.SemiOrdinal.LNegligible',
-- or @0@), because the iteration's floor is a modelling notion and not a
-- lattice one; see 'Math.LocalComputation.Algorithm.Kleene.kleene'.
--
-- __How it differs from 'solveAllWithCarrier'.__  Both compute the same least
-- fixpoint; this one reaches it by iterating instead of unrolling, so it
-- needs no 'Domain' enumeration and handles a component of any size in one
-- sweep per iteration.  In exchange it is available only for carriers
-- claiming 'Math.ValuationAlgebra.IdempotentValuation', which is to say only
-- for idempotent semirings — 'solveAllWithCarrier' has no such restriction.
--
-- Its correctness rests on two conditions, and they are not formalities:
--
--   * a __totally ordered idempotent__ semiring, so that per-class beliefs
--     lose nothing (the threshold decomposition — see
--     "Test.Infer.ArchitectureSpec");
--   * a __monotone__ model.  A negated edge breaks the ascent's floor: the
--     iteration starts at "does not fire", where a negated parent reads as
--     fully true, so under a disjunction the child fires on the first sweep and
--     a join-ascent never takes it back.  The reference model has __eleven__
--     such edges, and "Spyderisk.Infer.Solver.Polarity" is where to ask.
--     @polarity\/AND-IT-IS-WHAT-THE-FIXPOINT-ROUTE-WAS-MISSING@ measures the
--     damage and the repair.
--
-- The carrier is ambiguous in the signature (@Val@ and @Pop@ are not
-- injective), so it must be given by type application:
-- @kleeneWith \@(Tab Poss) (flatDep (allClasses net), Budget 100) net@.
kleeneWith :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentValuation v)
           => (DepDecomp, Budget)
           -> Network (Val v) (Pop v)
           -> Either (Map ClassId (Val v)) (Map ClassId (Val v))
kleeneWith pol net =
  either (Left . readOut) (Right . readOut)
         (runAlg @Kleene @v pol (factorsOf, start))
  where
    fs :: Map ClassId v
    fs          = factorsOfNetwork net
    factorsOf a = maybe [] (: []) (Map.lookup a fs)
    start :: Beliefs v
    start       = Map.fromList
                    [ (a, priorOf a (popOf a) (vNoFire @v)) | a <- allClasses net ]
    popOf       = popOfClass net
    readOut     = Map.mapWithKey (\a (v :: v) -> readAt v a (popOf a))

-- | The belief architecture __with condensation__: the same least fixpoint
-- 'kleeneWith' computes, reached one strongly connected component at a time.
--
-- This is the reorganisation of the Java Spyderisk's algorithm that keeps its
-- answer and drops its main inefficiency.  Global iteration ('kleeneWith'
-- under 'flatDep', declining to condense) pays the model's /depth/ — a value
-- at the top of an acyclic chain needs one sweep over every class for each
-- link it descends — where a topological pass over components pays it once.
-- On the reference model that is 173 components of which most are single
-- classes: 126 updates plus iteration inside five small cycles, against
-- sweeping all 214 classes as many times as the model is deep.  See
-- @architecture\/condensation-earns-its-keep@ for the count and
-- @policy\/DECLINING-TO-CONDENSE-IS-A-POLICY@ for the agreement.
--
-- Where the two conditions on 'kleeneWith' hold this agrees with
-- 'solveAllWithCarrier' exactly and costs far less; where they do not, prefer
-- 'solveAllWithCarrier', which needs neither.
kleeneCondensed :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentValuation v)
                => Int                         -- ^ budget per component
                -> Network (Val v) (Pop v)
                -> Either (Map ClassId (Val v)) (Map ClassId (Val v))
kleeneCondensed budget net =
  kleeneWith @v (depDecomp (allClasses net) (parentsOf net), Budget budget) net

-- ---------------------------------------------------------------------------
-- The value architecture

-- | __The value architecture, ascended to a least fixpoint.__  One value per
-- class, with no factor anywhere.
--
-- The implementation supplies 'Spyderisk.Likelihood.API.GateEval.evGate' — the
-- parents' values in, the child's value out — and this iterates it. The step
-- needs only 'Math.Lattice', so it runs through
-- 'Math.LocalComputation.Algorithm.Kleene.kleeneValues'.
--
-- __How it differs from every other solver here.__  No frame, no domain, no
-- combination, no marginalisation, no treewidth: @O(D · E)@ for a model of
-- depth @D@, and cycles are native because a fixpoint needs no order.  It is
-- the cheapest thing in this library and it reaches exactly one algorithm.
--
-- __What it costs.__  A value per class is a width-1 representation, so
-- whatever the implementation cannot carry in one value is re-derived at every
-- gate rather than tracked.  Each implementation states its own position in
-- 'Spyderisk.Likelihood.API.GateEval.evApproximates'.
--
-- __Nothing here names an implementation.__  The population type is
-- @'Spyderisk.Likelihood.API.GateEval.EvPop' w@ and the answer type is @w@,
-- both the implementation's own; which one runs is fixed where the caller
-- names it, by type application.
tripleAll :: forall w. GateEval w
          => Int                                  -- ^ iteration budget
          -> Network (EvVal w) (EvPop w)
          -> Either (Map ClassId w) (Map ClassId w)
tripleAll budget net = kleeneValues budget (parentsOf net) step start
  where
    start = Map.fromList
      [ (a, case specOf net a of
              Input k v -> evPrior @w k v
              Gated _   -> evFloor @w)
      | a <- allClasses net ]

    -- An exogenous class keeps its prior; an endogenous one is its gate.
    -- 'mkNetwork' has already checked @ts@'s length against the gate's arity.
    step a ts = case specOf net a of
      Input k v -> evPrior @w k v
      Gated g   -> evGate @w g ts
