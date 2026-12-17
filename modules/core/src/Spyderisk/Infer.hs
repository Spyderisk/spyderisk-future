{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | __The calculator, as one call.__  A solver, a model, a result.
--
-- This is the whole outward-facing surface of the inference layer.  Three
-- things are needed to run a model and nothing else of it is:
--
-- @
--   a 'Solver' constant     which algorithm, and at which carrier
--   'ModelInput'            the causal model and the three things that lift it
--   'runSolver'             the one way to run one
-- @
--
-- Everything under @Spyderisk.Infer.Solver@ and
-- @Math.LocalComputation.Algorithm@ is the implementation of these, and a
-- caller has no reason to name it.
--
-- __The likelihood model is a separate import.__  This module does not
-- re-export "Spyderisk.Likelihood.API"; a caller needing both the algorithms
-- and the interface they run over imports both.
--
-- == Choosing a solver
--
-- A 'Solver' is a value.  The carrier is chosen where the constant is /named/,
-- by type application, because @'Val'@ and @'Pop'@ are not injective and
-- nothing in the arguments determines it:
--
-- @
--   'runSolver' ('junctionTree' \@(Tab P))     m     exact, probability
--   'runSolver' ('junctionTree' \@(Tab Poss))  m     exact, the ordinal scale
--   'runSolver' ('miniBucket' \@(Tab P) (Width 8)) m approximate above width 8
--   'runSolver' ('kleeneCondensed' \@(Tab Poss) 200) m  the fixpoint route
--   'runSolver' ('triples' \@(Triple DeMorganLik) 100) m  the Java's own algorithm
-- @
--
-- == Why the constraint is on the constant and not on 'runSolver'
--
-- The algorithms do not all ask the same thing of a carrier.  The fixpoint
-- family needs 'Math.ValuationAlgebra.IdempotentValuation', which @Tab P@ does
-- not have; the DAG family needs no order at all.  A 'Solver' therefore
-- __captures the dictionary it needs__ when it is built, and 'runSolver'
-- carries no class constraint whatever.
--
-- The consequence is the error message.  @'kleeneCondensed' \@(Tab P) 100@ does
-- not compile, and what it reports is a missing
-- 'Math.ValuationAlgebra.IdempotentValuation' instance at the point where that
-- algorithm was asked for — not a failure inside a solver, and not a run-time
-- refusal.
--
-- == The three shapes, in one type
--
-- 'Solver' is indexed by what crosses the boundary rather than by a carrier:
-- the prior type going in, the answer type coming out, and the population
-- type.  For every carrier-based solver the first two coincide.  'triples' is
-- the one where they do not — it reads priors in an implementation's value
-- type and reports the implementation's own per-class state, which may hold
-- more than one reading of it — and indexing this way lets it be an ordinary
-- member of the family instead of an exception to it.
module Spyderisk.Infer
  ( -- * The answer
    Result(..)
  , Status(..)
  , Warning(..)
  , converged
  , mustConverge
    -- * Running a solver
  , Solver
  , solverName
  , runSolver
  , runSolverOn
  , ModelInput(..)
    -- * The exact solvers, over an unrolled DAG
  , junctionTree
  , binaryJunctionTree
  , lazyPropagation
  , lazyPropagationWith
  , TreeShape(..)
  , elimination
  , forward
  , forwardWith
    -- * The exact solver for a divisible carrier
  , hugin
  , huginWith
    -- * The exact solver for an absorptive carrier
  , idempotentArch
  , idempotentArchWith
    -- * The approximate ones
  , miniBucket
  , ijgp
  , ijgpWith
    -- * The fixpoint solvers.  Idempotent carriers only.
  , kleeneCondensed
  , kleeneFlat
  , kleeneWithDecomp
  , DepDecomp
    -- * The value architecture
  , triples
    -- * Building one that is not listed above
  , dagSolverWith
  , solverWith
  , OrderChoice(..)
  , CarrierPolicy
  , S.SolvePolicy(..)
  , S.DagAlg(..)
  , S.defaultPolicy
  , OrderPolicy(..)
  , ConnectPolicy(..)
  , Width(..)
  , Budget(..)
  ) where

import Data.Map.Strict (Map)

import Math.LocalComputation.Policy
       (Budget(..), ConnectPolicy(..), DepDecomp, OrderPolicy(..), TreeShape(..)
       , Width(..), depDecomp, flatDep)
import Math.LocalComputation.Divisible (DivisibleValuation)
import Math.LocalComputation.Idempotence (IdempotentCombination)
import Math.ValuationAlgebra (IdempotentValuation)
import Spyderisk.Likelihood.API
import Spyderisk.Likelihood.Input.Correlation (Correlation)
import Spyderisk.Likelihood.Input.Priors (Priors)
import Spyderisk.Model.Sort (Nid, Sort(..))
import Spyderisk.Likelihood.API.GateEval (GateEval(..))
import Spyderisk.Infer.Solver.Solve (CarrierPolicy)
import Spyderisk.Infer.Solver.Network
       (Network, allClasses, parentsOf, topologicalOrder)
import qualified Spyderisk.Infer.Solver.Solve as S
import Spyderisk.Infer.Solver.Translate (toNetwork)
import Spyderisk.Infer.Solver.Unroll (unroll)
import Spyderisk.Model.Arity (CausalArities)
import Spyderisk.Likelihood.Input.Grounding (Grounding)
import Spyderisk.Model.System (CausalModel)
import Spyderisk.Vocab.Population (Population)

-- ---------------------------------------------------------------------------
-- The answer

-- | __Whether the number is the one the algorithm was aiming at.__
--
-- Only the fixpoint solvers can fail to converge, and they fail by running out
-- of budget rather than by diverging: on a finite lattice the ascent
-- terminates, so an exhausted budget means the step was not monotone or the
-- budget was too small.
--
-- The values are reported either way.  A truncated ascent is a lower bound on
-- the least fixpoint — every iterate is below it — which is usable, and is why
-- this is a field beside the values rather than a wrapper around them.
data Status
  = Converged
    -- ^ The answer the algorithm was defined to give.
  | BudgetExhausted Int
    -- ^ The budget, and the last iterate, which is a lower bound.
  deriving (Eq, Show)

-- | __What the run noticed about the model that the caller did not ask.__
--
-- These are the guards of "Spyderisk.Infer.Solver.Solve", run as part of every
-- solve rather than offered separately.  None of them stops a run: each is a
-- case where the answer is well defined but is not the answer a reader would
-- assume, so silence would be the defect.
data Warning
  = DroppedCauses [ClassId]
    -- ^ Exogenous classes that also have parents.  Their incoming edges are
    -- mentioned by no factor, so the model's statement that something causes
    -- them has no effect on any answer.
  | Approximated Approximation
    -- ^ The carrier's own claim about how it approximates, whenever that claim
    -- is anything other than
    -- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.FullFrame'.
    -- Carried rather than interpreted: what a
    -- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.PopulationBlind'
    -- answer is worth is the caller's judgement and not this module's, and a
    -- new constructor of
    -- 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.Approximation'
    -- is reported without anything here having to learn about it.
  | WidthExceeded Int Int
    -- ^ The width asked for, and the width the model needs.  The run
    -- approximates.  How much it costs is not a function of the shortfall.
  deriving (Eq, Show)

-- | __Every class's answer, and everything else the run can tell you.__
data Result o = Result
  { resValues   :: Map ClassId o
    -- ^ One value per class of the causal model.
  , resStatus   :: Status
  , resWidth    :: Maybe Int
    -- ^ The largest bag the run needed, where the algorithm triangulates —
    -- the exponent in an exact carrier's cost.  'Nothing' for the fixpoint and
    -- value architectures, which build no join tree and have no width.
  , resWarnings :: [Warning]
  } deriving (Eq, Show)

-- | @True@ when the run reached the answer the algorithm was defined to give.
--
-- __A statement about the algorithm and nothing else.__  Whether the fixpoint
-- was reached is a mathematical property of the run; what the guards noticed
-- about the model and what the carrier says of its own frame are separate
-- questions with separate answers, and a run can converge exactly while
-- warning about both.  A caller wanting "and nothing was reported" asks for
-- that: @'converged' r && null ('resWarnings' r)@.
--
-- Agrees with 'mustConverge', which reads the same field.
converged :: Result o -> Bool
converged r = resStatus r == Converged

-- | The values of a run that reached its fixpoint, or an error.
--
-- For a caller who has already established that the budget is ample and wants
-- the map rather than the report — a specification, mostly.  Warnings are
-- __not__ consulted, for the reason 'converged' gives: they are about the
-- model and the carrier, and this is about whether the algorithm finished.
mustConverge :: Result o -> Map ClassId o
mustConverge r = case resStatus r of
  Converged         -> resValues r
  BudgetExhausted n ->
    error ("Spyderisk.Infer.mustConverge: budget of " ++ show n
             ++ " iterations exhausted before the fixpoint")

-- ---------------------------------------------------------------------------
-- The solver

-- | __An algorithm, at a carrier, ready to run.__
--
-- Abstract: built only by the constants below and by 'dagSolverWith'.  The
-- three indices are the boundary types — priors in, answers out, populations —
-- and the carrier itself does not appear, having been discharged into the
-- closure when the constant was named.
data Solver i o p = Solver
  { solverName :: String
    -- ^ Which algorithm this is, for reporting a run that was chosen
    -- elsewhere.
  , solverRun  :: Network i p -> Result o
  }

-- | __The calculator's input: a causal model and the four things that lift
-- it.__
--
-- The delivered boundary is the causal model.  The lifted causal 'Network' is
-- internal to inference — 'runSolver' builds it and no caller needs to see
-- one.
--
-- __No domain model.__  A 'CausalModel' is typed over a domain graph, so it
-- carries the one the lift reads; nothing here is given a domain separately.
data ModelInput i p = ModelInput
  { miCausal     :: CausalModel
  , miArities    :: CausalArities
    -- ^ The wiring of the causal model: which edges permit more than one
    -- instance at each end.  Part of the model, and independent of
    -- 'miGrounding'.
  , miCorrelated :: Nid 'System -> Correlation
    -- ^ How an otherwise-exogenous class's own population is read; see
    -- "Spyderisk.Likelihood.Input.Correlation".
    -- 'Spyderisk.Likelihood.Input.Correlation.Independent' for every class
    -- not stated otherwise.
  , miPrior      :: Priors i
    -- ^ The prior for an exogenous class of the causal model.  The one
    -- carrier-specific part of the lift.
  , miGrounding  :: Grounding p
    -- ^ How many instances each class stands for: an annotation on the model,
    -- which may be restated without changing 'miArities'.
  }


-- | __Run a solver on a causal model.__  The entry point.
--
-- __No class constraint beyond 'Population'__, which the lift needs to read
-- the grounding.  Everything the algorithm requires of the carrier was
-- discharged where the 'Solver' was named.
runSolver :: Population p => Solver i o p -> ModelInput i p -> Result o
runSolver s mi =
  solverRun s (fst (toNetwork (miCausal mi) (miArities mi) (miCorrelated mi)
                              (miPrior mi) (miGrounding mi)))

-- | Run a solver on an already-lifted 'Network'.
--
-- For callers holding a network built some other way — the specification
-- suite's hand-written shapes, mostly.  'runSolver' is the boundary; this is
-- the same solver one step inside it.
runSolverOn :: Solver i o p -> Network i p -> Result o
runSolverOn = solverRun

-- ---------------------------------------------------------------------------
-- The DAG solvers

-- | The guards, run over the network the solver was handed, and the carrier's
-- own claim about itself.
--
-- The two are different in kind and both belong here.  'DroppedCauses' is a
-- fact about /this model/ — it has to look at the network.  'Approximated' is
-- a fact about the /carrier/, true of every run at it, and needs no model and
-- no population arithmetic to read.
guardsOf :: forall v. LikelihoodCalculationModelSemantics v
         => Network (Val v) (Pop v) -> [Warning]
guardsOf net = concat
  [ [ DroppedCauses cs | let cs = S.droppedCauses net, not (null cs) ]
  , [ Approximated a  | let a = approximates @v, a /= FullFrame ]
  ]

-- | __Any DAG algorithm and triangulation order, any carrier dial.__
--
-- The general constructor the named constants below are defined by: an
-- algorithm's name, its 'S.SolvePolicy' (the order to triangulate by and
-- which 'S.DagAlg' to run), and a carrier dial beside it.  The dial is a
-- separate argument because it cannot be a field of the policy: a
-- 'Spyderisk.Infer.Solver.Solve.CarrierPolicy' is a function of the carrier's
-- own type, and @'Math.LocalComputation.Carrier.Factored.facAt' w@ passed here
-- is how a run is held to a width.  @id@ is \"whatever the carrier does by
-- default\", which is what every constant below passes.
dagSolverWith :: forall v. LikelihoodCalculationModelSemantics v
              => String
              -> S.SolvePolicy
              -> S.CarrierPolicy v
              -> Solver (Val v) (Val v) (Pop v)
dagSolverWith nm pol prep = Solver nm run
  where
    run net = Result
      { resValues   = S.solveAllWithCarrier @v prep pol net
      , resStatus   = Converged
      , resWidth    = Just needed
      , resWarnings = guardsOf @v net ++ tooNarrow
      }
      where
        needed = S.solveWidth @v pol net
        tooNarrow = case S.spDag pol of
          S.ByMiniBucket (Width w)    | w < needed -> [WidthExceeded w needed]
          S.ByJoinGraph (Width w) _ _ | w < needed -> [WidthExceeded w needed]
          _                                        -> []

-- | __Where the triangulation order comes from.__  Either a fixed
-- 'OrderPolicy', known before any network exists, or the unrolled network's
-- own topological order, known only once a network is handed in.
data OrderChoice
  = Fixed OrderPolicy
  | Topological
  deriving (Eq, Show)

-- | __Any DAG algorithm, under either kind of order, any carrier dial.__
--
-- 'dagSolverWith' names an algorithm's policy with the order already fixed;
-- this is the same constructor with the order left open as an 'OrderChoice',
-- because 'Topological' needs the network the caller has not handed in yet —
-- see 'forwardWith', which is this at 'Topological' and 'S.ByJunctionTree'.
solverWith :: forall v. LikelihoodCalculationModelSemantics v
           => String -> OrderChoice -> S.DagAlg -> S.CarrierPolicy v
           -> Solver (Val v) (Val v) (Pop v)
solverWith nm (Fixed ord) alg prep = dagSolverWith @v nm (S.SolvePolicy ord alg) prep
solverWith nm Topological alg prep = Solver nm run
  where
    inner net = dagSolverWith @v nm (S.SolvePolicy (GivenOrder (order net)) alg) prep
    order net = topologicalOrder (fst (unroll (vNoFire @v) net))
    run net   = solverRun (inner net) net

-- | __Min-fill and the junction tree.__  Exact, every class's answer from two
-- passes, and the cheapest exact route here.  The default.
junctionTree :: forall v. LikelihoodCalculationModelSemantics v
             => Solver (Val v) (Val v) (Pop v)
junctionTree = dagSolverWith @v "junction tree" (S.SolvePolicy MinFill S.ByJunctionTree) id

-- | __The junction tree over a binary join tree.__  The same algorithm and the
-- same answer as 'junctionTree', on a tree whose bags have at most three
-- neighbours.
--
-- Shenoy--Shafer at a bag of degree \(k\) forms \(k\) products of \(k-1\)
-- messages, recomputing for each outgoing edge the partial products the last
-- one built.  Splitting the bag into a chain of copies of itself turns those
-- partial products into messages, computed once:
-- \(O(k)\) combinations rather than \(O(k^2)\).  It is the saving 'hugin' buys
-- by division, bought instead by rewiring, so __every carrier gets it__.
--
-- __Worth nothing on a tree that is already binary__, which many are — the
-- decomposition's largest degree is what decides, and
-- 'Math.LocalComputation.Policy.maxDegree' reports it.
binaryJunctionTree :: forall v. LikelihoodCalculationModelSemantics v
                   => Solver (Val v) (Val v) (Pop v)
binaryJunctionTree =
  dagSolverWith @v "junction tree (binary)" (S.SolvePolicy MinFill S.ByBinaryTree) id

-- | __Lazy propagation.__  The junction tree's schedule and answer, with each
-- bag's potential left as the set of factors assigned to it instead of their
-- product.
--
-- A message is produced by eliminating, from that set, only the variables
-- leaving the separator — combining at each step only the factors that mention
-- the variable being eliminated.  So __a bag of width \(w\) need never hold
-- \(|\Omega_w|\) cells__: what bounds the cost is the widest intermediate
-- produced inside a bag, which for a model of small, structured factors — a
-- gate's family is the case — is far smaller than the bag.
--
-- __It asks the carrier for nothing beyond the algebra__, so unlike 'hugin' and
-- 'idempotentArch' it runs over every carrier here.  Exact, and the same
-- answers as 'junctionTree' (@lazy\/LAZY-AND-SHENOY-SHAFER-AGREE@).
--
-- Over a binary tree by default: the two savings are independent — one is about
-- what a bag /stores/, the other about how many neighbours it has — and they
-- compose.
lazyPropagation :: forall v. LikelihoodCalculationModelSemantics v
                => Solver (Val v) (Val v) (Pop v)
lazyPropagation = lazyPropagationWith @v Binary (Fixed MinFill)

-- | 'lazyPropagation' under a given tree shape and order.
--
-- 'AsTriangulated' is the plain junction tree's shape, and is what isolates
-- lazy propagation's own contribution from the binary tree's.
lazyPropagationWith :: forall v. LikelihoodCalculationModelSemantics v
                    => TreeShape -> OrderChoice
                    -> Solver (Val v) (Val v) (Pop v)
lazyPropagationWith shape oc =
  solverWith @v "lazy propagation" oc (S.ByLazy shape) id

-- | __Variable elimination.__  Exact, and one elimination per class, so \(n\)
-- times the junction tree's cost for the same map.
--
-- Here as the independent implementation that keeps 'junctionTree' honest;
-- @policy\/THE-THREE-DAG-SOLVERS-AGREE-WHERE-THE-WIDTH-DOES-NOT-BIND@ is where
-- they are held to each other.
elimination :: forall v. LikelihoodCalculationModelSemantics v
            => Solver (Val v) (Val v) (Pop v)
elimination = dagSolverWith @v "variable elimination" (S.SolvePolicy MinFill S.ByElimination) id

-- | __Mini-bucket at a width.__  Approximate above the given width, exact at or
-- above the model's own — and the 'Result' says which happened, through
-- 'WidthExceeded'.
--
-- The absence of that warning is a __guarantee__ of exactness: no bucket was
-- split.  Its presence is not a measure of anything, only a statement that
-- splitting occurred.
miniBucket :: forall v. LikelihoodCalculationModelSemantics v
           => Width -> Solver (Val v) (Val v) (Pop v)
miniBucket w =
  dagSolverWith @v "mini-bucket" (S.SolvePolicy MinFill (S.ByMiniBucket w)) id

-- | __The HUGIN architecture.__  The same marginals 'junctionTree' gives,
-- reached by dividing separators back out rather than by recomputing a product
-- per neighbour.
--
-- __The one solver here that asks a carrier for more than the algebra.__  It
-- needs 'Math.LocalComputation.Divisible.DivisibleValuation', which
-- @'Math.LocalComputation.Carrier.Table.Tab' P@ has and the ordinal carriers
-- cannot: @(\max, \min)@ has no inverse (@semiring\/MIN-HAS-NO-INVERSE@).  So
-- @hugin \@(Tab Poss)@ does not compile, and what it reports is the missing
-- instance at the point the constant is named — the same discipline
-- 'kleeneCondensed' follows for idempotence, in the opposite direction.
--
-- __When to prefer it.__  It stores one potential per clique instead of a
-- message per edge, and sends along an edge in \(O(1)\) combinations where
-- Shenoy--Shafer pays one per other neighbour — so a clique of high degree is
-- where the two diverge, and a tree of low degree is where they do not.  It
-- also leaves the tree /consistent/: after propagation every clique potential
-- is that clique's marginal, so a later query is a marginalisation rather than
-- a product.  Against that, it is available to one carrier here and
-- 'junctionTree' is available to all of them, which is why that one is the
-- default and this is the opt-in.
--
-- Exact, and holding the same guarantees: same tree, same width, same answer
-- to @1e-12@ (@hugin\/HUGIN-AND-SHENOY-SHAFER-AGREE@).
hugin :: forall v. (LikelihoodCalculationModelSemantics v, DivisibleValuation v)
      => Solver (Val v) (Val v) (Pop v)
hugin = huginWith @v (Fixed MinFill)

-- | 'hugin' under a given 'OrderChoice'.
--
-- The order is the whole of HUGIN's policy: it has no algorithm to choose
-- within and no width to bound, so where 'solverWith' takes a 'S.DagAlg' this
-- takes nothing further.
huginWith :: forall v. (LikelihoodCalculationModelSemantics v, DivisibleValuation v)
          => OrderChoice -> Solver (Val v) (Val v) (Pop v)
huginWith oc = Solver "hugin" run
  where
    run net = Result
      { resValues   = S.solveAllHugin @v id (orderOf net) net
      , resStatus   = Converged
      , resWidth    = Just (S.solveWidth @v (S.SolvePolicy (orderOf net)
                                                           S.ByJunctionTree) net)
      , resWarnings = guardsOf @v net
      }
    orderOf net = case oc of
      Fixed o     -> o
      Topological -> GivenOrder (topologicalOrder (fst (unroll (vNoFire @v) net)))

-- | __The idempotent architecture.__  'hugin' 's mirror: the same in-place
-- propagation, over the carriers that absorb rather than the one that divides.
--
-- HUGIN sends a separator back down an edge and divides out what that edge
-- delivered on the way up.  Where combination absorbs there is nothing to
-- divide: the clique already contains it, and @f ⊗ f↓x = f@ says re-delivering
-- it changes nothing.  So the division goes, the separator memory goes with it,
-- and what is left is HUGIN's \(O(k)\)-per-clique cost with none of HUGIN's
-- requirement.
--
-- __The other half of the carrier split.__  It needs
-- 'Math.LocalComputation.Idempotence.IdempotentCombination', which the ordinal
-- carriers have and @Tab P@ cannot: @0.5 × (0.5 + 0.2) ≠ 0.5@.  So
-- @idempotentArch \@(Tab P)@ does not compile, exactly as @hugin \@(Tab Poss)@
-- does not — and between them the two architectures cover every carrier here,
-- each refusing what the other accepts.
--
-- Exact, and the same answers as 'junctionTree'
-- (@idempotent\/IDEMPOTENT-AND-SHENOY-SHAFER-AGREE@).
idempotentArch :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentCombination v)
               => Solver (Val v) (Val v) (Pop v)
idempotentArch = idempotentArchWith @v AsTriangulated (Fixed MinFill)

-- | 'idempotentArch' under a given tree shape and order.
--
-- It takes a shape where 'huginWith' does not because the two savings are
-- independent: this one is at a clique of high degree, the binary tree removes
-- high degrees, and a caller may want either, both or neither.
idempotentArchWith :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentCombination v)
                   => TreeShape -> OrderChoice
                   -> Solver (Val v) (Val v) (Pop v)
idempotentArchWith shape oc = Solver "idempotent" run
  where
    run net = Result
      { resValues   = S.solveAllIdempotent @v id shape (orderOf net) net
      , resStatus   = Converged
      , resWidth    = Just (S.solveWidth @v (S.SolvePolicy (orderOf net)
                                                           S.ByJunctionTree) net)
      , resWarnings = guardsOf @v net
      }
    orderOf net = case oc of
      Fixed o     -> o
      Topological -> GivenOrder (topologicalOrder (fst (unroll (vNoFire @v) net)))

-- | __Iterative join-graph propagation, along the model's own causal order.__
-- The route for a model whose treewidth an exact carrier cannot pay.
--
-- 'junctionTree' triangulates and pays whatever width comes out — on the
-- reference model a bag of \(2^{15}\) and worse.  This bounds the clusters at
-- the given width instead and iterates messages over the graph that leaves.
-- Approximate below the model's own width, and __exact at or above it__: there
-- nothing is split, the graph is a tree, and rounds enough to cross it give
-- the junction tree's answer.  'WidthExceeded' in the 'Result' says which
-- happened, and its absence is a guarantee exactly as it is for 'miniBucket'.
--
-- __Why the topological order is the default, and not min-fill.__  A join
-- graph's accuracy is not a function of its width alone: it depends on which
-- variables end up sharing a cluster, and so on the order the buckets were
-- built in.  Min-fill optimises for a /narrow tree/, which is the right target
-- when the tree is what gets built and the wrong one here.  The unrolled
-- network's own topological order instead keeps a class with its causes,
-- because that is what an edge of the model /is/ — so the couplings that a
-- bounded cluster preserves are the ones the model asserts, rather than the
-- ones a triangulation heuristic happened to leave adjacent.
--
-- __That is a choice and not a theorem.__  Dechter, Kask and Mateescu state
-- their guarantees for their own construction, and nothing here inherits them
-- by analogy; what is claimed is the exactness at full width, which
-- @joingraph\/AN-I-BOUND-AT-THE-TREEWIDTH-IS-THE-JUNCTION-TREE@ checks, and
-- the interpolation below it, which is measured and not bounded.  Use
-- 'ijgpWith' to build one on a different order or a different
-- 'ConnectPolicy'; the point of the default is that it is stated, not that it
-- is optimal.
--
-- __Rounds, and why more is not better.__  Information crosses one edge per
-- round, so the number worth paying for is the graph's diameter.  Past it the
-- iteration re-multiplies what it already knows and, under \((+, \times)\),
-- eventually underflows to @NaN@ — on the nested diamond at __35 rounds__ and
-- an i-bound of 2.  The error is not monotone in the round count either, so a
-- budget is a shape to be chosen and not a dial to be turned up.  See
-- "Math.LocalComputation.Algorithm.JoinGraph" for the drift, the cliff, and
-- why normalising it away is not available.
ijgp :: forall v. LikelihoodCalculationModelSemantics v
     => Width -> Int -> Solver (Val v) (Val v) (Pop v)
ijgp w rounds = ijgpWith @v Topological ChainSiblings w rounds

-- | 'ijgp' with the order and the reconnection given outright.
--
-- The general form: 'ijgp' is this at 'Topological' and 'ChainSiblings', and
-- a caller comparing constructions — rather than choosing one — wants this.
ijgpWith :: forall v. LikelihoodCalculationModelSemantics v
         => OrderChoice -> ConnectPolicy -> Width -> Int
         -> Solver (Val v) (Val v) (Pop v)
ijgpWith oc cp w rounds =
  solverWith @v "ijgp" oc (S.ByJoinGraph w (Budget rounds) cp) id

-- | __The junction tree under a causal order__ — the unrolled network's
-- topological order in place of min-fill.
--
-- Still exact wherever V5 holds on the nose, the order being invisible to any
-- carrier that satisfies it (@policy\/THE-ORDER-DOES-NOT-CHANGE-THE-ANSWER@).
-- What it changes is which schedule a /lax/ carrier sees, and it is offered as
-- that general capability rather than as a recommendation: measured against
-- min-fill it is no more accurate for
-- "Spyderisk.Likelihood.Impl.Carrier.Beta", and strictly less accurate on the one
-- shape where the two orders disagree at all.
forward :: forall v. LikelihoodCalculationModelSemantics v
        => Solver (Val v) (Val v) (Pop v)
forward = forwardWith @v id

-- | 'forward' under a 'CarrierPolicy' as well.
--
-- __Unrolls twice__ — once to compute the order, once inside the solve.  The
-- policy needs the unrolled shape, and a policy cannot carry one: unrolling
-- replaces the network before any algorithm runs.
forwardWith :: forall v. LikelihoodCalculationModelSemantics v
            => S.CarrierPolicy v -> Solver (Val v) (Val v) (Pop v)
forwardWith = solverWith @v "forward" Topological S.ByJunctionTree

-- ---------------------------------------------------------------------------
-- The fixpoint solvers

-- | The two @kleene@ constants differ only in their decomposition.
kleeneBy :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentValuation v)
         => String
         -> (Network (Val v) (Pop v) -> DepDecomp)
         -> Int
         -> Solver (Val v) (Val v) (Pop v)
kleeneBy nm decomp budget = Solver nm run
  where
    run net = case S.kleeneWith @v (decomp net, Budget budget) net of
        Left  vs -> mk vs (BudgetExhausted budget)
        Right vs -> mk vs Converged
      where
        mk vs st = Result { resValues   = vs
                          , resStatus   = st
                          , resWidth    = Nothing
                          , resWarnings = guardsOf @v net }

-- | __The fixpoint route, one strongly connected component at a time.__
--
-- The same least fixpoint as 'junctionTree' where both apply, reached by
-- iterating instead of unrolling — so it enumerates no 'Domain' and handles a
-- component of any size in one sweep per iteration.
--
-- __Two conditions, and they are not formalities.__  A totally ordered
-- idempotent semiring, which 'Math.ValuationAlgebra.IdempotentValuation' is
-- half of; and a __monotone model__.  A negated edge breaks the ascent's
-- floor — the iteration starts at \"does not fire\", where a negated parent
-- reads as fully true, so under a disjunction the child fires on the first
-- sweep and a join-ascent never takes it back.  The reference model has eleven
-- such edges.  Where either condition fails, prefer 'junctionTree', which
-- needs neither.
kleeneCondensed :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentValuation v)
                => Int -> Solver (Val v) (Val v) (Pop v)
kleeneCondensed =
  kleeneBy @v "kleene, condensed"
              (\net -> depDecomp (allClasses net) (parentsOf net))

-- | __The Java Spyderisk's schedule__: iterate the whole model, declining to
-- condense.
--
-- The same answer as 'kleeneCondensed' at a cost of the model's /depth/ — a
-- value at the top of an acyclic chain needs one sweep over every class for
-- each link it descends, where a topological pass over components pays it
-- once.  Kept because it is what the deployed system does, and because two
-- routes to one fixpoint is a check on both.
kleeneFlat :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentValuation v)
           => Int -> Solver (Val v) (Val v) (Pop v)
kleeneFlat = kleeneBy @v "kleene, flat" (flatDep . allClasses)

-- | __The fixpoint route under a decomposition given outright.__
--
-- 'kleeneCondensed' and 'kleeneFlat' are this at the two decompositions worth
-- naming — the strongly connected components, and declining to condense.  A
-- caller comparing decompositions, rather than choosing one, wants this.
kleeneWithDecomp :: forall v. (LikelihoodCalculationModelSemantics v, IdempotentValuation v)
                 => DepDecomp -> Int -> Solver (Val v) (Val v) (Pop v)
kleeneWithDecomp dd = kleeneBy @v "kleene, given decomposition" (const dd)

-- ---------------------------------------------------------------------------
-- The value architecture

-- | __The value architecture.__  One value per class, iterated to a least
-- fixpoint, with no factor anywhere.
--
-- The implementation supplies
-- 'Spyderisk.Likelihood.API.GateEval.evGate' — the parents' values in, the
-- child's value out — and this iterates it. There is no frame, no domain, no
-- combination, no marginalisation and no treewidth: @O(D · E)@ for a model of
-- depth @D@, and cycles are native because a fixpoint needs no order.  It is
-- the cheapest thing in this library.
--
-- __The one solver whose input and output types differ.__  It reads priors at
-- @'Spyderisk.Likelihood.API.GateEval.EvVal' w@ and reports @w@, the
-- implementation's own per-class state, which may hold more than one reading
-- of a class — the Java Spyderisk's triple is three.
--
-- __What it costs.__  A value per class is a width-1 representation, so
-- whatever an implementation cannot hold in one value is re-derived at every
-- gate rather than tracked.  Each states its own position in
-- 'Spyderisk.Likelihood.API.GateEval.evApproximates'.
--
-- It reaches no carrier, which is why its type application chooses the
-- per-class state rather than a carrier:
-- @'triples' \@(Triple DeMorganLik) 100@.
triples :: forall w. GateEval w
        => Int -> Solver (EvVal w) w (EvPop w)
triples budget = Solver "triples" run
  where
    run net = case S.tripleAll @w budget net of
        Left  vs -> mk vs (BudgetExhausted budget)
        Right vs -> mk vs Converged
      where
        -- No carrier, so no frame to compare a population against: the two
        -- population guards have nothing to read and only this one applies.
        mk vs st = Result
          { resValues   = vs
          , resStatus   = st
          , resWidth    = Nothing
          , resWarnings = [ DroppedCauses cs
                          | let cs = S.droppedCauses net, not (null cs) ]
          }
