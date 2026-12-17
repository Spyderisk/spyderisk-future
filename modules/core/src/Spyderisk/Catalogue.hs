{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | __The calculations this library ships, by name.__
--
-- The one module that names both @Spyderisk.Infer@ and
-- @Spyderisk.Likelihood.Impl.*@, and __nothing imports it__;
-- @doc-src\/check-layers.sh@ checks both halves of that.
--
-- @
--   'facSolver', 'hybSolver'    a carrier paired with the algorithm it runs under
--   'implementations'           the implementations, by name, with what each reads
--   'namedCalculations'         the pairings worth naming, with measured cost
-- @
--
-- == A menu, not a dispatcher
--
-- 'implementations' and 'namedCalculations' are @String@s and what they mean.
-- Neither maps a name to a 'Solver': a carrier is a /type/, fixed by type
-- application where a solver constant is named, so a caller choosing from a
-- string writes the @case@ itself.  An unrunnable pairing — a fixpoint
-- algorithm at a carrier with no
-- 'Math.ValuationAlgebra.IdempotentValuation', say — is then a compile error
-- at the @case@ branch rather than a run-time refusal.
--
-- == Remark: why a pairing has a module of its own
--
-- @Spyderisk.Infer@ names no implementation and @Spyderisk.Likelihood.*@ names
-- no solver, so a value pairing the two fits in neither namespace.  A module
-- that nothing imports can name both without carrying either into the other.
module Spyderisk.Catalogue
  ( -- * A carrier paired with an algorithm
    facSolver
  , hybSolver
    -- * The menu
  , ImplDoc(..)
  , implementations
  , CalcDoc(..)
  , namedCalculations
  ) where

import Math.LocalComputation.Approx (Approximates, Budget, Summary(Sem))
import Math.LocalComputation.Policy (Width)
import Math.Metric (MetricSpace)
import Math.Semiring (Semiring)

import Spyderisk.Infer
       (Solver, dagSolverWith, SolvePolicy(..), DagAlg(..), OrderPolicy(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
       (Val, Pop, SummaryApprox)
import Spyderisk.Likelihood.API.Tabular (TabularModel)
import Spyderisk.Likelihood.Impl.Carrier.Factored (Fac, facAt)
import Spyderisk.Likelihood.Impl.Carrier.Hybrid (Hyb, hybAt)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)

-- ---------------------------------------------------------------------------
-- A carrier paired with an algorithm

-- | __The width-bounded carrier as a 'Solver'.__  What
-- 'Spyderisk.Infer.runSolver' takes.
--
-- @'facAt' w@ as the carrier policy, min-fill and the junction tree as the
-- algorithm policy — the two dials are independent, the width bounding what a
-- valuation /stores/ and the policy deciding how the algorithms are /run/.
-- The semiring is ambiguous (@Val@ and @Pop@ are not injective), so give it
-- by type application: @facSolver \@P (Width 4)@.
facSolver :: forall s. (TabularModel s, Semiring s, Eq s, MetricSpace s)
          => Width -> Solver (Val (Fac s)) (Val (Fac s)) (Pop (Fac s))
facSolver w =
  dagSolverWith @(Fac s) "factored" (SolvePolicy MinFill ByJunctionTree) (facAt w)

-- | __The hybrid carrier as a 'Solver'.__  What 'Spyderisk.Infer.runSolver'
-- takes.
--
-- @'hybAt' w@ as the carrier policy: the width decides /what is kept/, the
-- algorithm policy how the algorithms are run.  Ambiguous in @r@, so give it
-- by type application: @hybSolver \@Rates (Width 4)@.
hybSolver :: forall r. (Approximates r (Tab (Sem r)), Monoid (Budget r),
                        TabularModel (Sem r), SummaryApprox r)
          => Width -> Solver (Val (Hyb r)) (Val (Hyb r)) (Pop (Hyb r))
hybSolver w =
  dagSolverWith @(Hyb r) "hybrid" (SolvePolicy MinFill ByJunctionTree) (hybAt w)

-- ---------------------------------------------------------------------------
-- The menu

-- | One implementation, and what a caller needs to know to choose it.
data ImplDoc = ImplDoc
  { idName       :: String   -- ^ the name it is chosen by
  , idSummary    :: String   -- ^ what the representation is
  , idPopulation :: String   -- ^ which population it reads, and whether it reads one
  , idAlgorithms :: String   -- ^ the algorithms it can run under, and why not the others
  }

-- | __The implementations shipped here.__  Each is a type under
-- @Spyderisk.Likelihood.Impl.*@; this says which, and what it costs to choose.
implementations :: [ImplDoc]
implementations =
  [ ImplDoc "prob"
      "exact probability semiring (+, x); Double-valued likelihoods"
      "an Int count per class"
      "every DAG algorithm, and hugin; not the fixpoint family, which needs \
      \an idempotent scale"
  , ImplDoc "ordinal"
      "the ordinal scale (max, min); LNegligible .. LVeryHigh"
      "does not read the population"
      "every DAG algorithm and the fixpoint family; not hugin, which needs \
      \division"
  , ImplDoc "level"
      "the ordinal scale in the frame: a class's state IS its level, and the \
      \population shifts it at an edge's effective-N"
      "the ordinal population scale"
      "plain, bounded or per-class carriers; not triples or hugin"
  , ImplDoc "conc"
      "a (mean level, concentration) pair -- 25 states per class"
      "an Int count per class; needs an AnyAny edge or a child population of \
      \1 at every gate"
      "every DAG algorithm; not triples or hugin"
  , ImplDoc "rates"
      "one rate per class, whatever the population"
      "an Int count per class"
      "junction tree over a bounded carrier only"
  , ImplDoc "pairwise"
      "per-class rates and pairwise correlations, boolean frames only"
      "an Int count per class"
      "junction tree over a bounded carrier only"
  , ImplDoc "beta"
      "the beta-binomial margin and the Gaussian copula, two numbers per class"
      "an Int count per class"
      "junction tree over a bounded carrier only"
  , ImplDoc "triple"
      "the deployed Java system's own value: one class, three levels \
      \(all-fire, typical, any-fire)"
      "the ordinal population scale"
      "triples for all three legs, or the fixpoint family over a per-class \
      \carrier for the typical leg alone"
  ]

-- | One pairing worth naming: an implementation, an algorithm, and what it
-- was measured to cost.
data CalcDoc = CalcDoc
  { cdName   :: String   -- ^ the name it is chosen by
  , cdParams :: String   -- ^ the algorithm, its policy, and the implementation
  , cdPop    :: String   -- ^ how it treats the population
  , cdSeen   :: String   -- ^ time and bytes allocated, as measured
  }

-- | __The pairings worth naming.__  Every one finishes the reference model
-- (228 classes, width 21) in the time and allocation recorded, which is what
-- earns a name: a pairing that is merely possible is left to the caller to
-- write.
namedCalculations :: [CalcDoc]
namedCalculations =
  [ CalcDoc "ordinal-per-class"
      "kleene, condensed, budget 500, per-class carrier over the level frame"
      "a level shifted by an edge's effective-N; exact on a monotone model"
      "0.11 s, 0.14 GB -- the cheapest ordinal entry, and it answers class for \
      \class with ordinal-fixpoint"
  , CalcDoc "ordinal-fixpoint"
      "kleene, condensed, budget 500, table carrier over the level frame"
      "a level shifted by an edge's effective-N"
      "1.26 s, 3.45 GB"
  , CalcDoc "ordinal-fixpoint-flat"
      "kleene, flat, budget 500, table carrier over the level frame"
      "a level shifted by an edge's effective-N"
      "as ordinal-fixpoint, without the component decomposition"
  , CalcDoc "ordinal-tree"
      "junction tree, min-fill, factored carrier bounded to width 4, level frame"
      "a level shifted by an edge's effective-N"
      "exact below the width bound"
  , CalcDoc "ordinal-lazy"
      "lazy propagation over a binary tree, min-fill, factored carrier at \
      \width 4, level frame"
      "a level shifted by an edge's effective-N"
      "the same answers as ordinal-tree, with the bag potentials left factored"
  , CalcDoc "java-triple"
      "triples, budget 500, the Java spread model"
      "the population spread applied per class, three legs reported"
      "ties ordinal-per-class for cost, and reports three readings rather than one"
  , CalcDoc "count-tree"
      "junction tree, min-fill, factored carrier bounded to width 4, probability"
      "exact counts, binomial gates"
      "the only entry here that runs the reference model at a probability"
  ]
