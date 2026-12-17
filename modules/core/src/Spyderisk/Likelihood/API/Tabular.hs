{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
{-# LANGUAGE TypeFamilies #-}

-- | __The model, pointwise: a construction path to
-- 'LikelihoodCalculationModelSemantics'.__
--
-- Optional within the interface: an implementation may supply this and have
-- the table-shaped carriers filled in, or supply
-- 'LikelihoodCalculationModelSemantics' directly and never mention this class.
-- "Spyderisk.Infer.Solver.Enumerate" calls it directly, with no carrier at
-- all.
--
-- @
--   'LikelihoodCalculationModelSemantics' v       THE BOUNDARY.  What "Spyderisk.Infer.Solver.Solve" consumes.
--                    gateFactor, priorOf, readAt — the model as /factors/.
--
--   'TabularModel' s   THIS CLASS.
--                    gateRow, priorRow, readFrame — the model /pointwise/,
--                    cell by cell over a finite frame.
-- @
--
-- Given an instance of 'TabularModel', "Spyderisk.Likelihood.Impl.Carrier.Table"
-- and "Spyderisk.Likelihood.Impl.Carrier.Factored" fill in
-- 'LikelihoodCalculationModelSemantics' for a table-shaped carrier:
--
-- @
--   instance ('TabularModel' s, 'Semiring' s) => 'LikelihoodCalculationModelSemantics' ('Spyderisk.Likelihood.Impl.Carrier.Table.Tab' s)
--   instance ('TabularModel' s, 'Semiring' s) => 'LikelihoodCalculationModelSemantics' ('Spyderisk.Likelihood.Impl.Carrier.Factored.Fac' s)
-- @
--
-- It is also read directly, with no carrier at all, by
-- "Spyderisk.Infer.Solver.Enumerate", which evaluates the model at full
-- instantiations instead of combining factors.  Every oracle model shipped
-- with this library — "Spyderisk.Likelihood.Impl.Value.SemiBool" and its
-- neighbours — is a 'TabularModel' instance, and no other; a representation
-- with no finite frame, or whose content is a joint rather than a table of
-- rows, implements 'LikelihoodCalculationModelSemantics' directly instead.
--
-- == Where the semiring is required
--
-- 'Math.Semiring.<+>' and 'Math.Semiring.<.>' are the operations
-- 'Spyderisk.Likelihood.Impl.Carrier.Table.Tab' implements
-- 'Math.ValuationAlgebra.marginalise' and 'Math.ValuationAlgebra.combine'
-- with.  'Semiring' is therefore an instance context where a carrier is
-- constructed and where "Spyderisk.Infer.Solver.Enumerate" folds rows
-- together, and appears nowhere in the description of a gate.
--
-- Four of the six semirings here are the Boolean one:
--
-- @
--   B      ({0,1}, ∨, ∧)     reachability
--   Lvl s  ({0,1}, ∨, ∧)     levels — the LEVEL is the state, not the weight
--   Ms     ({0,1}, ∨, ∧)     multisets of levels, likewise
--   Cn     ({0,1}, ∨, ∧)     (mean, concentration), likewise
--   Poss   (Olik, max, min)  the likelihood scale itself — and the one carrier
--                            that violates the unit-mass law below
--   P      (ℝ≥0, +, ×)       probability — the one genuinely weighted instance
-- @
--
-- For the four Boolean rows a factor is a __relation__: 'gateRow' answers "is
-- this combination admissible?", 'Math.ValuationAlgebra.marginalise' is
-- existential quantification, and the likelihood lives in 'MState' rather than
-- in @s@.  Only @P@ puts arithmetic in the weight, and it is the only
-- 'gateRow' here that is not an indicator.
module Spyderisk.Likelihood.API.Tabular
  ( TabularModel(..)
  , states
  ) where

-- 'LikelihoodCalculationModelSemantics' is named only by the haddock above,
-- for the doc links to resolve under @make doc-coverage@; this module builds
-- towards it but does not mention it in code.
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
  (Approximation, LikelihoodCalculationModelSemantics)
-- Likewise 'Semiring': this module does no arithmetic itself.
import Math.Semiring (Semiring)

import Spyderisk.Likelihood.API.Gate (Arity, Gate, Quantifier)
import Spyderisk.Vocab.Population (Population)

-- | __The model, pointwise.__  One cell at a time, over a finite state space.
--
-- A /construction path/ to 'LikelihoodCalculationModelSemantics': given an instance of this class,
-- "Spyderisk.Likelihood.Impl.Carrier.Table" and
-- "Spyderisk.Likelihood.Impl.Carrier.Factored" can be filled in, and
-- "Spyderisk.Infer.Solver.Enumerate" can evaluate the model with no carrier at
-- all.  A representation with no finite frame, or whose content is a joint
-- rather than a table of rows, implements 'LikelihoodCalculationModelSemantics' directly.
--
-- @s@ is whatever a cell holds; 'Semiring' is required where cells are
-- /folded/, which is a carrier's business and
-- "Spyderisk.Infer.Solver.Enumerate"'s.  See the module header for the
-- instance table — four of the six semirings here are Boolean, and for those
-- @s@ is an admissibility bit while the modelling content sits in 'MState'.
--
-- == The faithfulness law
--
-- Stated where @s@ is a 'Semiring', which is every use that folds these rows.
--
-- __Every factor this class manufactures must have unit mass.__
--
-- @
--   ssum [ priorRow n v k       | k     <- frame ]  ==  one
--   ssum [ gateRow g ks child   | child <- frame ]  ==  one   (for every ks)
-- @
--
-- This is a constraint on /which/ valuations are handed to the algebra, and so
-- is independent of V1--V5, which constrain 'Math.ValuationAlgebra.combine'
-- and 'Math.ValuationAlgebra.marginalise' alone: the axioms say the algorithm
-- computes @(⊗ φᵢ)↓x@ and say nothing about whether that object is the model.
--
-- __Unit mass is exactly the condition.__  Marginalising a factor away leaves
-- its mass behind:
--
-- @
--   (φ_A ⊗ φ_B)↓A  =  φ_A ⊗ (⊕_b φ_B b)  =  φ_A ⊗ mass φ_B
-- @
--
-- by distributivity, which is V5 itself.  At @mass = one@ it is a no-op.
-- Otherwise an unrelated class contaminates the answer, and how it does so
-- depends on the semiring: under @(+, ×)@ the contamination is a uniform
-- scalar and 'readFrame' divides it out; under @(max, min)@ it is a __clamp__,
-- and @min@ is not invertible.
--
-- This is the condition that makes @⊗ φᵢ@ a /network/ rather than an arbitrary
-- product: \"conditionals sum to one\" for a Bayesian network, \"conditionals
-- have max one\" for a min-based possibilistic one (Benferhat, Dubois \&
-- Prade).
--
-- __It applies to model-boundary factors only.__  A junction tree's messages
-- are marginals of partial products and are legitimately unnormalised; the
-- carriers are Frobenius-style rather than Markov.
--
-- __Status: 'Spyderisk.Likelihood.Impl.Value.SemiOrdinal.Poss' violates it__, and
-- that is the one place any carrier here does.  See
-- @faithful\/DEFECT-the-ordinal-prior-has-no-unit-mass@.
--
-- == The state of a class
--
-- A class's __state__ is what it can be, and every instance answers
-- differently: a /count/ of firing instances, a /level/ on the ordinal scale, a
-- /bit/.  'MState' names it, and 'gateRow', 'priorRow', 'driven' and
-- 'readFrame' all speak it rather than an index.
--
-- The carrier indexes states by @Int@, and 'stateAt' is the one place the two
-- meet; past it nothing is positional.  So a frame may be something other than
-- a count — a multiset of levels, a mean-and-concentration pair — with no
-- algorithm noticing.
class Population (MPop s) => TabularModel s where
  -- | What this instance reports about one class.
  type MVal s
  -- | The population a class carries.
  type MPop s
  -- | __What one class can be.__  A count, a level, a bit, a multiset.
  type MState s

  -- | How many states this instance gives a class of that population.
  --
  -- Ambiguous in @s@ (@MPop@ is not injective), so it is called by type
  -- application: @frameSize \@s pop@.
  --
  -- @n + 1@ for a count-frame carrier — the sufficient statistic of @n@
  -- exchangeable Boolean instances.  2 for a carrier that keeps a Boolean
  -- summary, which is then approximating and should say so.
  frameSize :: MPop s -> Int

  -- | This instance's own claim about how it approximates a population.  See
  -- 'Approximation'.  Ambiguous in @s@, so call it by type application:
  -- @frameApproximates \@s@.
  frameApproximates :: Approximation

  -- | The state a carrier's index stands for, for a class of that population.
  --
  -- @stateAt p i@ for @0 <= i < frameSize p@.  __Takes the population, not the
  -- frame size__: a class's state space is determined by what the class stands
  -- for, and 'frameSize' is derived from the state space.
  --
  -- __Law.__  @'states' p == [ 'stateAt' p i | i <- [0 .. 'frameSize' p - 1] ]@
  -- — checked by @model\/state-indexing-agrees@ in "Test.Infer.TabularModelSpec".
  stateAt :: MPop s -> Int -> MState s

  -- | The value meaning __"does not fire"__.
  --
  -- @0@, @LNegligible@, @False@ — a property of the semiring's reading of the
  -- model.
  --
  -- Two things need it, both starting an ascent:
  -- 'Spyderisk.Infer.Solver.Unroll.unroll', which pins the constants standing
  -- in for a feedback parent below its first level, and
  -- 'Spyderisk.Infer.Solver.Solve.kleeneAll', whose floor it is.
  noFire :: MVal s

  -- | One row of a gate's factor: given the parents' states and the child's,
  -- what weight does the model assign?
  --
  -- At population 1 this is an indicator: gates are deterministic given their
  -- parents, which is Zhang \& Poole's causal independence, so a gate's
  -- in-degree costs nothing exponential.  Over counts it stays an indicator for
  -- the three count-determined arities and becomes an occupancy distribution
  -- for @ManyToOne@.
  --
  -- __Five of the six instances here are that indicator__, written out:
  -- @gateRow g ks child = indicator (f ks == child)@ for the gate's own
  -- deterministic @f@ — 'Spyderisk.Likelihood.Impl.Value.SemiProb.gateOut',
  -- @gateGrade@, and so on.  Only
  -- 'Spyderisk.Likelihood.Impl.Value.SemiProb.P' returns a weight that is not an
  -- indicator, the gate being genuinely stochastic there (the @ManyToOne@
  -- occupancy sum).  A valuation algebra has no operation that applies a
  -- function, so this method /encodes a function as its graph/: the set of
  -- (parents, child) pairs it admits.
  gateRow :: Gate (MPop s) -> [MState s] -> MState s -> s

  -- | The prior's factor over a class's whole frame.
  --
  -- For @N@ exchangeable instances each holding independently at rate @p@ this
  -- is the __binomial__ @C(N,k) p^k (1-p)^(N-k)@.  At @N = 1@ it degenerates
  -- to @(1-p, p)@.
  priorRow :: MPop s -> MVal s -> MState s -> s

  -- | Read an answer from a class's whole frame: every state, with its weight.
  --
  -- Each weight arrives __labelled with the state it belongs to__, so nothing
  -- about the carrier's indexing leaks here.  This is where a representation
  -- renormalises, if its semiring has anything to renormalise, and where it
  -- decides what \"the likelihood of this class\" /means/ when the class is a
  -- population — see the instances.
  readFrame :: [(MState s, s)] -> MVal s

  -- | __The wiring.__  Given an edge's arity and quantifier, the parent and
  -- child populations, and the parent's state, the weight that the child lands
  -- in that state.
  --
  -- For a count-determined arity this is an indicator; for @ManyToOne@ it is
  -- the occupancy distribution over the tiling the arity fixes
  -- ("Spyderisk.Vocab.Cardinality").
  --
  -- __Polarity is not a parameter__: a negative edge is the same computation on
  -- the complementary parent state, a relabelling of the parent's frame.
  --
  -- __Law.__ @'Math.Semiring.ssum' [ driven ar q nP nC h j | j <- states nC ]@
  -- is 'Math.Semiring.one', for every arity, quantifier and state.  Checked by
  -- @wiring\/every-branch-is-a-distribution@ in "Test.Infer.WiringSpec".
  --
  -- A carrier whose frames cannot hold a count implements this as an error;
  -- "Test.Infer.WiringSpec" records which do.
  driven :: Arity -> Quantifier
         -> MPop s -> MPop s -> MState s -> MState s -> s

-- | Every state a class of that population can be in, in the carrier's index
-- order.
--
-- Derived from 'frameSize' and 'stateAt'.  Ambiguous in @s@, so call it by
-- type application: @states \@s pop@.
states :: forall s. TabularModel s => MPop s -> [MState s]
states p = [ stateAt @s p i | i <- [0 .. frameSize @s p - 1] ]
