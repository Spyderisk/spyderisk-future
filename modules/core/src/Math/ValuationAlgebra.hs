{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilies #-}
-- | __The interface every solver reads.__  Two operations, five laws, and no
-- mention of direction, values, or probability.
--
-- A valuation is a /value/ carrying a set of variables ('Domain') and
-- supporting combination and marginalisation.  Every algorithm in
-- "Math.LocalComputation.Algorithm" is written against this and nothing else, which
-- is what lets one solver run over five carriers.
--
-- @
--   "Math.ValuationAlgebra"         ValuationAlgebra  what the solvers read
--   "Math.Semiring"                 Semiring          what a carrier is built over
--                                   Idempotent        the marker, on a scalar
--   "Math.Lattice"                  Lattice           ⊔, ⊑ — the ⊕-induced order
--                                   IdempotentValuation
--                                                     the marker, on a carrier
--                                   lascend           the fixpoint ascent
--   "Math.LocalComputation.Frame"   Frame             what a table-shaped carrier
--                                                     needs and the algebra does not
--   "Math.LocalComputation.Approx"  Summary           what a non-closed family is
--                                   Approximates      the one datum it needs, and
--                                                     the algebra it is stated in
-- @
module Math.ValuationAlgebra
  ( -- * Variables and domains
    VarId
  , Domain
  , domain
  , domEmpty
  , domSingleton
  , domUnion
  , domUnions
  , domMeet
  , domSubset
  , domMinus
    -- ** Choosing a variable out of a domain
  , domLookupMin
  , domMinimumOn
    -- ** Deriving another structure from a domain
  , domToMap
  , domPairs
  , domChunksOf
  , domElems
  , domKeySet
    -- * The interface
  , ValuationAlgebra(..)
  , combineAll
    -- * Approximate carriers
  , LaxValuationAlgebra(..)
    -- * The order every fibrewise sum induces.  Defined in "Math.Lattice".
  , Lattice(..)
  , IdempotentValuation
  , OrderedValuationAlgebra
    -- * The full structure: neutral and null elements, and a fibrewise sum
  , SemiringValuationAlgebra(..)
  , vExtend
    -- * The strict case, as a wrapper
  , Exact(..)
  ) where

import Data.Map.Strict (Map)
import Data.Set (Set)

import qualified Math.Set as MSet

import Math.Graph (NodeId)
import Math.Lattice (IdempotentValuation, Lattice(..))
import Math.Metric (MetricSpace(..))

-- ---------------------------------------------------------------------------
-- Variables

-- | A variable a valuation may be about.
--
-- The variables are the nodes of the graph a factorisation came from, so this
-- is 'Math.Graph.NodeId'.
type VarId = NodeId

-- ---------------------------------------------------------------------------
-- Domains

-- | The __domain__ of a valuation: a finite /set/ of variables.
--
-- A 'Math.Set.Set', so @==@ is set equality and no operation below can depend
-- on an order the mathematics does not have. A factor mentions a variable or
-- it does not, so duplicates carry no information and 'domain', the
-- normaliser from an arbitrary list, discards them.
--
-- __The vocabulary is closed.__ Everything a solver does to a domain is one
-- of the functions on this page, and each is a set operation. Two hand back
-- something that is not one, and both say why: 'domElems' gives an order,
-- and 'domKeySet' gives the underlying "Data.Set" to the libraries whose
-- signatures name it.
type Domain = MSet.Set VarId

-- | Normalise an arbitrary list of variables into a 'Domain'.
--
-- \(O(n \log n)\).
domain :: [VarId] -> Domain
domain = MSet.fromList

-- | The empty domain: what a valuation on no variables is about.
domEmpty :: Domain
domEmpty = MSet.empty

-- | The domain of a single variable — the shape 'marginalise' is asked for
-- when a caller wants one class's answer.
domSingleton :: VarId -> Domain
domSingleton = MSet.singleton

-- | Set union.  \(O\bigl(m \log\bigl(\frac{n}{m}+1\bigr)\bigr)\), \(m \leq
-- n\) the two domains' sizes.
domUnion :: Domain -> Domain -> Domain
domUnion = MSet.union

-- | The union of many domains — every variable some factor mentions.
--
-- \(O(\sum_i n_i \log n)\), against re-sorting the concatenation of them all.
domUnions :: [Domain] -> Domain
domUnions = MSet.unions

-- | Set intersection.  \(O\bigl(m \log\bigl(\frac{n}{m}+1\bigr)\bigr)\),
-- \(m \leq n\).
domMeet :: Domain -> Domain -> Domain
domMeet = MSet.intersection

-- | Set difference.  \(O\bigl(m \log\bigl(\frac{n}{m}+1\bigr)\bigr)\),
-- \(m \leq n\).
domMinus :: Domain -> Domain -> Domain
domMinus = MSet.difference

-- | Containment.
--
-- __Cost.__  \(O\bigl(m \log\bigl(\frac{n}{m}+1\bigr)\bigr)\), \(m \leq n\).
-- This is on the hot path:
-- 'Math.LocalComputation.Algorithm.JunctionTree.buildJoinTree' calls it once per
-- (clique, factor) pair.
domSubset :: Domain -> Domain -> Bool
domSubset = MSet.isSubsetOf

-- ---------------------------------------------------------------------------
-- Choosing a variable

-- | Some variable of the domain, chosen canonically, or 'Nothing' if it is
-- empty.  \(O(\log n)\).
domLookupMin :: Domain -> Maybe VarId
domLookupMin = MSet.lookupMin

-- | The variable minimising a score — an elimination position, a fill count.
-- \(O(n)\).
domMinimumOn :: Ord b => (VarId -> b) -> Domain -> Maybe VarId
domMinimumOn = MSet.minimumOn

-- ---------------------------------------------------------------------------
-- Deriving another structure

-- | One entry per variable: the map a readout builds when it answers for
-- every class of a domain.  \(O(n)\).
domToMap :: (VarId -> a) -> Domain -> Map VarId a
domToMap = MSet.toMap

-- | Every unordered pair of distinct variables, as @(x, y)@ with @x < y@ —
-- what a pairwise summary and a moral graph both range over.
domPairs :: Domain -> [(VarId, VarId)]
domPairs = MSet.pairs

-- | Split a domain into blocks of at most @n@ variables, which is how a
-- width-bounded carrier narrows a factor it cannot afford whole.
domChunksOf :: Int -> Domain -> [Domain]
domChunksOf = MSet.chunksOf

-- | The variables in ascending order.
--
-- __The one function here that answers with a sequence.__  Two uses are
-- legitimate and there is no third: as a generator, where it means
-- \"for each variable\" and nothing downstream reads the order; and where a
-- /position/ is genuinely meant, which in this library is
-- "Math.LocalComputation.Frame" and the assignment vectors a table is keyed
-- by.
domElems :: Domain -> [VarId]
domElems = MSet.toAscList

-- | The domain as a "Data.Set", for the @Data.Map@ operations that select by
-- a set of keys — 'Data.Map.restrictKeys' and 'Data.Map.withoutKeys', which
-- is what a fixpoint solver holds a component's beliefs apart with.
--
-- \(O(1)\); see 'Math.Set.toDataSet' for why it costs nothing to expose.
domKeySet :: Domain -> Set VarId
domKeySet = MSet.toDataSet

-- ---------------------------------------------------------------------------
-- The interface

-- | Combination and marginalisation (Shenoy--Shafer).
--
-- __Laws.__  After P. P. Shenoy and G. Shafer, /Axioms for probability and
-- belief-function propagation/, UAI 4, 1990
-- (<https://doi.org/10.1016/B978-0-444-88650-7.50019-6>).  All five are
-- checked against every carrier in "Test.Infer.ValuationSpec".
--
-- [V1 labelling]
--     @vDomain (combine f g) = vDomain f \`domUnion\` vDomain g@
--
-- [V2 commutative semigroup]
--     @combine@ commutative and associative
--
-- [V3 projection]
--     @vDomain (marginalise x f) = x@, whenever @x \`domSubset\` vDomain f@
--
-- [V4 transitivity of projection]
--     @marginalise z (marginalise y f) = marginalise z f@ for
--     @z ⊆ y ⊆ vDomain f@
--
-- [V5 combination--marginalisation]
--     @marginalise x (combine f g) = combine f (marginalise (x \`domMeet\` y) g)@
--     where @x = vDomain f@ and @y = vDomain g@.
--
-- __V5 is the licence to marginalise /before/ combining__, and so the licence
-- to compute locally: under it the junction tree's messages are the marginals
-- of the global combination.  For a semiring-valued instance it holds exactly
-- when @'Math.Semiring.<.>'@ distributes over @'Math.Semiring.<+>'@ —
-- distributivity /is/ locality.
--
-- An instance satisfying V1--V4 but only approximating V5 still runs, and its
-- answer may then depend on which join tree was built.  Every carrier here
-- satisfies all five; where a carrier is approximate, the error is elsewhere —
-- see "Math.LocalComputation.Approx" and "Test.Infer.ApproxSpec".
class ValuationAlgebra v where
  -- | Which variables this valuation is about.  Must be in 'domain' normal form.
  vDomain :: v -> Domain

  -- | @⊗@.  Pointwise on the union of the two domains.
  combine :: v -> v -> v

  -- | @↓x@.  Sum out everything outside @x@.  Requires
  -- @x \`domSubset\` vDomain v@.
  marginalise :: Domain -> v -> v

-- | 'combine' folded over a __non-empty__ list.
--
-- Partial: a valuation algebra is a semigroup, not a monoid, so there is no
-- identity to return for @[]@.  Every caller has a non-empty list, because
-- "Math.LocalComputation.Algorithm" emits one factor per node.
combineAll :: ValuationAlgebra v => [v] -> v
combineAll (f : fs) = foldl' combine f fs
combineAll []       =
  error "Math.ValuationAlgebra.combineAll: empty (see the haddock)"

-- ---------------------------------------------------------------------------
-- Approximate carriers

-- | __A carrier that satisfies V1--V5 only up to a tolerance.__
--
-- Every carrier here is one of these; an /exact/ carrier is the case where the
-- metric is discrete and the tolerance is zero, which is what 'Exact'
-- packages.
--
-- __Law.__
--
-- [L1 lax V1--V5]
--     Each of V1--V5 holds with @==@ replaced by
--     @'Math.Metric.withinEps' 'vEps'@.  At @'vEps' = 0@ under the discrete
--     metric this /is/ V1--V5.  Checked in "Test.Infer.SemiringValuationSpec".
--
-- __Placement.__  An approximating carrier retracts at 'marginalise' and never
-- at 'combine'.  That is not enough to make the answer schedule-independent:
-- for a width-bounded carrier schedule invariance fails in the middle band by
-- up to 0.25, measured in "Test.Infer.ScheduleSpec".  A carrier with
-- @'vEps' > 0@ must therefore have its answers reported together with the
-- order policy that produced them.
class (ValuationAlgebra v, MetricSpace v) => LaxValuationAlgebra v where
  -- | The tolerance this carrier claims.  Ambiguous in @v@, so it is called by
  -- type application: @vEps \@(Tab P)@.
  vEps :: Double

-- ---------------------------------------------------------------------------
-- The full structure

-- | __The valuation algebra with its neutral and null elements, and the sum
-- that marginalisation folds.__
--
-- 'ValuationAlgebra' exposes two of this structure's four operations.  This
-- class supplies the rest, and with them the algebra is the one the literature
-- describes: a __semiring induced valuation algebra__ (J. Kohlas and N.
-- Wilson, /Semiring induced valuation algebras/, AIJ 172, 2008,
-- <https://doi.org/10.1016/j.artint.2008.03.003>), equivalently a valuation
-- algebra __with neutral and null elements__ (M. Pouly and J. Kohlas,
-- /Generic Inference: A Unifying Theory for Automated Reasoning/, Wiley 2011,
-- <https://www.wiley.com/en-us/Generic+Inference:+A+Unifying+Theory+for+Automated+Reasoning-p-9780470527016>).
--
-- == The structure
--
-- Each /fibre/ \(\Phi_d\) is a commutative semiring under @('vPlus',
-- 'combine', 'vZero', 'vOne')@.  The union \(\Phi = \bigsqcup_d \Phi_d\) is
-- __not__ a 'Math.Semiring.Semiring': the units are per-fibre, and
-- annihilation moves the domain,
--
-- @
--   vZero env d \`combine\` f  =  vZero env (d ∪ vDomain f)
-- @
--
-- The structure is a /functor/ from the lattice of domains into commutative
-- semirings, with 'vExtend' as the action on morphisms.  'vExtend' is a
-- semiring homomorphism; 'marginalise' is @'vPlus'@-linear but not
-- @'combine'@-linear, and the one identity relating them,
--
-- \[ \downarrow (f \otimes \uparrow g) \;=\; (\downarrow f) \otimes g, \]
--
-- __is V5__ — the projection formula, or Frobenius reciprocity for
-- \(\downarrow \dashv \uparrow\).  In the Boolean case that adjunction is
-- Lawvere's \(\exists \dashv \pi^*\).
--
-- __Laws.__  C1--C6, checked in "Test.Infer.SemiringValuationSpec".  They are
-- stated here as equations; a carrier that is also a 'LaxValuationAlgebra'
-- satisfies them up to @'Math.Metric.withinEps' 'vEps'@ instead, and that is
-- how the test checks them.
--
-- [C1 distributivity]
--     @combine f (vPlus g h) = vPlus (combine f g) (combine f h)@.  This is V5
--     at a fixed domain.
--
-- [C2 marginalisation is a sum]
--     @marginalise@ is the @'vPlus'@-fold over the states summed out.
--
-- [C3 units]
--     @combine (vOne env d) f = f@ for @d ⊆ vDomain f@;
--     @vPlus (vZero env d) f = f@ at @d = vDomain f@;
--     and @combine (vZero env d) f = vZero env (d ∪ vDomain f)@: annihilation
--     __moves the domain__.
--
-- [C6 index]
--     @vDomain (vZero env d) == domain d == vDomain (vOne env d)@.  The
--     constants land on the domain they were asked for, so 'Domain' is the
--     index of the fibration and 'Env' is ambient.
--
-- [C4 the induced order]
--     @vLte f g@ iff @vPlus f g == g@, at equal domains.  This is the natural
--     order of the fibre's semiring, and it is what 'Lattice' 's @⊑@ means.
--
-- [C5 the join is the sum]
--     @vJoin f g == vPlus f g@, at equal domains.  Not an accident of any
--     carrier: 'Lattice' is a superclass of this class precisely so that @⊔@
--     has one definition, and a carrier providing a second one is wrong rather
--     than unusual.
--
-- C4 and C5 hold for every instance.  What does __not__ follow is that @⊑@ is
-- a partial order or @⊔@ a join — that needs @f ⊕ f = f@, which is
-- 'IdempotentValuation' and which @Tab P@ lacks.  Checked by
-- @lattice\/THE-JOIN-IS-THE-SUM@ and @lattice\/THE-ORDER-IS-THE-INDUCED-ONE@.
--
-- == The independent axes
--
-- 'ValuationAlgebra' → 'SemiringValuationAlgebra' is the one chain, and
-- 'Lattice' sits on it rather than beside it: a fibrewise sum induces an
-- order, so a carrier with @⊕@ can always answer @⊔@ and @⊑@ (C4, C5).  The
-- /metric/ is genuinely independent — a semiring induced valuation algebra is
-- defined without one (Kohlas and Wilson, above).
--
-- @
--   ValuationAlgebra  ──▶  SemiringValuationAlgebra   ⊗, ↓  then  ⊕, z_d, e_d
--         │                    ▲          │
--         │                    │          └─▶ IdempotentValuation   ⊕ is a join
--         │                 Lattice ⊔, ⊑
--         │
--         └─ MetricSpace / LaxValuationAlgebra        how wrong am I
-- @
--
-- @Tab P@ is a 'SemiringValuationAlgebra', hence a 'Lattice', and is __not__ an
-- 'IdempotentValuation': @(ℝ≥0, +, ×)@ is not idempotent, so its @⊔@ computes
-- but does not order.  That is the whole of what a fixpoint solver is refused
-- for, and it is refused at the marker rather than by a missing instance.
--
-- __Remark.__ V5 is the Frobenius structure "Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics"
-- names when it calls the carriers Frobenius-style rather than Markov, and
-- 'Spyderisk.Likelihood.API.LikelihoodCalculationModel' is the other place a conjunction of
-- this structure with an order is spelled out.
class (ValuationAlgebra v, Lattice v) => SemiringValuationAlgebra v where
  -- | __The algebra's ambient setup__ — what selects /which/ valuation algebra
  -- this is, as opposed to which element of it.
  --
  -- The literature constructs a valuation algebra from a triple: a set of
  -- variables, __a frame \(\Omega_X\) for each of them__, and a semiring.
  -- Different frames give a different algebra, not a different value, so the
  -- frame assignment is a parameter of the whole structure; this type is it.
  --
  -- Two halves, differing in kind:
  --
  -- @
  --   the signature   VarId -> Int     DERIVED from the model's populations
  --                                    through 'Spyderisk.Likelihood.Impl.Carrier.frameSize'
  --   the policy      a carrier's dial CHOSEN — e.g. a Width for
  --                                    "Math.LocalComputation.Carrier.Factored"
  -- @
  --
  -- __One 'Env' serves every domain__: a frame belongs to one fibre, an 'Env'
  -- describes them all.  Fixing one puts you inside a single algebra, whose
  -- fibration is over 'Domain'.
  --
  -- It is __value-level__: carrier policies live in fields rather than in
  -- types.
  type Env v

  -- | @⊕@ __at a fixed domain__: combining alternatives, where 'combine' is
  -- combining evidence.  Requires @vDomain f == vDomain g@.
  --
  -- This is the operation 'marginalise' folds, exposed binary.  It is not
  -- derivable from 'combine' and 'marginalise' — those give only the /n/-ary
  -- form applied to a factor one already holds.
  vPlus :: v -> v -> v

  -- | \(z_d\), the __null__ element on that domain: the impossible belief.
  vZero :: Env v -> Domain -> v

  -- | \(e_d\), the __neutral__ element on that domain: the vacuous belief, and
  -- the identity of 'combine'.  This is the identity @combineAll@ has no way to
  -- return for an empty list.
  vOne :: Env v -> Domain -> v

-- | \(\uparrow\), __vacuous extension__: lift a valuation onto a larger domain.
--
-- Defined as @'combine' f ('vOne' env d)@.  A semiring homomorphism (see
-- 'SemiringValuationAlgebra'), and the map that makes the family a functor.
--
-- __Only the constants need an 'Env'__: 'combine' and 'marginalise' determine
-- their target fibre from their arguments — the union of two domains, or a
-- sub-domain of one — while a constant has no source to read it from.
vExtend :: SemiringValuationAlgebra v => Env v -> Domain -> v -> v
vExtend env d f = combine f (vOne env d)

-- | A valuation algebra whose fibres really are lattices and whose combination
-- respects the order.  What a cyclic solver runs under.
--
-- __The laws__, and the only ones linking the two structures:
--
-- [fibred ⊔]      @vDomain (vJoin f g) == vDomain f@, for @f@, @g@ on equal
--                 domains
-- [monotone ⊗]    @vLte f g@ implies @vLte (combine f h) (combine g h)@
--
-- The second is what a solver consumes: it makes the step function monotone,
-- hence makes Kleene iteration converge to the /least/ fixpoint rather than to
-- an arbitrary one.  It holds for an idempotent semiring, @<.>@ distributing
-- over the join.  Checked by @lattice\/combination-is-monotone@.
--
-- A constraint synonym, introducing no operations.  The order half is
-- 'IdempotentValuation' and not 'Lattice', which is the whole content of the
-- distinction: every 'Math.ValuationAlgebra.SemiringValuationAlgebra' has a
-- 'Lattice', and only some have an order to ascend.
type OrderedValuationAlgebra v = (ValuationAlgebra v, IdempotentValuation v)

-- ---------------------------------------------------------------------------
-- The strict case

-- | __An exact carrier, as a lax one.__  The discrete metric at tolerance
-- zero.
--
-- @'dist' a b@ is 0 when @a == b@ and 1 otherwise, and @'vEps' = 0@ — so
-- @'Math.Metric.withinEps' 0@ is equality and every lax law reads as its
-- strict form.
--
-- The discrete metric satisfies M1--M3.  M4 is weakened: unequal domains give
-- unequal valuations and hence distance 1, which is finite where M4 demands
-- infinite.  No lax law compares across fibres, so nothing here reads it.
newtype Exact v = Exact { unExact :: v }
  deriving (Eq, Show)

instance Eq v => MetricSpace (Exact v) where
  dist a b = if a == b then 0 else 1

instance ValuationAlgebra v => ValuationAlgebra (Exact v) where
  vDomain (Exact f)         = vDomain f
  combine (Exact f) (Exact g) = Exact (combine f g)
  marginalise x (Exact f)   = Exact (marginalise x f)

instance (ValuationAlgebra v, Eq v) => LaxValuationAlgebra (Exact v) where
  vEps = 0

-- | Pointwise through the wrapper: exactness is a claim about the /metric/,
-- and changes neither the order nor whether it is one.
instance Lattice v => Lattice (Exact v) where
  vJoin (Exact f) (Exact g) = Exact (vJoin f g)
  vLte  (Exact f) (Exact g) = vLte f g

instance IdempotentValuation v => IdempotentValuation (Exact v)

-- | No @'Eq' v@: the wrapped carrier's ⊕ and units are lifted unchanged, and
-- only the /metric/ needs equality.  A carrier with no 'Eq' is a
-- 'SemiringValuationAlgebra' under 'Exact', and not a lax one.
instance SemiringValuationAlgebra v => SemiringValuationAlgebra (Exact v) where
  type Env (Exact v) = Env v
  vPlus (Exact f) (Exact g) = Exact (vPlus f g)
  vZero env d               = Exact (vZero env d)
  vOne  env d               = Exact (vOne  env d)
