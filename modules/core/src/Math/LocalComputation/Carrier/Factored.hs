{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE TypeFamilies #-}

-- | The __factored__ carrier: a valuation is a /product of narrow tables/.
--
-- @
--   Φ_x  =  { ∏ᵢ tᵢ  |  dom tᵢ ⊆ x,  |dom tᵢ| ≤ w }
-- @
--
-- One parameter, the width @w@, interpolating between the two things we
-- actually want to compare:
--
-- @
--   w = 1      every part is a single variable: total independence.  This is
--              what a propagator carrying one marginal per node represents.
--   w          parts up to width w: mini-bucket elimination (R. Dechter and
--              I. Rish, /Mini-buckets: a general scheme for bounded
--              inference/, Journal of the ACM 50(2), 2003, 107--153,
--              <https://doi.org/10.1145/636865.636866>).
--   w = ∞      one part, the whole joint: exactly "Math.LocalComputation.Carrier.Table".
-- @
--
-- __The width is a field, not a type parameter.__  It is carried by every
-- valuation ('facWidth'), so it can be chosen at runtime, differ between two
-- regions of one model, and be refined at any point by 'facAt' — the use
-- Dechter and Rish's i-bound was invented for.
-- 'Math.LocalComputation.Policy.Width' is the type,
-- the same one the mini-bucket /schedule/ uses — see
-- @eliminate\/MINI-BUCKET-AND-THE-FACTORED-CARRIER-ARE-NOT-THE-SAME-KNOB@ for
-- why the two knobs are nonetheless different knobs.
--
-- __At width 1 the carrier is rank-one__, and a rank-one carrier cannot
-- represent a /coupling/: a factor relating several variables is not a product
-- of per-variable distributions, so retracting it on the way in deletes the
-- content that factor carried.  A propagator that applies each node's logic to
-- its parents' marginals holds the input factor exactly and approximates only
-- what leaves it; a width of @maximum in-degree + 1@ is that algorithm, stated
-- in the valuation language.  Lowering the width approximates further, and
-- raising it reaches exactness.
--
-- __Where the approximation is.__  Exactly one site:
--
-- @
--   combine       exact and free — concatenating parts stays in the family
--   marginalise   LOSSY — a bucket wider than w is split (see 'splitTab')
--   facAt         LOSSY — narrowing splits every part that no longer fits
--   facExact      exact — the table as a single part, at its own width
--   facDeferred   exact — a part that has not been built, at its own width
-- @
--
-- __A part need not exist yet.__  'Part' is either a table or a frame with a
-- closed form for its marginals, and 'splitPart' takes each chunk from that
-- closed form rather than from a table it first materialises.  A producer with
-- a cheap marginal — a gate, in "Spyderisk.Likelihood.Impl.Carrier.Factored" — therefore
-- pays \(O(2^{w})\) per chunk instead of building \(2^{n}\) cells to throw
-- most of them away.  Which of the two a valuation holds changes no answer and
-- no law: 'facParts' materialises either.
--
-- Note the inversion relative to the exact carrier: here 'combine' is the
-- cheap operation and 'marginalise' is where work and error happen, because a
-- product of factors is /already/ the normal form.
module Math.LocalComputation.Carrier.Factored
  ( Fac(..)
  , Width(..)
    -- * Parts
  , Part(..)
  , partFrame
  , partTab
  , partMarginal
  , splitPart
  , facPartList
  , facParts
  , facDense
  , facDeferred
  , facCells
  , facIsDeferred
  , facAt
  , facExact
  , facRetract
  , splitTab
  , chunksOf
  , facExpand
  , facBottom
    -- * The specification
  , facCombineSpec
  , facMarginaliseSpec
  ) where

import Data.List (partition)

import Math.LocalComputation.Approx
import Math.LocalComputation.Carrier.Table
import Math.LocalComputation.Frame
import Math.LocalComputation.Policy (Width(..))
import Math.Lattice
import Math.Semiring
import Math.ValuationAlgebra

-- | A product of parts, each of domain size at most 'facWidth'.
--
-- __Invariant.__  @length (tabDom p) <= unWidth w@ for every part @p@.
-- Established by 'facRetract' and preserved by every operation.  The empty
-- product is the unit valuation on the empty domain, so unlike
-- 'Math.ValuationAlgebra.combineAll' this type /does/ have one.
data Fac s = Fac
  { facWidth :: !Width
    -- ^ The largest part this valuation may store.  'combine' and
    -- 'marginalise' take no configuration, so the budget has to travel with
    -- the value; this is where it travels.
  , facPartList :: [Part s]
  }

-- | __One part of the product, materialised or not.__
--
-- A 'Dense' part is a table that exists; a 'Defer'red one is a table that
-- /could/ exist, given as its frame together with a closed form for its
-- marginal onto any sub-domain.  The two are interchangeable in meaning —
-- @'Defer' fr k@ denotes the table @k ('frameDomain' fr)@ — and differ only in
-- what has been paid for.
--
-- __Why the constructor takes a marginal and not a row function.__  A row
-- function would let a part answer a cell without building the table, but
-- 'splitPart' does not want cells: it wants the table summed onto a chunk, and
-- reaching that through rows costs the whole cross-product regardless.  Taking
-- the marginal as the primitive is what lets a producer supply a closed form
-- for it — see "Spyderisk.Likelihood.Impl.Carrier.Factored", where a gate's chunk
-- marginal is \(O(2^w n)\) against the table's \(O(2^{n+1})\).
--
-- __Obligation on the producer.__  @k d@ must equal
-- @'marginalise' d (k ('frameDomain' fr))@ for every @d ⊆ frameDomain fr@ —
-- the closed form and the dense route must agree.  This is not checkable at
-- the type level and is discharged by
-- @factored\/a-deferred-part-agrees-with-its-dense-table@ in
-- "Test.Infer.FactoredSpec", over every gate shape the model layer builds.
data Part s
  = Dense !(Tab s)
  | Defer Frame (Domain -> Tab s)

-- | The part's frame.  __Never forces a deferred part__, which is the whole
-- point: 'vDomain', 'combine' and the bucket partition in 'marginalise' all
-- run on frames alone.
partFrame :: Part s -> Frame
partFrame (Dense t)   = tabDom t
partFrame (Defer f _) = f

-- | The part as a table, materialising a deferred one at its full frame.
-- \(\prod_v |\Omega_v|\) cells — the cost 'splitPart' exists to avoid.
partTab :: Part s -> Tab s
partTab (Dense t)    = t
partTab (Defer fr k) = k (frameDomain fr)

-- | The part marginalised __onto__ a sub-domain: the closed form when there is
-- one, and the dense route otherwise.
partMarginal :: Semiring s => Part s -> Domain -> Tab s
partMarginal (Dense t)   d = marginalise d t
partMarginal (Defer _ k) d = k d

-- | The parts as tables, materialising every deferred one.
--
-- The accessor callers outside this module use; the field itself is
-- 'facPartList', because a caller that only wants sizes should be asking
-- 'partFrame' instead.
facParts :: Fac s -> [Tab s]
facParts = map partTab . facPartList

-- | A valuation from tables that already exist.
facDense :: Width -> [Tab s] -> Fac s
facDense w = Fac w . map Dense

-- | __A valuation from one part that has not been built__, given its frame and
-- a closed form for its marginals.  The width is the frame's own size, so the
-- part is exact and nothing is split until a 'facAt' asks for less.
--
-- This is how a gate enters the carrier
-- ("Spyderisk.Likelihood.Impl.Carrier.Factored").
facDeferred :: Frame -> (Domain -> Tab s) -> Fac s
facDeferred fr k = Fac (Width (length fr)) [Defer fr k]

-- | How many cells this valuation has __materialised__: the dense parts', and
-- nothing for a deferred part, which has none.
--
-- An observable for the cost claim; the algebra does not use it.  Consumed by
-- @factored\/a-width-bounds-what-is-built@.
facCells :: Fac s -> Int
facCells = sum . map cells . facPartList
  where
    cells (Dense t)  = product (map snd (tabDom t))
    cells (Defer _ _) = 0

-- | Whether any part is still deferred.  For tests that need to say /when/ the
-- materialisation happens, not merely how much of it there is.
facIsDeferred :: Fac s -> Bool
facIsDeferred = any isDefer . facPartList
  where
    isDefer (Defer _ _) = True
    isDefer (Dense _)   = False

-- | Shows a deferred part by its frame alone, so that printing a valuation
-- cannot be what materialises it.
instance Show s => Show (Fac s) where
  show (Fac w ps) = "Fac " ++ show (unWidth w) ++ " " ++ show (map shown ps)
    where
      shown (Dense t)   = show t
      shown (Defer f _) = "<deferred " ++ show f ++ ">"

-- | Materialise the product.  Exponential in the domain; the escape hatch for
-- the operations that genuinely need the joint ('Lattice', the specification
-- below) and for tests.
facExpand :: Semiring s => Fac s -> Tab s
facExpand (Fac _ [])       = mkTab [] (const one)
facExpand (Fac _ (p : ps)) = foldl combine (partTab p) (map partTab ps)

-- ---------------------------------------------------------------------------
-- Entering the family, and moving within it

-- | __Re-budget a valuation.__  Narrowing splits every part that no longer
-- fits, which is lossy; widening keeps the parts as they are, since a part
-- within the old width is within a larger one.
--
-- This is what makes the width a /runtime/ choice: a factor built at one
-- width can be handed to a computation at another, and two regions of one
-- model can be held at different widths and still combined ('combine' takes
-- the larger).  Pinned by @solve\/THE-WIDTH-IS-A-RUNTIME-ARGUMENT@ and
-- @approx\/two-widths-meet-at-the-wider-one@.
facAt :: Semiring s => Width -> Fac s -> Fac s
facAt w (Fac _ ps) = Fac w (compact (concatMap (splitPart w) ps))

-- | 'splitTab' on a 'Part': __the one place the deferred representation pays
-- off.__  A dense part is split as before; a deferred one has each chunk's
-- marginal taken from its closed form, so the full table is never a value and
-- the width bounds what is __built__ rather than only what is kept.
--
-- A part already inside the width is returned untouched — deferred parts
-- included, which is what keeps 'facExact' \'s no-width default exact.
splitPart :: Semiring s => Width -> Part s -> [Part s]
splitPart (Width w) p
  | length fr <= w = [p]
  | otherwise      = [ Dense (partMarginal p c)
                     | c <- domChunksOf w (frameDomain fr) ]
  where fr = partFrame p

-- | __The table itself, as one part.__  Exact: the width is the table's own
-- domain size, so nothing is split.
--
-- This is how a model-boundary factor enters the carrier
-- ("Spyderisk.Likelihood.Impl.Carrier.Factored").  A gate is placed exactly and the
-- caller's 'facAt' decides afterwards what to keep of it: the site of
-- approximation is never the gate factor.
facExact :: Semiring s => Tab s -> Fac s
facExact t = facRetract (Width (length (tabDom t))) t

-- | __Put a table into the family at a given width__, by marginalising it onto
-- chunks of its domain.  The retraction @ρ@ of
-- "Math.LocalComputation.Approx", and literally its
-- 'Math.LocalComputation.Approx.retractAt': the width is this family's
-- 'Math.LocalComputation.Approx.Budget'.
--
-- __Law (retraction).__  @facAt w . facExact = facRetract w@, and a value
-- already inside the family is a fixed point: @facRetract w . facExpand@ is
-- the identity on any @f@ with @facWidth f <= w@, up to the grouping of its
-- parts.  Checked by @approx\/factored-retraction-law@.
facRetract :: Semiring s => Width -> Tab s -> Fac s
facRetract w t = facDense w (splitTab w t)

-- | Split one table into parts no wider than @w@.  __The only lossy step in
-- this module.__
--
-- Chunking rather than splitting to singletons keeps whatever coupling the
-- width allows; the chunks cover the domain, so no variable is lost, and a
-- table already narrow enough is returned untouched (so the family's elements
-- are fixed points — the retraction law).
splitTab :: Semiring s => Width -> Tab s -> [Tab s]
splitTab (Width w) t
  | length (tabDom t) <= w = [t]
  | otherwise = [ marginalise c t
                | c <- domChunksOf w (frameDomain (tabDom t)) ]

-- | Split a list into consecutive runs of at most @n@, the last possibly
-- shorter.  \\(O(|xs|)\\).
chunksOf :: Int -> [a] -> [[a]]
chunksOf _ [] = []
chunksOf n xs = take n xs : chunksOf n (drop n xs)

-- ---------------------------------------------------------------------------
-- The algebra

instance Semiring s => ValuationAlgebra (Fac s) where
  -- Frames only, so a deferred part answers without being built.
  vDomain (Fac _ ps) = domUnions (map (frameDomain . partFrame) ps)

  -- Exact, and free: a product of products is a product.  V1, V2 are then
  -- list concatenation's, up to the order of the parts, which nothing observes.
  --
  -- The width is the LARGER of the two: a width is an upper bound and can only
  -- rise, and `max` is commutative and associative, so V1 and V2 are
  -- undisturbed.
  combine (Fac wa a) (Fac wb b) = Fac (max wa wb) (a ++ b)

  -- Bucket elimination, mini-bucket style.  For each class to be eliminated,
  -- gather the parts mentioning it, group them so that no group exceeds the
  -- width, and sum the class out of each group separately.  Groups of one
  -- class' worth of parts is the width-1 case, which is the independence
  -- assumption; a single group is exact.
  marginalise x f@(Fac w ps0)
    | not (x' `domSubset` vDomain f) = error $
        "Math.LocalComputation.Carrier.Factored.marginalise: " ++ show x'
          ++ " is not a sub-domain of " ++ show (vDomain f)
    | otherwise = Fac w (compact (foldl elim ps0 (vDomain f `domMinus` x')))
    where
      x' = x

      elim ps v = compact (rest ++ concatMap (out v) (groups w touching))
        where (touching, rest) =
                partition (elem v . frameDomain . partFrame) ps

      -- sum v out of one group, then re-split in case the group is wide.
      -- Materialising here is what a bucket costs, and by this point a run
      -- with a width has already narrowed its parts through 'facAt'.
      out v grp = splitPart w (Dense (marginalise (d `domMinus` domSingleton v) prod))
        where prod = combineAll (map partTab grp)
              d    = vDomain prod

-- | Fold every empty-domain part into one.
--
-- Eliminating the last class of a group leaves a factor on no classes --- a
-- bare scalar --- and one appears per elimination.  Left alone they accumulate
-- linearly, and since every later 'partition' and 'groups' walks the whole
-- part list, the cost of a marginalisation becomes quadratic in the number of
-- classes eliminated for no gain at all.  Folding them is exact: 'combine' is
-- associative and commutative, so a product of scalars is one scalar.
--
-- Not an optimisation of the algorithm --- the algorithm is unchanged.  It is
-- keeping @n@ copies of a thing that has one value.
compact :: Semiring s => [Part s] -> [Part s]
compact ps = case partition (null . partFrame) ps of
  ([],      keep) -> keep
  (scalars, keep) -> Dense (combineAll (map partTab scalars)) : keep

-- | Greedily partition parts so that each group's combined domain fits in the
-- width.  A part already at the width sits alone, which is what makes the
-- width-1 instance degenerate into "every class independently".
groups :: Width -> [Part s] -> [[Part s]]
groups _ [] = []
groups w (p : ps) = go [p] (frameDomain (partFrame p)) ps
  where
    go acc _ []       = [reverse acc]
    go acc d (q : qs)
      | length d' <= max 1 (unWidth w) = go (q : acc) d' qs
      | otherwise                      = reverse acc : groups w (q : qs)
      where d' = d `domUnion` frameDomain (partFrame q)

-- | The all-'zero' product on a frame, at a width: one singleton part per
-- variable, which respects any width.
--
-- The counterpart of 'Math.LocalComputation.Carrier.Table.tabBottom', and
-- outside 'Lattice' for the same reason — it builds a valuation rather than
-- operating on one.  It takes the width for the same reason everything else
-- here does: there is no type to read it off.
facBottom :: Semiring s => Width -> Frame -> Fac s
facBottom w fr = facDense w [ mkTab [c] (const zero) | c <- fr ]

-- | Through the dense expansion, then retracted at the wider of the two
-- widths.  Available for every semiring, as at
-- "Math.LocalComputation.Carrier.Table": the retraction is a width policy and
-- has nothing to say about idempotence.
instance (Semiring s, Eq s) => Lattice (Fac s) where
  vJoin f g = facRetract w (vJoin (facExpand f) (facExpand g))
    where w = max (facWidth f) (facWidth g)

  vLte f g = vLte (facExpand f) (facExpand g)

-- | __Claimed, and approximately true.__  Idempotence lifts pointwise through
-- 'facExpand' exactly as it does for the dense carrier, but 'vJoin' here also
-- /retracts/, and a retraction at a binding width is lossy — so @f ⊔ f@ is @f@
-- only up to this carrier's own tolerance, which is the tolerance every one of
-- its laws already carries ('Math.ValuationAlgebra.LaxValuationAlgebra').  The
-- marker is a claim about the semiring's order and is made on that footing.
instance (Idempotent s, Eq s) => IdempotentValuation (Fac s)

-- ---------------------------------------------------------------------------
-- The specification

-- | The family, as "Math.LocalComputation.Approx" sees it: a summary of @s@
-- indexed by a 'Width'.
--
-- __The width /is/ the budget__, and the two rules the carrier follows are the
-- two the class states.  @'Math.LocalComputation.Approx.budgetOf' = 'facWidth'@,
-- and 'Math.LocalComputation.Policy.Width' \'s
-- 'Semigroup' is @max@ — so 'combine' taking the wider of two operands is not
-- this module's convention but the derived algebra's.
instance Semiring s => Summary (Fac s) where
  type Sem (Fac s)    = s
  type Budget (Fac s) = Width
  budgetOf            = facWidth

-- | @ι@ and @ρ@: materialise the product, and split a table into parts.
--
-- The retraction takes the family's parameter through
-- 'Math.LocalComputation.Approx.retractAt', which is what lets
-- 'facCombineSpec' and 'facMarginaliseSpec' below be
-- 'Math.LocalComputation.Approx.Via' itself.
instance Semiring s => Approximates (Fac s) (Tab s) where
  include   = facExpand
  retractAt = facRetract

-- | What this module's 'combine' is a closed form /of/: materialise both
-- operands, combine exactly, and put the result back at the wider of the two
-- widths.
--
-- __It is 'Math.LocalComputation.Approx.Via', not a copy of it.__  The class
-- expresses a parameterised retraction, so the specification is the derived
-- algebra applied to this family and cannot drift from it.  Checked by
-- @approx\/marginalise-is-the-lossy-site-not-combine@.
facCombineSpec :: Semiring s => Fac s -> Fac s -> Fac s
facCombineSpec f g = unVia (combine (Via f) (Via g))

-- | What this module's 'marginalise' is a closed form of, on the same pattern.
-- Checked by @approx\/factored-agrees-with-its-specification@.
facMarginaliseSpec :: Semiring s => Domain -> Fac s -> Fac s
facMarginaliseSpec x f = unVia (marginalise x (Via f))
