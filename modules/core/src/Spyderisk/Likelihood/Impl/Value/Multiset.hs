{-# LANGUAGE TypeFamilies #-}

-- | __S4: the exact ordinal population.__  A class's state is the /multiset/
-- of its instances' levels.
--
-- @
--   Ω_N  =  { (n_0, …, n_4) | Σ n_i = N }        C(N+4, 4) states
-- @
--
-- For @N@ __exchangeable__ instances each holding one of @L@ levels, the
-- multiset is the sufficient statistic: nothing a monotone gate can ask
-- distinguishes two assignments with the same multiset.  So this carrier
-- represents an ordinal population __exactly__, where
-- "Spyderisk.Likelihood.Impl.Value.LevelFrame" keeps a single level and
-- "Spyderisk.Likelihood.Impl.Value.SemiOrdinal" keeps a bit.
--
-- == What it is for, and what it is not
--
-- __It is an oracle, not a carrier to ship.__  The frame is polynomial in @N@
-- and that is not the same as affordable:
--
-- @
--   N      states     a bag of width 3
--   1           5                  125
--   4          70              343,000
--   16      4,845      113,731,651,125
--   64    814,385         5.4 × 10^17
-- @
--
-- @PSome@ on the ordinal scale means 5–16 instances, so a single realistic
-- class already exceeds what a bag can hold, and the reference model's
-- treewidth is 20.  Use it at small @N@, against small models.
--
-- __What it buys.__  Until it existed there was nothing to measure the
-- __spread models__ against.  @Lvl 'Spyderisk.Likelihood.Impl.Value.Ordinal.DeMorganLik'@ and
-- @Lvl 'Spyderisk.Likelihood.Impl.Value.Ordinal.JavaLik'@ disagree
-- with the ground reading — a universal fold over four members individually at
-- @LHigh@ gives @LMedium@ and @LNegligible@ respectively against a ground
-- @LHigh@ — and that gap mixes an intended modelling claim (a population has
-- spread) with a representational loss (a level cannot hold a population).
-- This carrier separates them: it is exact, so any remaining disagreement is
-- the modelling claim alone.  See "Test.Infer.MultisetSpec".
--
-- __Counts, not ranks.__  'MPop' is 'Int'.  The ordinal
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.Opop' scale is
-- logarithmic — @PSome@ is 5–16 — so it names no particular @N@ and cannot
-- index a multiset frame.  A model stated in ranks must therefore choose a
-- representative count to be read through this carrier, and that choice is a
-- modelling decision the caller makes, not one this module hides.
--
-- == The wiring, exactly
--
-- The other thing this frame can hold that no other ordinal carrier can:
-- __which parent instances a child sees__.  An 'Spyderisk.Vocab.Cardinality.Arity'
-- fixes a tiling of the parent instances over the child ones ('sees'), a
-- class's state says how many instances hold each level but not which, so an
-- edge is exact only if it considers every 'arrangements' of the bag over
-- that tiling.  'edgeVectors' does, and 'gateRow' folds the edges together
-- child instance by child instance before bagging the result, so no
-- convention is needed for how two edges' spreads line up.
--
-- So the exactness claim covers three things, and excludes two.  Exact:
-- correlation __across__ classes (the join tree carries the joint), within a
-- class (the bag is the state, not a summary of it), and in the wiring (the
-- tiling is enumerated, not averaged).  Excluded: __exchangeability__, the
-- assumption that a class's instances are interchangeable, which is what
-- makes a bag a sufficient statistic at all; and the __granularity__ of
-- 'Olik'.  Nothing else is approximated, and in one place this carrier is
-- strictly sharper than the probability one:
-- "Spyderisk.Likelihood.Impl.Value.SemiProb" rounds a @OneToMany@ fan-out that
-- does not divide, and this enumerates the unequal blocks instead.
--
-- The price is 'arrangements', which is multinomial in the population.  At
-- the sizes this carrier is usable at — a handful of instances — that is
-- nothing next to the frame itself; at any other size the frame has already
-- made the question moot.
--
-- == The semiring
--
-- Boolean __admissibility__, exactly as "Spyderisk.Likelihood.Impl.Value.LevelFrame"
-- does it: a factor says which multisets the model permits, @⊕@ is \"some
-- assignment admits it\" and @⊗@ is \"both constraints admit it\".  Gates and
-- priors are then indicators, so every factor has unit mass and the
-- faithfulness law holds by construction.
module Spyderisk.Likelihood.Impl.Value.Multiset
  ( Ms(..)
  , Bag(..)
  , bagOf
  , bagMin
  , bagMax
  , allAt
  , invertBag
  , compositions
  , nCompositions
    -- * The wiring
  , sees
  , arrangements
  , edgeVectors
  , drivenMs
  ) where

import Data.List (nub)

import Math.Semiring
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
import Spyderisk.Likelihood.API.Tabular (TabularModel(..))
import Math.Metric

-- ---------------------------------------------------------------------------
-- The state: a multiset of levels

-- | How many of a class's instances sit at each level, lowest first.
--
-- __Invariant.__  @length ('bagLevels' b) == 5@ and every entry is
-- non-negative.  'bagOf' establishes it; nothing here breaks it.
newtype Bag = Bag { bagLevels :: [Int] }
  deriving (Eq, Ord, Show)

-- | The multiset of a list of levels.
bagOf :: [Olik] -> Bag
bagOf ls = Bag (foldl' bump (replicate scale 0) ls)
  where
    bump acc l = [ if i == fromEnum l then k + 1 else k | (i, k) <- zip [0 ..] acc ]

-- | All @n@ instances at one level.  The state an exogenous class is in when
-- its prior names a level, and the state every child of a uniform gate lands
-- in.
allAt :: Int -> Olik -> Bag
allAt n l = Bag [ if i == fromEnum l then n else 0 | i <- [0 .. scale - 1] ]

-- | The lowest level any instance sits at — what a __universal__ edge reads,
-- since \"all of them fire\" is as likely as its weakest member.
--
-- 'LNegligible' for an empty bag, which cannot arise from a positive
-- population.
bagMin :: Bag -> Olik
bagMin (Bag ks) = case [ toEnum i | (i, k) <- zip [0 ..] ks, k > 0 ] of
  (l : _) -> l
  []      -> LNegligible

-- | The highest level any instance sits at — what an __existential__ edge
-- reads.
bagMax :: Bag -> Olik
bagMax (Bag ks) = case [ toEnum i | (i, k) <- zip [0 ..] ks, k > 0 ] of
  [] -> LNegligible
  ls -> last ls

-- | The bag with every level replaced by its complement — what a __negative__
-- edge reads.  Reversing the counts is exactly
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.invert' applied to each member, since @invert@ is
-- reflection of the scale.
invertBag :: Bag -> Bag
invertBag (Bag ks) = Bag (reverse ks)

scale :: Int
scale = fromEnum (maxBound :: Olik) + 1

-- | Every multiset of @n@ levels, in a fixed order.
--
-- \(O\!\left(\binom{n+4}{4}\right)\) — the frame itself, so there is nothing
-- cheaper.  The count at the /lowest/ level varies slowest, so at @n = 1@ the
-- states come out in level order and this frame degenerates to
-- "Spyderisk.Likelihood.Impl.Value.LevelFrame"'s exactly — checked by
-- @multiset\/at-population-one-it-is-the-level-scale@.
compositions :: Int -> [Bag]
compositions n = map Bag (go scale n)
  where
    go 1 r = [[r]]
    go k r = [ i : rest | i <- [r, r - 1 .. 0], rest <- go (k - 1) (r - i) ]

-- | @C(n+4, 4)@, the number of states, without building them.
nCompositions :: Int -> Int
nCompositions n = product [ n + i | i <- [1 .. scale - 1] ]
                    `div` product [ 1 .. scale - 1 ]

-- ---------------------------------------------------------------------------
-- The wiring: which parent instances a child sees

-- | __The tiling an arity fixes.__  Which parent instances child @i@ reads,
-- for each of the @nC@ children in turn.  The four arities are the four
-- shapes of "Spyderisk.Vocab.Cardinality", read out as index sets:
--
-- @
--   AnyAny     every child sees every parent
--   OneToOne   child i sees parent i, for the first min(nP, nC) of each
--   OneToMany  one parent is shared between many children: child i sees
--              parent @i * nP \`div\` nC@, so the children fall into nP
--              contiguous runs
--   ManyToOne  the parents tile the children in blocks of @b = nP \`div\` nC@,
--              child i owning block i
-- @
--
-- __A child that sees no parent on an edge is not driven by it__, whatever
-- the quantifier: the empty block reads as 'LNegligible' rather than as a
-- vacuous universal.  This arises for @OneToOne@ with more children than
-- parents, and for @ManyToOne@ where the blocks run out.
sees :: Arity -> Int -> Int -> [[Int]]
sees ar nP nC = case ar of
  AnyAny    -> replicate nC [0 .. nP - 1]
  OneToOne  -> [ [ i | i < nP ]                                   | i <- ixs ]
  OneToMany -> [ [ (i * nP) `div` nC ]                            | i <- ixs ]
  ManyToOne -> [ [ i * b .. min (nP - 1) (i * b + b - 1) ]        | i <- ixs ]
  where
    ixs = [0 .. nC - 1]
    b   = max 1 (nP `div` nC)

-- | __Every distinct way a bag's levels can sit on the parent instances.__
-- The parent class's state says how many instances hold each level and not
-- which, so an edge whose tiling distinguishes parent instances has to
-- consider them all.
--
-- \(O\!\left(\binom{n}{n_0,\,…,\,n_4}\right)\) — the multinomial coefficient,
-- at most \(n!\).  This is the cost that makes the carrier an oracle for
-- small models and nothing else; see the module header.
arrangements :: Bag -> [[Olik]]
arrangements (Bag ks0) = go ks0
  where
    go ks | all (== 0) ks = [[]]
          | otherwise     = [ toEnum i : rest
                            | (i, k) <- zip [0 ..] ks, k > 0
                            , rest <- go (dec i ks) ]
    dec i ks = [ if p == i then k - 1 else k | (p, k) <- zip [0 ..] ks ]

-- | __What one edge does to the child instances.__  Given the edge's arity
-- and quantifier, the two populations and the parent's bag, every child
-- level-__vector__ the edge can produce: one level per child instance, in
-- child-instance order.
--
-- A child's level is its block read through the quantifier — the weakest
-- member for @Universal@, the strongest for @Existential@ — and the vector
-- ranges over 'arrangements' of the parent bag over the tiling 'sees' fixes.
--
-- __It is a vector, not a bag, because a gate has more than one edge.__  Two
-- edges land on the /same/ child instances, so their contributions combine
-- child by child; bagging each edge first would lose which child got which
-- level and force a convention about how the two spreads line up.  'gateRow'
-- combines vectors and bags once, at the end.  'drivenMs' is this same set,
-- bagged, which is all a single edge can be asked about.
--
-- @AnyAny@ is answered directly rather than by enumeration: every child sees
-- the whole class, so the vector is uniform and every arrangement gives the
-- same one.
edgeVectors :: Arity -> Quantifier -> Int -> Int -> Bag -> [[Olik]]
edgeVectors AnyAny q _ nC h = [ replicate nC whole ]
  where whole = case q of
          Universal   -> bagMin h
          Existential -> bagMax h
edgeVectors ar     q nP nC h =
  nub [ [ readBlock q [ ls !! p | p <- blk ] | blk <- blocks ]
      | ls <- arrangements h ]
  where
    blocks = sees ar nP nC

-- | The level a child reads off the parent instances in its block.
readBlock :: Quantifier -> [Olik] -> Olik
readBlock _ [] = LNegligible
readBlock q ls = case q of
  Universal   -> minimum ls
  Existential -> maximum ls

-- | The wiring, as a plain function: 'Spyderisk.Likelihood.Impl.Carrier.driven' for
-- this instance is exactly this, kept separate so the combinatorics can be
-- exercised without going through the class.
--
-- The semiring is Boolean, so the answer is __admissibility__ rather than an
-- occupancy probability: is there an arrangement of the parent bag under this
-- arity's tiling that leaves the children in bag @j@?  Summing over @j@ gives
-- 'one', since 'arrangements' of a non-empty bag is non-empty and every
-- vector bags to a composition of @nC@ — the law
-- 'Spyderisk.Likelihood.Impl.Carrier.driven' states.
drivenMs :: Arity -> Quantifier -> Int -> Int -> Bag -> Bag -> Ms
drivenMs ar q nP nC h j =
  Ms (j `elem` map bagOf (edgeVectors ar q (max 1 nP) (max 1 nC) h))

-- ---------------------------------------------------------------------------
-- The semiring

-- | Admissibility: does the model permit this multiset?
newtype Ms = Ms { unMs :: Bool }
  deriving (Eq, Show)

instance Semiring Ms where
  zero = Ms False
  one  = Ms True
  Ms a <+> Ms b = Ms (a || b)
  Ms a <.> Ms b = Ms (a && b)

instance Idempotent Ms

-- | And absorptive: @∧@ over @∨@ on the two-element lattice.
instance Absorptive Ms

-- ---------------------------------------------------------------------------
-- The model boundary

instance TabularModel Ms where
  type MVal   Ms = Olik
  type MPop   Ms = Int
  type MState Ms = Bag

  frameSize n = nCompositions (max 1 n)

  -- The multiset frame is the full frame the population determines: every
  -- distinguishable spread of levels across the population has its own state.
  frameApproximates = FullFrame

  stateAt   n = (compositions (max 1 n) !!)

  noFire = LNegligible

  -- An exogenous class whose prior names a level has EVERY instance at that
  -- level.  This is the ground reading --- @n@ separate classes each at @p@ ---
  -- and it is what makes this carrier exact against
  -- "Test.Infer.InvarianceSpec"'s ground side.
  --
  -- A population with genuine spread would need a prior over several
  -- multisets, which this frame can express and no other carrier here can.
  -- Recorded as available and unused.
  priorRow n p b = Ms (b == allAt (max 1 n) p)

  -- The gate, on multisets, with no arity excluded.
  --
  -- Each edge turns its parent's bag into the child level-VECTORS it can
  -- produce ('edgeVectors'): one level per child instance, over every
  -- arrangement of the parent's instances that the edge's tiling
  -- distinguishes.  The combinator then folds the edges together CHILD BY
  -- CHILD --- min for a conjunction, max for a disjunction, which is the
  -- semiring's own product and sum on the level scale --- and only the result
  -- is bagged.  The row admits its child bag when some combination reaches it.
  --
  -- __Combining before bagging is what makes this exact across edges.__  A
  -- gate's edges land on one and the same nC child instances, so the level a
  -- child ends at is the fold of what each edge gives THAT child.  Bagging
  -- each edge first would discard the pairing and leave a choice --- how the
  -- two spreads line up --- that the model does not make.
  --
  -- __The one assumption.__  The arrangements of two edges' parents are
  -- enumerated independently, which is exact when the edges come from
  -- different classes and would over-generate for two edges out of the same
  -- one.  A gate's edges are the child's distinct predecessors in the graph
  -- ("Spyderisk.Infer.Solver.Network.mkNetwork" checks the arity against the
  -- in-degree), so the second case does not arise.
  gateRow g bs child = Ms (child `elem` outs)
    where
      specs = edgeSpecs g
      nC    = max 1 (gatePop g)
      op    = case gateBody g of
                Combine Conjunctive _ -> min
                Combine Disjunctive _ -> max

      outs | null specs = [ allAt nC LNegligible ]
           | otherwise  = [ bagOf (foldr1 (zipWith op) vs) | vs <- sequence perEdge ]

      perEdge =
        [ edgeVectors (esMultiplicity s) (esQuantifier s)
                      (max 1 (esParentPop s)) nC (polarise (esPolarity s) b)
        | (s, b) <- zip specs bs ]

      polarise Positive = id
      polarise Negative = invertBag

  driven = drivenMs

  -- The highest admissible bag's weakest member: the level at which the whole
  -- population can be said to hold.  For a determined class exactly one bag is
  -- admissible and this reads it off.
  readFrame ws = case [ b | (b, Ms True) <- ws ] of
    [] -> LNegligible
    bs -> maximum (map bagMin bs)

-- | The __discrete metric__: the semiring is Boolean, so two values are equal or they are not and
-- there is nothing between them.  M1--M3 hold trivially, and a carrier over
-- this semiring is exact at @vEps = 0@.
instance MetricSpace Ms where
  dist a b = if a == b then 0 else 1
