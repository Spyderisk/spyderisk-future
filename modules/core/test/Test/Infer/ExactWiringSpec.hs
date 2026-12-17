{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __The exact ordinal carrier's wiring.__
-- "Spyderisk.Likelihood.Impl.Value.Multiset" holds a class's whole multiset of
-- levels; this module checks the other half of its exactness claim, which is
-- __which parent instances a child sees__.
--
-- == What is being claimed
--
-- An 'Spyderisk.Vocab.Cardinality.Arity' fixes a tiling of the parent
-- instances over the child ones.  A class's state says how many instances
-- hold each level and not which, so an edge is exact only if it considers
-- every arrangement of the bag over that tiling — and, where the tiling
-- separates them, several child bags are reachable from one parent bag.  The
-- checks below are, in order: the tiling itself; that every branch admits
-- something; that the admissible set agrees with the probability carrier's
-- support wherever the two answer the same question; the one place it does
-- not, and why; three hand-built networks solved end to end; and, last, the
-- measurement the oracle exists for.
--
-- == What the measurement found
--
-- Every ordinal carrier that keeps one level per class — both spread models,
-- the possibility carrier, and both per-class carriers — misses the same
-- thing, by the whole scale: __a class some of whose instances have no cause
-- at all__.  A @OneToOne@ edge into a larger class leaves @nC - nP@ children
-- with no parent, so a universal read of that class is @LNegligible@; every
-- carrier below says @LVeryHigh@.
--
-- It is worth saying what this is __not__.  It is not the population scale
-- collapsing counts into ranks (checked: the gap is there at ranks that
-- differ by two steps as well as at ranks that coincide).  It is not a
-- disagreement between the two spread models (they give the same wrong
-- answer, as does the carrier that models no spread).  And it is not
-- one-directional: in the same four-class network the same carriers
-- /understate/ a universal fold further downstream.  The sign of the error is
-- a property of the gate, not of the carrier.
--
-- == The two exclusions, restated
--
-- __Exchangeability__ — a bag is a sufficient statistic only because a
-- class's instances are interchangeable — and the __granularity__ of
-- 'Olik'.  Everything else here is exact.
--
-- == Three levels, not five
--
-- The networks below use @LNegligible@, @LMedium@ and @LVeryHigh@ and leave
-- the two intermediate levels alone.  Nothing in the carrier is
-- level-count-aware — 'Spyderisk.Likelihood.Impl.Value.Multiset.compositions' is
-- over the whole scale either way — so this buys nothing in frame size; it
-- keeps the expected answers small enough to be worked out by hand and read
-- back, which is the point of an oracle.
--
-- == The finding
--
-- @exact-wiring\/AN-AMBIGUOUS-TILING-IS-READ-OPTIMISTICALLY@.  Once a gate is
-- genuinely multi-valued, the Boolean semiring has no measure to average
-- over: @⊕@ is \"some arrangement admits it\", so a class whose tiling could
-- leave it at @LVeryHigh@ or at @LNegligible@ has both states admissible, and
-- 'Spyderisk.Likelihood.Impl.Carrier.readFrame' reports the maximum.  Where the
-- probability carrier would report the mean of an occupancy distribution,
-- this one reports its best case.  That is the semiring's doing and not the
-- frame's: it is the same possibilistic reading recorded in
-- "Test.Infer.MultisetSpec", now visible in the wiring as well as in the
-- combination.
module Test.Infer.ExactWiringSpec (tests) where

import qualified Data.Map.Strict as Map
import Data.List (sort)

import Math.Graph (NodeId, Graph, emptyGraph)
import Spyderisk.Infer
import Spyderisk.Likelihood.API.Tabular (TabularModel(..), states)
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Value.Multiset
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.Impl.Carrier.LevelFac (LevelFac)
import Spyderisk.Likelihood.Impl.Carrier.TripleTot (TripleTot)
import Spyderisk.Likelihood.Impl.Value.LevelFrame (Lvl)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss)
import Spyderisk.Likelihood.Impl.Value.Ordinal
         (Olik(..), Opop(..), DeMorganLik(..), JavaLik(..), opopOf)
import Test.Build (addNodes, edge)
import Test.Harness

-- | The three levels these tests are written over.
neg, med, vh :: Olik
neg = LNegligible
med = LMedium
vh  = LVeryHigh

-- ---------------------------------------------------------------------------
-- Reading the carrier directly

-- | Every child bag one edge admits, from one parent bag: the support of
-- 'Spyderisk.Likelihood.Impl.Carrier.driven', read off the child's whole frame.
admits :: Arity -> Quantifier -> Int -> Int -> Bag -> [Bag]
admits ar q nP nC h =
  [ j | j <- states @Ms nC, unMs (driven @Ms ar q nP nC h j) ]

-- | Every child bag a whole gate admits, from the parents' bags.
gateAdmits :: Gate Int -> [Bag] -> [Bag]
gateAdmits g bs =
  [ j | j <- states @Ms (gatePop g), unMs (gateRow @Ms g bs j) ]

-- | A bag of @h@ instances at 'LVeryHigh' and @n - h@ at 'LNegligible' — the
-- two-level restriction under which this carrier and the probability one are
-- answering the same question.
twoLevel :: Int -> Int -> Bag
twoLevel n h = bagOf (replicate h vh ++ replicate (n - h) neg)

-- | How many of a two-level bag's instances are at 'LVeryHigh'.  Defined only
-- where the bag is two-level, which every combination of two-level bags under
-- @min@ and @max@ is.
highs :: Bag -> Int
highs b = last (bagLevels b)

-- | The counts the probability carrier gives a non-zero weight: its
-- __support__, which is the only part of it an admissibility semiring can be
-- compared with.
supportP :: Arity -> Quantifier -> Int -> Int -> Int -> [Int]
supportP ar q nP nC h =
  [ j | j <- [0 .. nC], unP (driven @P ar q nP nC h j) /= 0 ]

-- ---------------------------------------------------------------------------
-- The networks

-- | The shape of a network in this module: the three populations it uses, and
-- the prior on its source class.  Kept polymorphic so one definition can be
-- read by the exact carrier, whose population is a count, and by the ordinal
-- carriers, whose population is a rank.
type Shape v pop = pop -> pop -> pop -> v -> (Network v pop, [NodeId])

wireUp :: [(NodeId, NodeId)] -> Graph -> Graph
wireUp es t0 = foldl (\t (p, c) -> edge p c t) t0 es

-- | Solve with the junction tree, and read every class.
byMs :: Network Olik Int -> [(NodeId, Olik)]
byMs = Map.toList . resValues . runSolverOn (junctionTree @(Tab Ms))

-- | The same by elimination, so a disagreement between two exact
-- architectures shows up as a failure here rather than as a silent choice of
-- solver.
byElim :: Network Olik Int -> [(NodeId, Olik)]
byElim = Map.toList . resValues . runSolverOn (elimination @(Tab Ms))

-- | The exact carrier's answers, as bare levels in class order.
exactly :: (Network Olik Int, [NodeId]) -> [Olik]
exactly = map snd . byMs . fst

-- ---------------------------------------------------------------------------
-- The carriers being measured against it
--
-- Each reads the same network at __ordinal__ populations, since none of them
-- can hold a count: 1, 2 and 4 become @PSingleton@, @opopOf 2@ and
-- @opopOf 4@.  The last two are the same rank, which is a loss in its own
-- right and not the one being measured — the control test below separates
-- them.

-- | One of them at the ordinal populations, with the prior in whatever value
-- type the carrier reads.
ordinal :: (Olik -> v) -> Shape v Opop -> Network v Opop
ordinal f m = fst (m PSingleton (opopOf (2 :: Int)) (opopOf (4 :: Int)) (f vh))

-- | Answers in class order, dropping the class ids: the networks name their
-- classes in the same order under every carrier.
inOrder :: Map.Map ClassId v -> [v]
inOrder = map snd . Map.toList

-- | __A chain that ends ambiguous.__  Four classes:
--
-- @
--   a  pop 2, every instance at LVeryHigh
--   b  pop 4, OneToOne existential from a    -- two instances driven, two not
--   c  pop 2, ManyToOne existential from b   -- the tiling separates them
--   d  pop 1, AnyAny universal from c
-- @
--
-- @b@'s bag is forced: @a@'s two instances drive @b@'s first two, and @b@'s
-- other two see no parent at all.  @c@'s is not: @b@'s four instances tile
-- @c@'s two in blocks of two, and whether the two high instances land in one
-- block or in both is exactly what the bag does not say.
chain :: Shape val pop
chain one two four p =
  ( mkNetwork (wireUp [(a, b), (b, c), (c, d)] t0)
      [ (a, Input two p)
      , (b, Gated (mkGate four Disjunctive [EdgeSpec OneToOne  two  Existential Positive]))
      , (c, Gated (mkGate two  Disjunctive [EdgeSpec ManyToOne four Existential Positive]))
      , (d, Gated (mkGate one  Conjunctive [EdgeSpec AnyAny    two  Universal   Positive])) ]
  , ns )
  where (ns@[a, b, c, d], t0) = addNodes 4 emptyGraph

-- | __A diamond over the same chain.__  @d@ reads both @b@ and @c@, so the
-- paths @a → b → d@ and @a → b → c → d@ meet, and @d@'s two edges must see
-- one and the same state of @b@ — the structure a per-edge cache gets wrong.
diamond :: Shape val pop
diamond one two four p =
  ( mkNetwork (wireUp [(a, b), (b, c), (b, d), (c, d)] t0)
      [ (a, Input two p)
      , (b, Gated (mkGate four Disjunctive [EdgeSpec OneToOne  two  Existential Positive]))
      , (c, Gated (mkGate two  Disjunctive [EdgeSpec ManyToOne four Universal   Positive]))
      , (d, Gated (mkGate one  Conjunctive [ EdgeSpec AnyAny four Existential Positive
                                           , EdgeSpec AnyAny two  Existential Positive ])) ]
  , ns )
  where (ns@[a, b, c, d], t0) = addNodes 4 emptyGraph

-- | __A negative edge__, to check that polarity is the relabelling the
-- carrier says it is: @b@ reads @a@'s inactivity.
negated :: Olik -> (Network Olik Int, [NodeId])
negated p =
  ( mkNetwork (wireUp [(a, b)] t0)
      [ (a, Input 2 p)
      , (b, Gated (mkGate 2 Disjunctive [EdgeSpec AnyAny 2 Existential Negative])) ]
  , ns )
  where (ns@[a, b], t0) = addNodes 2 emptyGraph

-- | @A -> B@ through one @OneToOne@ edge — the smallest shape in which a
-- child class can have instances no parent reaches.  The readout is
-- 'Spyderisk.Likelihood.Impl.Carrier.readFrame'\'s, which reports a bag's weakest
-- member, so an undriven instance is visible in @B@\'s answer.
oto :: pop -> pop -> val -> (Network val pop, [NodeId])
oto nP nC p =
  ( mkNetwork (wireUp [(a, b)] t0)
      [ (a, Input nP p)
      , (b, Gated (mkGate nC Disjunctive [EdgeSpec OneToOne nP Existential Positive])) ]
  , ns )
  where (ns@[a, b], t0) = addNodes 2 emptyGraph

-- ---------------------------------------------------------------------------

-- | The tiling, the two halves of @driven@\'s law, the cross-check against the
-- probability carrier\'s occupancy arithmetic and the one place it parts from
-- it, the ambiguity a @ManyToOne@ block introduces, three hand-built networks
-- solved end to end by two exact architectures, and the measurement of every
-- other ordinal carrier against them.
tests :: [Test]
tests =
  [ ("exact-wiring/the-tiling-each-arity-fixes", do
      -- The four shapes of Spyderisk.Vocab.Cardinality, as index sets.
      assertEqual "AnyAny: everyone sees everyone"
                  [[0,1,2],[0,1,2]]      (sees AnyAny 3 2)
      assertEqual "OneToOne: child i sees parent i"
                  [[0],[1]]              (sees OneToOne 3 2)
      assertEqual "OneToOne: and a child past the parents sees nobody"
                  [[0],[1],[]]           (sees OneToOne 2 3)
      assertEqual "OneToMany: one parent shared between many children"
                  [[0],[0],[1],[1]]      (sees OneToMany 2 4)
      assertEqual "ManyToOne: the parents tile the children"
                  [[0,1],[2,3]]          (sees ManyToOne 4 2))

  , ("exact-wiring/EVERY-BRANCH-ADMITS-SOMETHING", do
      -- driven's law, on this semiring: ssum over the child frame is `one`,
      -- which for Boolean admissibility says the support is non-empty.  A
      -- branch admitting nothing would zero out the whole model silently.
      sequence_
        [ assertBool (show (ar, q, nP, nC, h))
                     (not (null (admits ar q nP nC h)))
        | ar <- [AnyAny, OneToOne, OneToMany, ManyToOne]
        , q  <- [Universal, Existential]
        , nP <- [1 .. 4], nC <- [1 .. 3]
        , h  <- states @Ms nP ])

  , ("exact-wiring/EVERY-ADMISSIBLE-BAG-IS-A-STATE-OF-THE-CHILD", do
      -- The other half of the law: what driven admits lies in the child's own
      -- frame, so no factor ever names a state the carrier cannot index.
      sequence_
        [ assertBool (show (ar, q, nP, nC, h, j))
                     (sum (bagLevels j) == nC)
        | ar <- [AnyAny, OneToOne, OneToMany, ManyToOne]
        , q  <- [Universal, Existential]
        , nP <- [1 .. 4], nC <- [1 .. 3]
        , h  <- states @Ms nP
        , j  <- admits ar q nP nC h ])

  , ("exact-wiring/IT-AGREES-WITH-THE-PROBABILITY-ORACLES-SUPPORT", do
      -- The cross-check that makes this more than an assertion about itself.
      -- Restricted to two levels, a bag IS a count, and the two exact carriers
      -- are answering one question in two semirings: which child counts can
      -- arise.  The probability carrier reaches that by closed-form occupancy
      -- arithmetic (hypergeometric, inclusion-exclusion); this one by
      -- enumerating the tiling.  Their answers must coincide.
      --
      -- The sweep covers each arity where it means what its name says --
      -- ManyToOne with at least as many parents as children, OneToMany with at
      -- most as many -- and, for the two tiling arities, only fan-outs that
      -- divide.  The undivided case is the next test.
      sequence_
        [ assertEqual (show (ar, q, nP, nC, h))
                      (supportP ar q nP nC h)
                      (sort (map highs (admits ar q nP nC (twoLevel nP h))))
        | (ar, nP, nC) <- [ (AnyAny,    nP', nC') | nP' <- [1 .. 4], nC' <- [1 .. 3] ]
                       ++ [ (OneToOne,  nP', nC') | nP' <- [1 .. 4], nC' <- [1 .. 3] ]
                       ++ [ (ManyToOne, 2, 1), (ManyToOne, 3, 1), (ManyToOne, 4, 1)
                          , (ManyToOne, 2, 2), (ManyToOne, 4, 2), (ManyToOne, 6, 2)
                          , (ManyToOne, 3, 3), (ManyToOne, 6, 3) ]
                       ++ [ (OneToMany, 1, 1), (OneToMany, 1, 2), (OneToMany, 1, 3)
                          , (OneToMany, 2, 2), (OneToMany, 2, 4), (OneToMany, 3, 3) ]
        , q <- [Universal, Existential]
        , h <- [0 .. nP] ])

  , ("exact-wiring/AND-IS-SHARPER-WHERE-THE-PROBABILITY-CARRIER-ROUNDS", do
      -- The one place the two part company, and it is not a disagreement about
      -- combinatorics.  Three parents fanning out to four children cannot do
      -- so equally: one parent gets two children and the others one each.
      -- Spyderisk.Likelihood.Impl.Value.SemiProb takes the proportional count and
      -- says so -- h * nC / nP, rounded -- which for one high parent out of
      -- three is one driven child.  This carrier enumerates the unequal blocks
      -- instead: the high parent is the one with two children, or it is not.
      assertEqual "the tiling is unequal"
                  [[0],[0],[1],[2]] (sees OneToMany 3 4)
      assertEqual "the probability carrier rounds to one count"
                  [1] (supportP OneToMany Existential 3 4 1)
      assertEqual "and the exact one gives both"
                  [1, 2]
                  (sort (map highs (admits OneToMany Existential 3 4 (twoLevel 3 1))))

      -- Where the fan-out does divide there is nothing to round and they agree
      -- again -- which is what makes the difference above the rounding rather
      -- than a defect in either.
      assertEqual "and where it divides, they agree"
                  (supportP OneToMany Existential 2 4 1)
                  (sort (map highs (admits OneToMany Existential 2 4 (twoLevel 2 1)))))

  , ("exact-wiring/A-MANY-TO-ONE-TILING-IS-GENUINELY-AMBIGUOUS", do
      -- The case the carrier used to refuse.  Four parent instances, two of
      -- them at LVeryHigh, tiling two children in blocks of two.  The bag does
      -- not say which block the high instances fall in, and the two answers
      -- differ.
      let h = bagOf [vh, vh, neg, neg]
      assertEqual "existential: both high, or one each"
                  (sort [bagOf [vh, vh], bagOf [vh, neg]])
                  (sort (admits ManyToOne Existential 4 2 h))
      assertEqual "universal: one block full, or neither"
                  (sort [bagOf [vh, neg], bagOf [neg, neg]])
                  (sort (admits ManyToOne Universal 4 2 h))

      -- A uniform parent bag is not ambiguous, whatever the tiling: every
      -- arrangement of one level is the same arrangement.
      sequence_
        [ assertEqual ("uniform at " ++ show p) [allAt 2 p]
                      (admits ManyToOne q 4 2 (allAt 4 p))
        | p <- [neg, med, vh], q <- [Universal, Existential] ])

  , ("exact-wiring/A-GATE-FOLDS-ITS-EDGES-CHILD-BY-CHILD", do
      -- Two edges land on the same child instances, so a conjunction takes the
      -- weaker of what each edge gives EACH child -- not the weaker of the two
      -- bags, which would need a convention about how the spreads line up.
      --
      -- Parent p is at LVeryHigh throughout, parent q at LMedium throughout,
      -- both AnyAny, so each edge gives a uniform vector and the fold is
      -- pointwise on constants.  This is the case the carrier already handled,
      -- restated through the new construction.
      let two   = mkGate 2 Conjunctive [ EdgeSpec AnyAny 2 Existential Positive
                                       , EdgeSpec AnyAny 2 Existential Positive ]
          twoOr = mkGate 2 Disjunctive [ EdgeSpec AnyAny 2 Existential Positive
                                       , EdgeSpec AnyAny 2 Existential Positive ]
      assertEqual "conjunction takes the weaker"
                  [allAt 2 med] (gateAdmits two   [allAt 2 vh, allAt 2 med])
      assertEqual "disjunction the stronger"
                  [allAt 2 vh]  (gateAdmits twoOr [allAt 2 vh, allAt 2 med])

      -- And where one edge is a tiling, the ambiguity survives the fold: the
      -- OneToOne edge pins child 0 and leaves child 1 undriven, and the
      -- disjunction lifts child 1 back to what the AnyAny edge gives it.
      let mixed = mkGate 2 Disjunctive [ EdgeSpec OneToOne 1 Existential Positive
                                       , EdgeSpec AnyAny   2 Existential Positive ]
      assertEqual "the tiling shows through the fold"
                  [bagOf [vh, med]]
                  (gateAdmits mixed [allAt 1 vh, allAt 2 med]))

  , ("exact-wiring/AN-AMBIGUOUS-TILING-IS-READ-OPTIMISTICALLY", do
      -- The chain, end to end, and the finding this module records.
      --
      --   a  two instances at LVeryHigh                        -> LVeryHigh
      --   b  OneToOne from a into four: two driven, two not    -> LNegligible
      --   c  ManyToOne from b into two: ambiguous              -> LVeryHigh
      --   d  AnyAny universal from c                           -> LVeryHigh
      --
      -- b reads LNegligible because readFrame reports a bag's WEAKEST member
      -- and b has two instances no parent reaches.  c and d read LVeryHigh
      -- because the semiring is admissibility: both of c's bags are admissible,
      -- there is no measure to weigh them by, and readFrame takes the maximum.
      -- So the ambiguity the tiling introduces is resolved in favour of the
      -- best case, at every class downstream of it.
      let (net, [a, b, c, d]) = chain 1 2 4 vh
      assertEqual "the chain"
                  [(a, vh), (b, neg), (c, vh), (d, vh)]
                  (byMs net)
      assertEqual "and elimination agrees with the junction tree"
                  (byMs net) (byElim net)

      -- The ambiguity itself, at the gate that introduces it: c's factor
      -- against b's forced bag.
      assertEqual "c's two admissible bags"
                  (sort [bagOf [vh, vh], bagOf [vh, neg]])
                  (sort (gateAdmits
                           (mkGate 2 Disjunctive
                             [EdgeSpec ManyToOne 4 Existential Positive])
                           [bagOf [vh, vh, neg, neg]])))

  , ("exact-wiring/THE-DIAMOND-KEEPS-ITS-APEX-IN-ONE-STATE", do
      -- Two paths from b to d, one of them through the ambiguous ManyToOne
      -- gate at c.  d conjoins an existential read of b with an existential
      -- read of c.
      --
      --   b  = {2 x LVeryHigh, 2 x LNegligible}, forced
      --   c  = {1 x LVeryHigh, 1 x LNegligible} or {2 x LNegligible}
      --        (universal: a block of two is high only if both its members are)
      --   d  = min(max b, max c) = min(LVeryHigh, LVeryHigh or LNegligible)
      --
      -- so d admits both levels and reads LVeryHigh, and c -- whose strongest
      -- member is LVeryHigh under one arrangement -- reads LVeryHigh too.
      let (net, [a, b, c, d]) = diamond 1 2 4 vh
      assertEqual "the diamond"
                  [(a, vh), (b, neg), (c, neg), (d, vh)]
                  (byMs net)
      assertEqual "and elimination agrees with the junction tree"
                  (byMs net) (byElim net)

      -- c reads LNegligible, not LVeryHigh: readFrame takes the maximum over
      -- admissible bags of each bag's WEAKEST member, and both of c's bags
      -- have a LNegligible instance.  Recorded because it is the one place the
      -- two readings of "optimistic" pull apart -- across bags, and within one.
      assertEqual "c's two admissible bags"
                  (sort [bagOf [vh, neg], bagOf [neg, neg]])
                  (sort (gateAdmits
                           (mkGate 2 Disjunctive
                             [EdgeSpec ManyToOne 4 Universal Positive])
                           [bagOf [vh, vh, neg, neg]])))

  , ("exact-wiring/A-NEGATIVE-EDGE-IS-THE-COMPLEMENTED-BAG", do
      -- Polarity is not a parameter of driven: a negative edge is the same
      -- computation on the parent's complemented bag, which on this scale is
      -- the level counts reversed.
      assertEqual "the complement of a bag"
                  (bagOf [neg, med]) (invertBag (bagOf [vh, med]))
      assertEqual "and it is an involution"
                  (bagOf [vh, med, neg]) (invertBag (invertBag (bagOf [vh, med, neg])))
      sequence_
        [ do let (net, [_, b]) = negated p
             assertEqual ("a negative edge from " ++ show p)
                         (Just (invert' p)) (lookup b (byMs net))
        | p <- [neg, med, vh] ])

  , ("exact-wiring/MEASURED-A-PARTIALLY-DRIVEN-CLASS-IS-INVISIBLE-TO-EVERY-LEVEL-CARRIER", do
      -- The measurement the oracle was built for, in its smallest form: one
      -- OneToOne existential edge, read universally, at six pairs of
      -- populations.
      --
      --   nP -> nC   as ranks              exact        LevelFac  Lvl DeMorgan
      --    1     1   Singleton, Singleton  LVeryHigh    LVeryHigh  LVeryHigh
      --    1     2   Singleton, Few        LNegligible  LVeryHigh  LVeryHigh
      --    2     4   Few,       Few        LNegligible  LVeryHigh  LVeryHigh
      --    1     8   Singleton, Some       LNegligible  LVeryHigh  LVeryHigh
      --    2     2   Few,       Few        LVeryHigh    LVeryHigh  LVeryHigh
      --    4     2   Few,       Few        LVeryHigh    LVeryHigh  LVeryHigh
      --
      -- OneToOne pairs child i with parent i, so where the child class is the
      -- larger, nC - nP of its instances have NO parent on that edge and stay
      -- at LNegligible.  A universal readout sees them, and the class reads
      -- LNegligible however active its driven members are.  Where nP >= nC
      -- every child has a parent and there is nothing to miss, which is the
      -- last two rows and is why the first row agrees too.
      --
      -- __No level carrier sees this, and the population scale is not the
      -- reason.__  It would be tempting to blame the rank collapse -- 2 and 4
      -- are both PFew, so the fan-out is gone before the gate is reached --
      -- but rows 2 and 4 have ranks that differ, by one step and by two, and
      -- the answer is LVeryHigh all the same.  The loss is that a single level
      -- per class cannot say "some of my instances have no cause at all": that
      -- is a statement about the SPREAD of the class, and the carriers that
      -- model spread model it as a distribution around a mean rather than as a
      -- part of the class the wiring never reaches.
      --
      -- It is also not a disagreement between the two spread models: they give
      -- the same wrong answer, as does the possibility carrier, which models no
      -- spread at all.  This is the wiring, not the fold.
      sequence_
        [ do assertEqual ("exact " ++ show (nP, nC))  want  (last (exactly (oto nP nC vh)))
             assertEqual ("LevelFac " ++ show (nP, nC)) vh
               (unDeMorganLik (last (inOrder (mustConverge (runSolverOn
                  (kleeneFlat @(LevelFac DeMorganLik) 100)
                  (fst (oto (opopOf nP) (opopOf nC) (DeMorganLik vh))))))))
             assertEqual ("Lvl DeMorgan " ++ show (nP, nC)) vh
               (unDeMorganLik (last (inOrder (resValues (runSolverOn
                  (junctionTree @(Tab (Lvl DeMorganLik)))
                  (fst (oto (opopOf nP) (opopOf nC) (DeMorganLik vh))))))))
        | (nP, nC, want) <- [ (1, 1, vh),  (1, 2, neg), (2, 4, neg)
                            , (1, 8, neg), (2, 2, vh),  (4, 2, vh) ] ]

      -- The rank collapse is real, and separate: it is why rows 3, 5 and 6 are
      -- one and the same model to every carrier below, and three different
      -- models to the oracle.
      assertEqual "2 and 4 are one rank" (opopOf (2 :: Int)) (opopOf (4 :: Int)))

  , ("exact-wiring/MEASURED-THE-CHAIN-AND-THE-DIAMOND-AGAINST-EVERY-ORDINAL-CARRIER", do
      -- The same measurement on the two four-class networks, class by class.
      -- Read down each column; the exact row is the oracle.
      --
      --   the chain                a          b            c          d
      --     exact (Ms)             LVeryHigh  LNegligible  LVeryHigh  LVeryHigh
      --     Lvl DeMorgan           LVeryHigh  LVeryHigh    LVeryHigh  LHigh
      --     Lvl Java               LVeryHigh  LVeryHigh    LVeryHigh  LMedium
      --     Poss                   LVeryHigh  LVeryHigh    LVeryHigh  LVeryHigh
      --     LevelFac               LVeryHigh  LVeryHigh    LVeryHigh  LHigh
      --     TripleTot              LVeryHigh  LVeryHigh    LVeryHigh  LHigh
      --
      --   the diamond              a          b            c            d
      --     exact (Ms)             LVeryHigh  LNegligible  LNegligible  LVeryHigh
      --     Lvl DeMorgan           LVeryHigh  LVeryHigh    LVeryHigh    LVeryHigh
      --     Lvl Java               LVeryHigh  LVeryHigh    LVeryHigh    LVeryHigh
      --     Poss                   LVeryHigh  LVeryHigh    LVeryHigh    LVeryHigh
      --     LevelFac               LVeryHigh  LVeryHigh    LVeryHigh    LVeryHigh
      --     TripleTot              LVeryHigh  LVeryHigh    LHigh        LVeryHigh
      --
      -- __The approximations err in both directions in one four-class model.__
      -- At b and c they OVERSTATE, by the whole scale, for the reason the
      -- previous test isolates.  At d, in the chain, they UNDERSTATE: d is a
      -- universal read of c, and the spread models charge a population for
      -- "all of them", where the exact carrier was told what c's members
      -- actually are and finds an arrangement in which they are all LVeryHigh.
      -- So the sign of the error is not a property of the carrier; it is a
      -- property of the gate it is asked about.
      --
      -- __Poss is the outlier and it is not a good sign.__  It matches the
      -- oracle on d by modelling no spread at all -- LVeryHigh everywhere --
      -- and it matches nothing else.  Agreeing at one class for no reason is
      -- what an oracle is for: without one, "Poss got d right" and "DeMorgan
      -- got d wrong" would be the whole finding.
      let ch = chain
          di = diamond
      assertEqual "exact, chain"       [vh, neg, vh, vh] (exactly (ch 1 2 4 vh))
      assertEqual "exact, diamond"     [vh, neg, neg, vh] (exactly (di 1 2 4 vh))

      assertEqual "Lvl DeMorgan, chain"   [vh, vh, vh, LHigh]
        (map unDeMorganLik (inOrder (resValues (runSolverOn
           (junctionTree @(Tab (Lvl DeMorganLik))) (ordinal DeMorganLik ch)))))
      assertEqual "Lvl DeMorgan, diamond" [vh, vh, vh, vh]
        (map unDeMorganLik (inOrder (resValues (runSolverOn
           (junctionTree @(Tab (Lvl DeMorganLik))) (ordinal DeMorganLik di)))))

      assertEqual "Lvl Java, chain"       [vh, vh, vh, med]
        (map unJavaLik (inOrder (resValues (runSolverOn
           (junctionTree @(Tab (Lvl JavaLik))) (ordinal JavaLik ch)))))
      assertEqual "Lvl Java, diamond"     [vh, vh, vh, vh]
        (map unJavaLik (inOrder (resValues (runSolverOn
           (junctionTree @(Tab (Lvl JavaLik))) (ordinal JavaLik di)))))

      assertEqual "Poss, chain"           [vh, vh, vh, vh]
        (inOrder (resValues (runSolverOn (junctionTree @(Tab Poss)) (ordinal id ch))))
      assertEqual "Poss, diamond"         [vh, vh, vh, vh]
        (inOrder (resValues (runSolverOn (junctionTree @(Tab Poss)) (ordinal id di))))

      assertEqual "LevelFac, chain"       [vh, vh, vh, LHigh]
        (map unDeMorganLik (inOrder (mustConverge (runSolverOn
           (kleeneFlat @(LevelFac DeMorganLik) 100) (ordinal DeMorganLik ch)))))
      assertEqual "LevelFac, diamond"     [vh, vh, vh, vh]
        (map unDeMorganLik (inOrder (mustConverge (runSolverOn
           (kleeneFlat @(LevelFac DeMorganLik) 100) (ordinal DeMorganLik di)))))

      assertEqual "TripleTot, chain"      [vh, vh, vh, LHigh]
        (map unDeMorganLik (inOrder (mustConverge (runSolverOn
           (kleeneFlat @(TripleTot DeMorganLik) 100) (ordinal DeMorganLik ch)))))
      assertEqual "TripleTot, diamond"    [vh, vh, LHigh, vh]
        (map unDeMorganLik (inOrder (mustConverge (runSolverOn
           (kleeneFlat @(TripleTot DeMorganLik) 100) (ordinal DeMorganLik di))))))
  ]
  where
    invert' l = toEnum (fromEnum (maxBound :: Olik) - fromEnum l)
