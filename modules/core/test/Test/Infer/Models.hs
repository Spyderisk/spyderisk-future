{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | The models every spec is written against, each paired with the ground
-- network that says what the right answer is.
--
-- Keeping them in one place is what makes \"the same model under a different
-- semiring\", \"under a different carrier\" and \"at a different population\"
-- cheap to state, which is most of what the suite is for.
module Test.Infer.Models
  ( -- * Building blocks
    Prob
  , posE
  , edgeAt
  , orG
  , andG
    -- * The models
  , chain
  , diamond
  , nestedDiamond
  , cyclic
  , collider
    -- * Population models
  , anyOf
  , allOf
  , manyToOneModel
    -- * Correlated populations — the same marginals, a different joint
  , sharedCause
  , allOfShared
    -- * Their oracles
  , chainG
  , diamondG
  , nestedDiamondG
  , colliderG
  , anyOfG
  , allOfG
  ) where

import Math.Graph (NodeId, emptyGraph)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API.Gate
import Test.Build (addNodes, edge)
import Test.Oracle (GComb(..), GNode(..))

-- | The probability instance's network type.  Populations are @Int@ counts,
-- because a class of population @N@ holds a count in @{0..N}@.
type Prob = Network Double Int

-- | A plain positive existential edge at population 1.
posE :: EdgeSpec Int
posE = EdgeSpec OneToOne 1 Existential Positive

-- | An edge with a given arity, parent population and quantifier.
edgeAt :: Arity -> Int -> Quantifier -> EdgeSpec Int
edgeAt ar n q = EdgeSpec ar n q Positive

-- | A disjunctive gate over @n@ plain positive edges, all at population 1.
orG :: Int -> NodeSpec Double Int
orG  n = Gated (mkGate 1 Disjunctive (replicate n posE))

-- | A conjunctive gate over @n@ plain positive edges, all at population 1.
andG :: Int -> NodeSpec Double Int
andG n = Gated (mkGate 1 Conjunctive (replicate n posE))

-- ---------------------------------------------------------------------------
-- Population-1 models

-- | @A → B → C@.
chain :: Double -> ([NodeId], Prob)
chain p = (ns, mkNetwork t [ (a, Input 1 p), (b, orG 1), (c, orG 1) ])
  where
    (ns@[a, b, c], t0) = addNodes 3 emptyGraph
    t = edge b c (edge a b t0)

-- | 'chain' as a ground network, for "Test.Oracle".
chainG :: Double -> [GNode]
chainG p = [ GExo p, GGate GOr [(0, True)], GGate GOr [(1, True)] ]

-- | @A → B@, @A → C@, @B ∧ C → D@.  The diamond.
diamond :: Double -> ([NodeId], Prob)
diamond p = (ns, mkNetwork t
  [ (a, Input 1 p), (b, orG 1), (c, orG 1), (d, andG 2) ])
  where
    (ns@[a, b, c, d], t0) = addNodes 4 emptyGraph
    t = edge c d (edge b d (edge a c (edge a b t0)))

-- | 'diamond' as a ground network.
diamondG :: Double -> [GNode]
diamondG p =
  [ GExo p
  , GGate GOr  [(0, True)]
  , GGate GOr  [(0, True)]
  , GGate GAnd [(1, True), (2, True)]
  ]

-- | Two diamonds sharing a spine.
nestedDiamond :: Double -> ([NodeId], Prob)
nestedDiamond p = (ns, mkNetwork t
  [ (a, Input 1 p), (b1, orG 1), (c1, orG 1), (d1, andG 2)
  , (b2, orG 1), (c2, orG 1), (d2, andG 2) ])
  where
    (ns@[a, b1, c1, d1, b2, c2, d2], t0) = addNodes 7 emptyGraph
    t = edge c2 d2 (edge b2 d2 (edge d1 c2 (edge d1 b2
          (edge c1 d1 (edge b1 d1 (edge a c1 (edge a b1 t0)))))))

-- | 'nestedDiamond' as a ground network.
nestedDiamondG :: Double -> [GNode]
nestedDiamondG p =
  [ GExo p
  , GGate GOr  [(0, True)], GGate GOr  [(0, True)]
  , GGate GAnd [(1, True), (2, True)]
  , GGate GOr  [(3, True)], GGate GOr  [(3, True)]
  , GGate GAnd [(4, True), (5, True)]
  ]

-- | @A → C ← B@, @C = A ∧ B@.  No shared ancestor.
collider :: Double -> Double -> ([NodeId], Prob)
collider p q = (ns, mkNetwork t
  [ (a, Input 1 p), (b, Input 1 q), (c, andG 2) ])
  where
    (ns@[a, b, c], t0) = addNodes 3 emptyGraph
    t = edge b c (edge a c t0)

-- | 'collider' as a ground network.
colliderG :: Double -> Double -> [GNode]
colliderG p q = [ GExo p, GExo q, GGate GAnd [(0, True), (1, True)] ]

-- | @A → B@, @B ⇄ C@: a two-node cycle fed from outside.
cyclic :: Double -> ([NodeId], Prob)
cyclic p = (ns, mkNetwork t [ (a, Input 1 p), (b, orG 2), (c, orG 1) ])
  where
    (ns@[a, b, c], t0) = addNodes 3 emptyGraph
    t = edge c b (edge b c (edge a b t0))

-- ---------------------------------------------------------------------------
-- Population models
--
-- One exogenous class of @n@ exchangeable instances, and one unit child
-- that reads the whole class.  The child's answer is the population formula,
-- and the ground network beside it is the same model with one node per
-- instance -- so the formula is never assumed, only checked.

-- | @A@ of population @n@, each at rate @p@; @B@ unit, fires if
-- __any__ instance of @A@ does.  Truth: @1 − (1−p)^n@.
anyOf :: Int -> Double -> ([NodeId], Prob)
anyOf n p = (ns, mkNetwork t
  [ (a, Input n p)
  , (b, Gated (mkGate 1 Disjunctive [edgeAt AnyAny n Existential])) ])
  where
    (ns@[a, b], t0) = addNodes 2 emptyGraph
    t = edge a b t0

-- | @any-of-N@ as a ground network: @N@ independent instances, one of which
-- suffices.
anyOfG :: Int -> Double -> [GNode]
anyOfG n p = replicate n (GExo p)
               ++ [ GGate GOr [ (i, True) | i <- [0 .. n - 1] ] ]

-- | The same, but @B@ fires only if __every__ instance does.  Truth: @p^n@.
allOf :: Int -> Double -> ([NodeId], Prob)
allOf n p = (ns, mkNetwork t
  [ (a, Input n p)
  , (b, Gated (mkGate 1 Disjunctive [edgeAt AnyAny n Universal])) ])
  where
    (ns@[a, b], t0) = addNodes 2 emptyGraph
    t = edge a b t0

-- | @all-of-N@ as a ground network: @N@ independent instances, all needed.
allOfG :: Int -> Double -> [GNode]
allOfG n p = replicate n (GExo p)
               ++ [ GGate GAnd [ (i, True) | i <- [0 .. n - 1] ] ]

-- ---------------------------------------------------------------------------
-- Correlated populations
--
-- The pair that makes L1 askable: two models whose populated class has the
-- __same rate__ and a different __dispersion__, so that anything reading only
-- the rate cannot tell them apart.

-- | @E@ of population 1 at rate @p@, driving @A@ of population @n@ through a
-- @OneToMany@ edge.
--
-- @OneToMany@ gives every instance of @A@ the /same/ parent instance, so @A@'s
-- count is @n@ with probability @p@ and @0@ otherwise — never anything
-- between. Its rate is still @p@, so it has the same marginal as @'anyOf'@'s
-- exogenous class and the opposite dispersion: this is the maximally
-- over-dispersed population at that rate, where a binomial prior is the
-- independent one.
--
-- __Correlation is shared ancestry, and this is the shape that says so__ —
-- which is why no @independentLevels@ flag is needed. Exercised by
-- @population\/INDEPENDENCE-IS-STRUCTURE-not-a-flag@.
sharedCause :: Int -> Double -> ([NodeId], Prob)
sharedCause n p = (ns, mkNetwork t
  [ (e, Input 1 p)
  , (a, Gated (mkGate n Disjunctive [EdgeSpec OneToMany 1 Existential Positive])) ])
  where
    (ns@[e, a], t0) = addNodes 2 emptyGraph
    t = edge e a t0

-- | 'sharedCause' with an @all-of@ read on top: @E → A(n) → B@, where @B@
-- fires only if __every__ instance of @A@ does.
--
-- The partner of @'allOf' n p@ under __L1__. The two agree on @A@'s rate and
-- disagree on @B@: an @all-of@ over @n@ independent instances at rate @p@ is
-- @p^n@, and over @n@ instances that move together it is @p@. So the child's
-- answer is a function of the parent's /dispersion/ and not of its rate, which
-- is what L1 asserts. Measured per carrier by
-- @law\/L1-DISPERSION-CHANGES-THE-ANSWER@ in "Test.Infer.LawSpec".
allOfShared :: Int -> Double -> ([NodeId], Prob)
allOfShared n p = (ns, mkNetwork t
  [ (e, Input 1 p)
  , (a, Gated (mkGate n Disjunctive [EdgeSpec OneToMany 1 Existential Positive]))
  , (b, Gated (mkGate 1 Disjunctive [edgeAt AnyAny n Universal])) ])
  where
    (ns@[e, a, b], t0) = addNodes 3 emptyGraph
    t = edge a b (edge e a t0)

-- | @A@ of population @nP@ feeding @B@ of population @nC@ through a
-- @ManyToOne@ edge: each child instance draws a share of the parents.  This is
-- the one shape whose answer the model does not determine — it depends on the
-- wiring — and it is what @population\/the-wirings-disagree@ exercises.
manyToOneModel :: Int -> Int -> Double -> ([NodeId], Prob)
manyToOneModel nP nC p = (ns, mkNetwork t
  [ (a, Input nP p)
  , (b, Gated (mkGate nC Disjunctive [edgeAt ManyToOne nP Existential])) ])
  where
    (ns@[a, b], t0) = addNodes 2 emptyGraph
    t = edge a b t0
