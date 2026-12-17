{-# LANGUAGE PatternSynonyms #-}

-- | The shared arithmetic of relation / population __cardinality__ — the
-- abstract vocabulary that mediates the domain layer and the inference layer
-- (which are never fully independent, only mediated by concepts like this one).
--
-- 'Cardinality' (@One | Many@) is the coarsest population abstraction: it
-- distinguishes a singleton from a non-singleton /without/ committing to a
-- population-size representation, and is the bottom rung of the size ladder
-- that continues into the ordinal population scales and real counts.
--
-- An 'Arity' is a pair of cardinalities, one per endpoint of a relation.  Its
-- four inhabitants are named by the pattern synonyms 'OneToOne', 'OneToMany',
-- 'ManyToOne', 'AnyAny', so code reads with the familiar flat names while the
-- structure stays the compositional pair: reversal is a swap ('reverseArity'),
-- and the two endpoints vary independently.  This is the one canonical type;
-- the domain's relation arity and the inference gate's edge multiplicity are
-- the /same/ thing, not two isomorphic-but-differently-encoded ones.
--
-- The @(Many, Many)@ point is always the complete wiring, 'AnyAny': every
-- source instance is related to every target instance.  A partial many-to-many
-- wiring (a ring, a row) is not one of the four; the classes are split until
-- each relation is.  The pinned test is "Test.Spyderisk.GroundingSpec".
--
-- == Cardinality is itself a population scale
--
-- 'Cardinality' is a 'ResiduatedMonoid', so everything written against the
-- population arithmetic runs at it: @'unit' = 'One'@, 'times' is the join
-- (@Many@ absorbs), 'quotient' is the identity in its first argument, and
-- @'Many'@ is 'saturated' — above a singleton the scale carries no further
-- information, which is what makes it the coarsest scale rather than a wrong
-- one.
--
-- This is the scale at which the /constraints/ of a model are read: a relation
-- says whether each end holds more than one instance, and that statement is
-- independent of how many instances a particular system happens to contain.
module Spyderisk.Vocab.Cardinality
  ( Cardinality(..)
  , Arity(..)
  , pattern OneToOne
  , pattern OneToMany
  , pattern ManyToOne
  , pattern AnyAny
  , reverseArity
  , composeArity
  ) where

import Math.Residuated (ResiduatedMonoid(..))

-- | Whether a relation endpoint (or a population) is a singleton or not.
data Cardinality = One | Many
  deriving (Eq, Ord, Show)

-- | The coarsest population scale: a singleton, or not.
--
-- @'quotient' a b = a@ discharges the residual law in both directions.  For
-- @a = 'One'@ no @c@ satisfies @c \`times\` 'Many' <= 'One'@, so the floor at
-- 'unit' is what is returned; for @a = 'Many'@, 'Many' itself is the greatest
-- such @c@.  'Many' is 'saturated', so an equality between two non-singletons
-- is not evidence that they have the same size --- which is why the arity
-- derivation compares fan-outs rather than products.
instance ResiduatedMonoid Cardinality where
  unit          = One
  times         = max
  quotient a _  = a
  saturated     = (== Many)

-- | The arity of a relation: the 'Cardinality' at each endpoint.
data Arity = Arity { srcCard :: Cardinality, trgCard :: Cardinality }
  deriving (Eq, Ord)

-- | One instance at each end: the two classes are in bijection.
pattern OneToOne :: Arity
pattern OneToOne  = Arity One  One

-- | One instance at the source, many at the target: one source instance is
-- shared between many target instances.
pattern OneToMany :: Arity
pattern OneToMany = Arity One  Many

-- | Many at the source, one at the target: the source instances /tile/ the
-- target instances, each target instance getting its own.
pattern ManyToOne :: Arity
pattern ManyToOne = Arity Many One

-- | Many at both ends, uniformly: every source instance relates to every
-- target instance.
pattern AnyAny :: Arity
pattern AnyAny    = Arity Many Many

{-# COMPLETE OneToOne, OneToMany, ManyToOne, AnyAny #-}

-- | Show the flat name rather than the underlying pair.
instance Show Arity where
  show OneToOne  = "OneToOne"
  show OneToMany = "OneToMany"
  show ManyToOne = "ManyToOne"
  show AnyAny    = "AnyAny"

-- | Reverse a relation's direction: swap the endpoint cardinalities
-- (@OneToMany \<-> ManyToOne@; @OneToOne@ and @AnyAny@ are fixed points).
reverseArity :: Arity -> Arity
reverseArity (Arity s t) = Arity t s

-- | __The relation a path of two relations permits__: @x -> y@ then @y -> z@
-- gives @x -> z@.
--
-- Either end of the composite may be 'Many' as soon as either step may be.  One
-- @x@ reaches several @z@ when it may reach several @y@, or when one @y@ may
-- reach several @z@, and the same holds read from @z@.  So the composite is the
-- /largest/ relation the path allows, which is how a single relation's arity is
-- read when it is used as a constraint, and 'OneToOne' is the identity.
--
-- [composition is associative, and 'OneToOne' is its identity]
--     Each endpoint is the join of the two steps' endpoints, and the join is
--     both.  Checked by @arity\/COMPOSITION-IS-ASSOCIATIVE-WITH-ONETOONE-AS-UNIT@
--     in "Test.Spyderisk.GenerateSpec".
--
-- [reversing a composite reverses the path]
--     @'reverseArity' ('composeArity' a b) == 'composeArity' ('reverseArity' b) ('reverseArity' a)@.
--     Checked by @arity\/REVERSING-A-COMPOSITE-REVERSES-THE-PATH@ in
--     "Test.Spyderisk.GenerateSpec".
--
-- \(O(1)\).
composeArity :: Arity -> Arity -> Arity
composeArity (Arity s1 t1) (Arity s2 t2) = Arity (max s1 s2) (max t1 t2)
