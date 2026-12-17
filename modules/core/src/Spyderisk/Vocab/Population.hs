{-# LANGUAGE PatternSynonyms #-}

-- | __How much a class stands for__, and how much of it one instance sees.
--
-- A population is not a number.  It is whatever the instance uses to say how
-- many instances a class abbreviates, and the arithmetic of that — a
-- commutative monoid with a floored residual — is
-- "Math.Residuated".  What this module adds is the one thing that arithmetic
-- is not: the reading of an 'Arity'.
--
-- == The two directions
--
-- The generation layer and the inference layer use the /same three
-- quantities/ — an edge's 'Arity', the parent's population and the child's —
-- for two different things:
--
-- @
--   generation:  given the populations, count the instances
--                a class stands for                           (times, quotient)
--   inference:   given the arity and the populations,
--                compute how many parents one child sees      (share)
-- @
--
-- The 'Arity' is an input to both and is derived from neither: it says which
-- wirings the model permits, which is a statement about the model and not
-- about how many instances a particular system happens to hold.  See
-- "Spyderisk.Model.Arity".
module Spyderisk.Vocab.Population
  ( -- * The arithmetic
    Population
  , module Math.Residuated
    -- * Reading an arity
  , share
  ) where

import Math.Residuated

import Spyderisk.Vocab.Cardinality
  ( Arity, pattern OneToOne, pattern OneToMany, pattern ManyToOne
  , pattern AnyAny )

-- | The population arithmetic every layer may use: a 'ResiduatedMonoid', under
-- the name the domain uses for it.
--
-- __Excludes__ any way to get a count out, and deliberately.  A population is
-- a quantity in an ordered monoid and need not be a number: on an ordinal
-- scale it is a __rank, not a count__ — the scale says \"many\", not
-- \"twenty\" — so an algorithm computing with a number extracted from one
-- would silently give an ordinal model count semantics.  Everything here is
-- written against 'times', 'unit' and 'quotient' instead, and the one question
-- a caller might otherwise have wanted a count for — /is this class a
-- singleton?/ — is @/= 'unit'@.
type Population = ResiduatedMonoid

-- | __How many parent instances one child instance depends on__, for an edge
-- of this arity between classes of these populations.
--
-- A function and not a class method: the case analysis is the same for every
-- scale.  Three of the four arities are fixed by the arity alone, and only
-- @ManyToOne@ consults the scale, through its 'quotient'.
--
-- Consumed by the carriers that reduce an edge to a single effective count
-- ("Spyderisk.Likelihood.Impl.Value.SemiOrdinal").  A carrier working over full count
-- frames does not need it — it has 'Spyderisk.Likelihood.Impl.Carrier.driven',
-- which is finer.
--
-- \(O(1)\) beyond the scale's own 'quotient'.
share :: Population p => Arity -> p -> p -> p
share OneToOne  _  _  = unit       -- child i sees parent i
share OneToMany _  _  = unit       -- child sees the one parent
share AnyAny    np _  = np         -- child sees the whole parent class
share ManyToOne np nc = quotient np nc
