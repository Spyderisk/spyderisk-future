{-# LANGUAGE DataKinds #-}

-- | __The wiring of a model__: which relations a system has, and what the
-- causal edges generated from them mean.
--
-- An 'Arity' is the __wiring__ of a relation, read at the level of
-- cardinality: whether each end holds one instance or many.  It does not say
-- how many there are in a particular system.  The four arities name the four
-- wirings a relation can have, and @AnyAny@ is the complete one: every
-- instance at one end is related to every instance at the other.  A wiring
-- that is neither (a ring of rooms, a row of doors) is not expressible; its
-- classes are split until each relation is one of the four.
--
-- Both maps here are therefore part of the model rather than an annotation on it, and neither
-- is a function of the populations:
--
-- @
--   RelationArities   asserted, per system relation class
--   CausalArities     derived at each causal firing, from role uniqueness and
--                     the asserted relation arities
-- @
--
-- The populations live apart, in "Spyderisk.Likelihood.Input.Grounding", and may be
-- changed without changing either map.  What a population does decide is the
-- /number/ an arity is read for: 'Spyderisk.Likelihood.Input.Grounding.fanOut' turns an
-- arity plus two populations into a degree, and at singleton populations all
-- four arities give one, so declaring @1@-to-many over classes that happen to
-- hold one instance apiece costs nothing.
--
-- == The domain gives the upper bound
--
-- A relation type's arity ('Spyderisk.Model.Domain.lookupRelationArity') is
-- the widest wiring any system relation of that type may have.  A system
-- relation class may narrow it — a type declared @AnyAny@ may be used at one
-- end or both — but not widen it, which is 'arityRefines'.  'relationArity'
-- applies that reading: the class's own assertion where there is one, the
-- type's otherwise, so an unnarrowed relation is wired completely.
--
-- Checked in "Test.Spyderisk.ArityConstraintSpec".
module Spyderisk.Model.Arity
  ( -- * The two maps
    RelationArities
  , CausalArities
  , noRelationArities
  , noCausalArities
    -- * Reading them
  , relationArity
  , causalArity
  , withCausalArities
    -- * The refinement order
  , arityRefines
  , unrefinedRelations
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.TypedGraph (FiberedTypedGraph)
import Spyderisk.Model.Sort (Sort(..), Nid, Eid)
import Spyderisk.Model.Domain (DomainModel, arityAnnotation, lookupRelationArity)
import Spyderisk.Model.System (SystemModel, systemNodeType)
import Spyderisk.Vocab.Cardinality (Arity(..))

-- | __Asserted__ arities, keyed by system asset-relation class.
--
-- Absent keys are not errors: a class that asserts nothing takes its type's
-- arity, so the empty map is the model where the domain decides everything.
type RelationArities = Map (Nid 'System) Arity

-- | __Derived__ arities, keyed by causal model edge.
--
-- A structural relation is a /node/ of the model rather than an edge, and its
-- arity is a 'RelationArities' lookup; only causal edges appear here.  An
-- absent key is left to the reader's default.
type CausalArities = Map (Eid 'System) Arity

-- | Nothing narrowed: every relation class takes its domain type's arity.
noRelationArities :: RelationArities
noRelationArities = Map.empty

-- | Nothing derived: every causal edge falls back to its reader's default,
-- which for the inference lift is 'Spyderisk.Vocab.Cardinality.OneToOne'.
noCausalArities :: CausalArities
noCausalArities = Map.empty

-- | A system relation class's arity: its own assertion, or its type's.
--
-- 'Nothing' where neither states one, which for a well-formed domain means the
-- node is not an asset relation.
--
-- \(O(\log n)\), two map lookups.
-- | __Generalised beyond 'SystemModel'__: 'systemNodeType' reads only the
-- model's own typing morphism, so the same lookup serves a narrow
-- @'Spyderisk.Model.Domain.StructuralDomainGraph'@-typed model exactly as it
-- serves a full one. Every existing caller is unaffected.
relationArity :: DomainModel -> FiberedTypedGraph t -> RelationArities -> Nid 'System -> Maybe Arity
relationArity dm m ras r = case Map.lookup r ras of
  Just ar -> Just ar
  Nothing -> lookupRelationArity (systemNodeType m r) (arityAnnotation dm)

-- | A causal edge's arity, if a firing derived one.
causalArity :: CausalArities -> Eid 'System -> Maybe Arity
causalArity cas e = Map.lookup e cas

-- | Add derived arities, the new ones winning, so that this is the step of a
-- fold over firings.
withCausalArities :: [(Eid 'System, Arity)] -> CausalArities -> CausalArities
withCausalArities as cas = Map.union (Map.fromList as) cas

-- | __Is the first arity no wider than the second?__  @'Spyderisk.Vocab.Cardinality.One'@ refines
-- @'Spyderisk.Vocab.Cardinality.Many'@ at each endpoint independently, and nothing widens.
--
-- This is the pointwise order of 'Spyderisk.Vocab.Cardinality.Cardinality',
-- for which @'Spyderisk.Vocab.Cardinality.One' < 'Spyderisk.Vocab.Cardinality.Many'@, so a type declared @AnyAny@ is
-- narrowed by any of the four and a type declared @OneToOne@ only by itself.
arityRefines :: Arity -> Arity -> Bool
arityRefines (Arity s t) (Arity s' t') = s <= s' && t <= t'

-- | The asserted relation classes that widen their type, with the two arities.
--
-- Empty for a well-formed model.  \(O(n \log n)\) in the assertions.
-- | __Generalised beyond 'SystemModel'__, for the same reason 'relationArity'
-- is.
unrefinedRelations
  :: DomainModel -> FiberedTypedGraph t -> RelationArities
  -> [(Nid 'System, Arity, Arity)]  -- ^ (the class, what it asserts, what its type allows)
unrefinedRelations dm m ras =
  [ (r, ar, typeAr)
  | (r, ar) <- Map.toList ras
  , Just typeAr <- [lookupRelationArity (systemNodeType m r) (arityAnnotation dm)]
  , not (ar `arityRefines` typeAr)
  ]
