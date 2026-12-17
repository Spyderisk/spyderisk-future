{-# LANGUAGE DataKinds #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | __How many instances each class of a system model stands for__: one
-- population per class, and the evaluation of what generation recorded.
--
-- __An input method.__  A 'Grounding' is stated at the population type of the
-- likelihood implementation the model is being read through, so this is where
-- a user says how large a model's classes are, once an implementation has been
-- chosen.  "Spyderisk.Model.Generate" states no population: it records how
-- each class it creates is to be /counted/, and reads the population
-- arithmetic only at 'Spyderisk.Vocab.Cardinality.Cardinality', to derive what
-- a wiring is.
--
-- A system model is a graph of /classes/, and a class abbreviates a population
-- of exchangeable instances.  A 'Grounding' is the annotation that says how
-- many.  A class graph, its arities ("Spyderisk.Model.Arity") and a grounding
-- together make a ground graph.
--
-- The same type labels all three models of the pipeline, and a 'Grounding'
-- grows as the pipeline runs:
--
-- @
--   tangible     ASSERTED by the modeller, per asset
--   structural   derived at each structural firing
--   causal       derived at each causal firing
-- @
--
-- "Spyderisk.Model.Generate" records /how/ to count each class it creates, as
-- a 'Spyderisk.Model.Generate.PopRecipe'; 'groundWith' below evaluates those
-- recipes, at whatever population type the caller reads the model through.
--
-- == An annotation, not part of the model
--
-- Populations may be changed --- restated on another scale, or raised and
-- lowered --- without changing the model they annotate.  In particular the
-- arities do not move with them: which wiring a relation has is a
-- statement of the model, and lives in "Spyderisk.Model.Arity".
--
-- What a population decides is the /number/ an arity is read for.  Three
-- offices and six doors is consistent with either of
--
-- @
--   OneToMany   each office has its own two doors    6 \/ 3 = 2 doors per office
--   AnyAny      every office opens onto all six      6 doors per office
-- @
--
-- __Both readings have the same two populations__ --- three and six --- so the
-- grounding cannot tell them apart.  What does is the declared 'Arity': the
-- doors tile the offices under
-- 'Spyderisk.Vocab.Cardinality.OneToMany' and are shared between them under
-- 'Spyderisk.Vocab.Cardinality.AnyAny'.  The relation's __degree__ --- how
-- many instances of the far end one instance of the near end reaches --- is
-- then a consequence of the two together, which is what 'fanOut' and 'fanIn'
-- compute, and it is 2 in the first reading and 6 in the second.
--
-- These two are the only wirings three offices and six doors are consistent with:
-- 'checkCoherence' refuses 'Spyderisk.Vocab.Cardinality.OneToOne' and
-- 'Spyderisk.Vocab.Cardinality.ManyToOne' at these populations, both of which
-- would put one door to an office and so count three doors where the
-- grounding states six.
--
-- At singleton populations all four arities give a degree of one, so a
-- relation declared with many at an end costs nothing where a system holds one.
--
-- == A population is not a count
--
-- A population lives at the instance's own
-- 'Spyderisk.Vocab.Population.Population' type, not at 'Int'.  A model read
-- through an ordinal carrier states its populations ordinally.  The coarsest
-- scale of all is 'Spyderisk.Vocab.Cardinality.Cardinality' itself, which
-- distinguishes a singleton from a non-singleton and nothing more; that is the
-- scale the arity derivation runs at.
--
-- == Beside the model
--
-- This is a side annotation, in the same style
-- 'Spyderisk.Model.Domain.arityAnnotation' sits beside the domain graph.  The
-- typed-graph machinery is untouched, and a model with no grounding behaves as
-- one where every class is a 'Math.Residuated.unit', which is what
-- 'noGrounding' is.
--
-- Checked in "Test.Spyderisk.GroundingSpec".
module Spyderisk.Likelihood.Input.Grounding
  ( Grounding
  , noGrounding
  , populationOf
  , withPopulations
    -- * The wiring, derived
  , fanOut
  , fanIn
    -- * Coherence
  , Incoherence(..)
  , checkCoherence
    -- * Evaluating what generation recorded
  , groundWith
  , reachAlong
    -- * For models that were not generated
  , groundingByType
  ) where

import Control.Monad (foldM)
import Data.List (nub)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (listToMaybe)

import Math.TypedGraph (FiberedTypedGraph, IsTypedGraph, tgBase, qArrows)
import Spyderisk.Model.Sort (Sort(..), Nid(..))
import Spyderisk.Model.Domain (DomainModel)
import Spyderisk.Model.System (SystemModel, systemNodeType)
import Spyderisk.Model.Generate
  ( GenerateError(..), PopRecipe(..), PopRecipes, tupleCount )
import Spyderisk.Vocab.Cardinality
  ( Arity, reverseArity
  , pattern OneToOne, pattern OneToMany, pattern ManyToOne, pattern AnyAny )
import Spyderisk.Vocab.Population (Population, ResiduatedMonoid(..))

-- | The population of each class of a system model.
--
-- Keyed by __model__ class, not by domain type, so two classes of the same
-- type may differ in size.  An absent key is not an error: it reads as 'unit',
-- so the empty map is a well-formed all-singleton model rather than an
-- incomplete one.
type Grounding p = Map (Nid 'System) p

-- | Every class a singleton.
noGrounding :: Grounding p
noGrounding = Map.empty

-- | A class's population; 'unit' if unstated.
populationOf :: Population p => Grounding p -> Nid 'System -> p
populationOf g n = Map.findWithDefault unit n g

-- | Add populations.  The new ones win, which is what makes this usable as the
-- step of a fold over firings: a class created later is described by the
-- firing that created it.
withPopulations :: [(Nid 'System, p)] -> Grounding p -> Grounding p
withPopulations ps g = Map.union (Map.fromList ps) g

-- ---------------------------------------------------------------------------
-- The wiring
--
-- An 'Arity' reads @Arity srcCard trgCard@ as /sources per target/ and
-- /targets per source/; see "Spyderisk.Vocab.Cardinality".

-- | __How many target instances one source instance reaches__, for a relation
-- of this 'Arity' between classes of these populations.
--
-- Each of the four arities determines it, given the two populations:
--
-- @
--   OneToOne   (One , One )   1              a bijection
--   OneToMany  (One , Many)   n(B) \/ n(A)    one source shared between targets
--   ManyToOne  (Many, One )   1              the sources tile the targets
--   AnyAny     (Many, Many)   n(B)           every source reaches every target
-- @
--
-- @AnyAny@ is not underdetermined: @(Many, Many)@ is always the complete
-- bipartite wiring.  A partial wiring between two many-instance classes (a
-- ring, a row) is not one of the four arities; the classes are split until
-- each relation is.
--
-- The @OneToMany@ row is a 'quotient', so on a saturating scale it is only as
-- exact as the scale is; 'checkCoherence' is what says whether the answer can
-- be trusted.
--
-- \(O(1)\) beyond the scale's own 'quotient'.
fanOut :: Population p => Arity -> p -> p -> p
fanOut OneToOne  _  _  = unit
fanOut OneToMany nA nB = quotient nB nA
fanOut ManyToOne _  _  = unit
fanOut AnyAny    _  nB = nB

-- | __How many source instances one target instance is reached by__ — 'fanOut'
-- read from the other end.
--
-- Reversing a relation swaps the endpoint cardinalities and the two
-- populations, which is exactly 'reverseArity', so this needs no second case
-- analysis.  Its rows come out as
--
-- @
--   OneToOne   1        OneToMany  1        ManyToOne  n(A) \/ n(B)        AnyAny  n(A)
-- @
fanIn :: Population p => Arity -> p -> p -> p
fanIn ar nA nB = fanOut (reverseArity ar) nB nA

-- ---------------------------------------------------------------------------
-- Coherence

-- | Why a relation's arity and its endpoints' populations describe no actual
-- wiring.
data Incoherence p = Incoherence
  { icRelation  :: Nid 'System
  , icSource    :: Nid 'System
  , icTarget    :: Nid 'System
  , icPairsFrom :: p   -- ^ @n(A) ⋅ f@, counting pairs from the source end
  , icPairsTo   :: p   -- ^ @n(B) ⋅ g@, counting them from the target end
  }
  deriving (Eq, Show)

-- | Check the coherence law for each @(relation, arity, source, target)@ given.
--
-- Exchangeability makes the ground relation biregular — every instance of a
-- class is wired like every other, which is what a class /is/ — so counting
-- the related pairs from each end must agree:
--
-- @
--   n(A) ⋅ f  =  n(B) ⋅ g
-- @
--
-- @f@ and @g@ are derived and not asserted, so this is a check that the
-- declared arity /fits/ the two populations:
--
-- @
--   OneToOne    n(A) = n(B)                    the two classes are equinumerous
--   OneToMany   n(A) divides n(B)
--   ManyToOne   n(B) divides n(A)
--   AnyAny      —                              always, at n(A) ⋅ n(B) both ends
-- @
--
-- Three offices, five doors and a @OneToMany@ relation is a failing case: the
-- floored 'quotient' gives one door per office, which counts five doors from
-- one end and three from the other, and no biregular wiring realises that.
--
-- __Saturated quantities are not checked__, and that is deliberate rather than
-- lax: above the top of an ordinal scale the two sides carry no information to
-- disagree with, so reporting an error there would be reporting the scale's
-- coarseness as the model's mistake.
checkCoherence
  :: forall p. Population p
  => Grounding p
  -> [(Nid 'System, Arity, Nid 'System, Nid 'System)]
     -- ^ (relation, its arity, source class, target class) — all structural
  
  -> [Incoherence p]
checkCoherence g rels =
  [ Incoherence r src trg fromEnd toEnd
  | (r, ar, src, trg) <- rels
  , let nA      = populationOf g src
        nB      = populationOf g trg
        fromEnd = nA `times` fanOut ar nA nB
        toEnd   = nB `times` fanIn  ar nA nB
  , not (saturated fromEnd || saturated toEnd)
  , fromEnd /= toEnd
  ]

-- ---------------------------------------------------------------------------
-- Evaluating what generation recorded

-- | __How many @y@-instances one @x@-instance reaches__, along a relation of
-- the rule's own pattern; 'Nothing' if no relation of the pattern joins them.
--
-- The arity read at the populations two roles actually hold, which is the
-- fan-out along that edge.  'Spyderisk.Model.Generate.arityAlong' is the same
-- scan keeping the constraint instead of evaluating it, and
-- @'reachAlong' rels pop x y == 'fanOut' \<$\> 'Spyderisk.Model.Generate.arityAlong' rels x y
-- \<*\> pure (pop x) \<*\> pure (pop y)@, because 'fanIn' is 'fanOut' of the
-- 'Spyderisk.Vocab.Cardinality.reverseArity'.
--
-- \(O(|rels|)\), one scan.
reachAlong
  :: Population p
  => [(Nid 'System, Nid 'System, Arity)]
  -> (Nid 'System -> p) -> Nid 'System -> Nid 'System -> Maybe p
reachAlong rels pop x y = listToMaybe $
  [ fanOut ar (pop s) (pop t) | (s, t, ar) <- rels, s == x, t == y ] ++
  [ fanIn  ar (pop s) (pop t) | (s, t, ar) <- rels, s == y, t == x ]

-- | __Evaluate one recipe__ against the populations derived so far.
evalRecipe :: Population p => Grounding p -> PopRecipe -> Either [Nid 'System] p
evalRecipe g (PopRecipe roles rels) =
    tupleCount (reachAlong rels pop) pop roles
  where pop = populationOf g

-- | __Populations of the tangible model to populations of everything the rules
-- built__ — the annotation step, separated from the generation it annotates.
--
-- Generation records a 'Spyderisk.Model.Generate.PopRecipe' per created class
-- and reads no population; this evaluates those recipes, in firing order,
-- extending the grounding as it goes so that a class counted from another
-- class reads what that one's own recipe gave it.  The grounding passed in is
-- returned extended rather than replaced: assets the modeller stated are not
-- created by any firing.
--
-- __The scale is the caller's.__  The same model grounds at @Int@, at an
-- ordinal population scale, or at
-- 'Spyderisk.Vocab.Cardinality.Cardinality', which is what makes the
-- population an annotation and the model not.  A class the recipes do not
-- mention keeps whatever the input grounding gave it, and 'unit' if that was
-- silent.
--
-- Fails with 'CyclicRoles' where a recipe's roles are not a tree.  Generation
-- has already refused those with 'Spyderisk.Model.Generate.cyclicRoles', so a
-- failure here means a recipe was built some other way.
groundWith
  :: Population p => PopRecipes -> Grounding p -> Either [GenerateError] (Grounding p)
groundWith rs g0 = foldM step g0 rs
  where
    step g (c, r) = case evalRecipe g r of
      Left  comp -> Left [CyclicRoles c comp]
      Right n    -> Right (withPopulations [(c, n)] g)

-- | Populations stated __directly, by domain type__, deriving nothing.
--
-- For hand-built fixtures: a model assembled by hand was not generated from
-- anything, so there is no firing to read.  It carries that reading's
-- limitation with it — every class of a type gets the same population, which
-- is precisely what generating them together exists to improve on.
-- | __Generalised beyond 'SystemModel'__: reads only the model's own edges,
-- so this reads a narrow 'Spyderisk.Model.System.CausalModel' exactly as it
-- reads a full one.
groundingByType :: IsTypedGraph t => DomainModel -> FiberedTypedGraph t -> Map (Nid 'Domain) p -> Grounding p
groundingByType dm m byType = Map.fromList
    [ (n, p)
    | n <- allNodes
    , Just p <- [Map.lookup (systemNodeType m n) byType] ]
  where
    _        = dm
    allNodes :: [Nid 'System]
    allNodes =
      nub (concat [ [Nid s, Nid t] | (_, (s, t)) <- Map.toList (qArrows (tgBase m)) ])
