{-# LANGUAGE DataKinds #-}

-- | __The value half of an input__: the exogenous priors, the populations, and
-- which exogenous classes are correlated.
--
-- These are what a modeller asserts about a model, as opposed to what a model
-- is. They reach the calculator from two places: the priors and the correlated
-- classes from a priors file ("Spyderisk.Exchange.Priors"), and the
-- populations and the correlation a generated model declares from its Turtle
-- ("Spyderisk.Turtle.Causal").
--
-- "Spyderisk.Exchange.Model" is the other half, and carries no value at all.
--
-- == Priors are per class; per type is a convenience
--
-- 'Spyderisk.Likelihood.Input.Priors.Priors' is @'Nid' \''System -> i@ — a
-- total function on classes, in which a domain type plays no part.  The
-- @prior type@ form exists because a modeller often has one statement to make
-- about a whole vocabulary entry, and because
-- 'Spyderisk.Likelihood.Input.Priors.priorsByType' is the reading that gives
-- it to every class of that type.  It is __not__ the primary form, and where
-- the two disagree the class wins:
--
-- @
--   prior class   >   prior type   >   prior default
-- @
--
-- 'resolvePriors' is that precedence, and is the only place it is stated.
--
-- == What a population's absence means
--
-- A class with no population reads as
-- 'Spyderisk.Vocab.Population.unit' — one instance — because that is what
-- 'Spyderisk.Likelihood.Input.Grounding.populationOf' does with an absent key.
-- So the empty grounding is a well-formed all-singleton model rather than an
-- incomplete one, and an input need mention only the classes that are larger
-- than one.
--
-- == Two things an input may say that have no effect
--
-- Both come back from 'checkValues' as 'Remark's rather than stopping a run,
-- because the input does denote a model and this is the model it denotes:
--
--   * a prior for a class whose core kind makes it __endogenous__.  Which
--     classes carry priors is derived — a class is endogenous exactly when
--     'Spyderisk.Model.System.derivedClasses' lists it: a threat, a behaviour,
--     or a control strategy that has controls — so stating it would be a
--     second source of truth, and a prior on a threat is simply never read.
--   * a population, prior or correlation naming a class the model does not
--     declare.
--
-- A correlation is subject to the same first rule: only an exogenous class's
-- own population can be read either way, so a correlation for an endogenous
-- class is reported and not read, exactly as a prior for one is.
--
-- Checked in "Test.Spyderisk.ExchangeSpec".
module Spyderisk.Exchange.Values
  ( -- * The values an input carries
    Values(..)
  , noValues
    -- * Reaching the calculator's own types
  , resolvePriors
  , correlationOf
  , checkValues
  ) where

import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import qualified Data.Set as Set
import Data.Set (Set)

import Math.TypedGraph (FiberedTypedGraph, IsTypedGraph, NodeId(..), PlainMap, TypedGraph, qObjects, tgBase)
import Spyderisk.Likelihood.Input.Correlation (Correlation(..))
import Spyderisk.Likelihood.Input.Grounding (Grounding, noGrounding)
import Spyderisk.Likelihood.Input.Priors (Priors)
import Spyderisk.Model.Sort (Nid(..), Sort(..))
import Spyderisk.Model.System (derivedClasses, systemNodeType)
import Spyderisk.Exchange.Syntax

-- ---------------------------------------------------------------------------
-- The values

-- | __What the value half of an input denotes.__
--
-- Data rather than a 'Spyderisk.Likelihood.Input.Priors.Priors' function,
-- because a function cannot be written to a file.  'resolvePriors' turns it
-- into one, against a model.
data Values i p = Values
  { valPriorDefault :: Maybe i
    -- ^ What an exogenous class matched by no other line reads.  'Nothing'
    -- where the file said nothing, which 'resolvePriors' refuses if any class
    -- needs it.
  , valPriorByType  :: Map (Nid 'Domain) i
  , valPriorByClass :: Map (Nid 'System) i
  , valPopulations  :: Grounding p
  , valCorrelated   :: Set (Nid 'System)
    -- ^ Every exogenous class whose population is to be read as
    -- 'Correlated'.  Absence from this set is 'Independent', today's
    -- reading; see 'correlationOf'.
  } deriving (Eq, Show)

-- | An input that states nothing: every class a singleton, no prior at all,
-- and every population independent.
--
-- Well formed only for a model with no exogenous class; 'resolvePriors' says
-- so for any other.
noValues :: Values i p
noValues = Values Nothing Map.empty Map.empty noGrounding Set.empty

-- ---------------------------------------------------------------------------
-- Reaching the calculator's own types

-- | __The precedence, applied: class, then type, then default.__
--
-- Refuses where an exogenous class is matched by nothing and the file states
-- no default, because the alternative is to invent a value — and a prior
-- nobody wrote is exactly what a risk calculation must not contain.
--
-- \(O(\log n)\) per lookup in the returned function; \(O(n \log n)\) to build.
-- | __Generalised beyond 'Spyderisk.Model.System.CausalModel'__: reads only the
-- model's own elements, so the same function works whichever model a caller
-- hands it. "Spyderisk.Exchange" always hands this the /narrow/
-- 'Spyderisk.Model.System.CausalModel', so 'exogenousClasses' below only ever
-- iterates causal-typed classes.
resolvePriors :: IsTypedGraph t => FiberedTypedGraph (TypedGraph PlainMap t) -> Values i p -> Either [Defect] (Priors i)
resolvePriors cm vs
  | null unmatched = Right look
  | otherwise = Left
      [ Defect 0 "" ("no prior reaches " ++ show (length unmatched)
          ++ " exogenous class(es), and the file states no `prior default`: "
          ++ unwords (take 4 [ n | Nid (NodeId n) <- unmatched ])
          ++ (if length unmatched > 4 then " ..." else "")) ]
  where
    look n = case Map.lookup n (valPriorByClass vs) of
      Just v  -> v
      Nothing -> case Map.lookup (systemNodeType cm n) (valPriorByType vs) of
        Just v  -> v
        Nothing -> case valPriorDefault vs of
          Just v  -> v
          Nothing -> error "Spyderisk.Exchange.Values.resolvePriors: \
                           \unreachable; checked when the function was built"

    unmatched =
      [ n | n <- exogenousClasses cm
      , not (Map.member n (valPriorByClass vs))
      , not (Map.member (systemNodeType cm n) (valPriorByType vs))
      , null (valPriorDefault vs) ]

-- | __Whether a class's population is read as correlated.__  A total
-- function, as 'Priors' is, because every class needs an answer and
-- @'Nid' \''System'@ not stated in 'valCorrelated' reads as 'Independent' —
-- today's reading.
--
-- \(O(\log n)\) per lookup.
correlationOf :: Values i p -> Nid 'System -> Correlation
correlationOf vs n
  | Set.member n (valCorrelated vs) = Correlated
  | otherwise                       = Independent

-- | __What a file says that will have no effect.__  See the module header.
--
-- \(O(n \log n)\).
-- | __Generalised beyond 'Spyderisk.Model.System.CausalModel'__, and
-- deliberately handed the /wide/ 'Spyderisk.Model.System.SystemModel' by
-- "Spyderisk.Exchange": a population stated on an asset must be reported by
-- name, which needs the asset to be visible at all — the narrow
-- 'Spyderisk.Model.System.CausalModel' does not contain one.
checkValues :: IsTypedGraph t => FiberedTypedGraph (TypedGraph PlainMap t) -> Values i p -> [Remark]
checkValues cm vs = concat
  [ [ remark ("a prior is stated for " ++ n ++ ", which is endogenous: its \
              \value is computed from its causes, and the statement is not read")
    | Nid (NodeId n) <- Map.keys (valPriorByClass vs)
    , Set.member (NodeId n) declared
      -- 'isEndogenous' reads the class's own typing, so it is only safe to
      -- ask once the class is known to be declared; an undeclared one is
      -- reported below instead, not asked whether it is endogenous.
    , isEndogenous cm (Nid (NodeId n)) ]
  , [ remark ("a prior is stated for class " ++ n ++ ", which the model does \
              \not declare")
    | Nid (NodeId n) <- Map.keys (valPriorByClass vs)
    , not (Set.member (NodeId n) declared) ]
  , [ remark ("a population is stated for class " ++ n ++ ", which the model \
              \does not declare")
    | Nid (NodeId n) <- Map.keys (valPopulations vs)
    , not (Set.member (NodeId n) declared) ]
  , [ remark ("a correlated statement is made for " ++ n ++ ", which is \
              \endogenous: only an exogenous class's own population is read \
              \either way, and the statement is not read")
    | Nid (NodeId n) <- Set.toList (valCorrelated vs)
    , Set.member (NodeId n) declared
    , isEndogenous cm (Nid (NodeId n)) ]
  , [ remark ("a correlated statement is made for class " ++ n ++ ", which \
              \the model does not declare")
    | Nid (NodeId n) <- Set.toList (valCorrelated vs)
    , not (Set.member (NodeId n) declared) ]
  ]
  where declared = qObjects (tgBase cm)

-- | __Every class that carries a prior.__
--
-- Derived exactly as 'Spyderisk.Infer.Solver.Translate.toNetwork' derives it,
-- so the two cannot disagree: both read 'Spyderisk.Model.System.derivedClasses'.
-- A class is endogenous when it is a threat, a behaviour, or a control strategy
-- that has controls, and exogenous otherwise.
exogenousClasses :: IsTypedGraph t => FiberedTypedGraph (TypedGraph PlainMap t) -> [Nid 'System]
exogenousClasses cm =
  [ n | NodeId x <- Set.toList (qObjects (tgBase cm))
      , let n = Nid (NodeId x)
      , not (isEndogenous cm n) ]

isEndogenous :: IsTypedGraph t => FiberedTypedGraph (TypedGraph PlainMap t) -> Nid 'System -> Bool
isEndogenous cm n = Set.member n (derivedClasses cm)
