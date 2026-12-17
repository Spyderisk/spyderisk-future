-- | __What crosses into the calculator, and what comes back out.__  The pieces
-- of the boundary, and the one step that joins the two halves of an input.
--
-- @
--   'modelInput'   declarations and values  ->  what 'Spyderisk.Infer.runSolver' takes
-- @
--
-- == The files that cross, and the model that does not
--
-- In: a model (declarations, "Spyderisk.Exchange.Model"), read from a
-- generated causal model by "Spyderisk.Turtle.Causal"; the exogenous priors,
-- from a priors file ("Spyderisk.Exchange.Priors"); the populations and the
-- correlation, which the model declares. That is everything a run needs that
-- is a statement /about the model/.
--
-- Out: a result file ("Spyderisk.Exchange.Result").
--
-- Not in: __which carrier and which solver__.  Those are statements about the
-- /calculation/, they are chosen where 'Spyderisk.Infer.runSolver' is called,
-- and the same input is meant to be run through several of them.  A priors file
-- names the scale a value is written on — @ordinal5@, @probability@ — and never
-- the implementation that will read it:
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.JavaLik' and
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.DeMorganLik' both read @ordinal5@,
-- and a caller wraps after reading.
--
-- == Nothing in @src\/@ imports this
--
-- An input has to name both sides of the boundary it sits on: the modelling
-- layer (a causal model), the input methods (priors and populations) and the
-- inference layer (what a run takes).  No layer may name all three.  A
-- namespace that nothing depends on can, without carrying any of it into
-- anything — the device "Spyderisk.Catalogue" already uses, and
-- @doc-src\/check-layers.sh@ checks both halves of it.  The executables and
-- the specification suite are outside @src\/@ and import this freely.
--
-- Checked in "Test.Spyderisk.ExchangeSpec".
module Spyderisk.Exchange
  ( -- * An input's two halves, joined
    modelInput
  , toModelInput
    -- * What an input says that the lift will not read
  , unreadStatements
    -- * The pieces
  , module Spyderisk.Exchange.Model
  , module Spyderisk.Exchange.Priors
  , module Spyderisk.Exchange.Result
  , module Spyderisk.Exchange.Scale
  , module Spyderisk.Exchange.Syntax
  , module Spyderisk.Exchange.Values
  ) where

import qualified Data.IntMap.Strict as IntMap
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.TypedGraph (NodeId(..))
import Spyderisk.Infer (ModelInput(..))
import Spyderisk.Infer.Solver.Translate (toNetwork)
import Spyderisk.Model.Sort (Nid(..))
import Spyderisk.Vocab.Population (Population)
import Spyderisk.Exchange.Model
import Spyderisk.Exchange.Priors
import Spyderisk.Exchange.Result
import Spyderisk.Exchange.Scale
import Spyderisk.Exchange.Syntax
import Spyderisk.Exchange.Values

-- | __A model and its values, as what a solver takes.__
--
-- The one step that can still fail after the model is built is the priors: an
-- exogenous class reached by no prior and no default has no value, and
-- inventing one is the thing a risk calculation must not do.
toModelInput :: ExchangeModel -> Values i p -> Either [Defect] (ModelInput i p)
toModelInput m vs = do
  cm <- causalModelOf m
  pr <- resolvePriors cm vs
  pure ModelInput
    { miCausal     = cm
    , miArities    = exArities m
    , miCorrelated = correlationOf vs
    , miPrior      = pr
    , miGrounding  = valPopulations vs
    }

-- | __Declarations and values, in one call__: build the model, join it to its
-- values, and report what the values say that has no effect.
modelInput
  :: Maybe String -> Declarations -> Values i p
  -> Either [Defect] (ModelInput i p, [Remark])
modelInput about decls vs = do
  m  <- buildExchange about decls
  mi <- toModelInput m vs
  pure (mi, checkValues (exCausal m) vs)

-- | __What an input states about a class the calculator will never read.__
--
-- A class reaches the lifted network only by being an endpoint of a causal
-- edge — @causedBy@, @induces@, @hasControl@ or @triggeredBy@ — or by being
-- pulled in as one end of the pairing that places a synthetic OR node.  A
-- class that no such edge touches is in the model and not in the network, and
-- everything the file says about it is inert.
--
-- __The case worth catching is an asset's population.__  An asset appears in a
-- causal model — the causal model /is/ the structural model plus the causal
-- nodes — and the lift reads none of it: an asset is not a node of the
-- network, so it has no likelihood and its population is not consulted.
--
-- In a model this library generated, a property's population is derived from
-- its asset's as the rules fire.  In an input there are no firings, so a
-- population belongs on the __property__, and one written on the asset does
-- nothing at all.  That is a natural mistake and it has no other symptom, so
-- it must not be silent.
--
-- Separate from 'checkValues', and not folded into 'modelInput', because
-- answering it needs the lift: which classes reach the network is
-- 'Spyderisk.Infer.Solver.Translate.toNetwork'\'s answer and must not be
-- re-derived here, where it could drift from it.
--
-- \(O(n \log n)\) beyond the cost of the lift.
unreadStatements
  :: Population p => ModelInput i p -> Values i p -> [Remark]
unreadStatements mi vs = concat
  [ [ remark ("the population of " ++ n ++ " is not read: no causal edge \
              \touches that class, so it is in the model and not in the \
              \network.  A population belongs on a property rather than on \
              \the asset that has it")
    | Nid (NodeId n) <- Map.keys (valPopulations vs)
    , not (Set.member (NodeId n) reached) ]
  , [ remark ("the prior for " ++ n ++ " is not read: no causal edge touches \
              \that class, so it is in the model and not in the network")
    | Nid (NodeId n) <- Map.keys (valPriorByClass vs)
    , not (Set.member (NodeId n) reached) ]
  ]
  where
    (_, back) = toNetwork (miCausal mi) (miArities mi) (miCorrelated mi)
                          (miPrior mi) (miGrounding mi)
    reached = Set.fromList [ n | Nid n <- IntMap.elems back ]
