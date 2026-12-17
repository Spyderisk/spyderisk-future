{-# LANGUAGE DataKinds #-}

-- | __The Haskell generation steps on Turtle__, as functions.
--
-- @
--   structuralStep   domain, tangible Turtle   ->  structural Turtle
--   causalStep       domain, structural Turtle ->  causal Turtle
-- @
--
-- Each reads its input graph against the domain model, runs the domain's rules
-- of its stage ("Spyderisk.Model.Generate"), and writes the result in the
-- shape the SPARQL pipeline writes ("Spyderisk.Turtle.Write"). A class's
-- cardinality is carried through: the input's own, and for what the rules
-- created, evaluated from the recipes generation recorded.
module Spyderisk.Turtle.Engine
  ( structuralStep
  , causalStep
  ) where

import qualified Data.Map.Strict as Map

import Math.TypedGraph (NodeId(..))
import Spyderisk.Exchange.Syntax (renderDefects)
import Spyderisk.Likelihood.Input.Grounding (Grounding, groundWith)
import Spyderisk.Model.Arity (noRelationArities)
import Spyderisk.Model.Domain (DomainModel)
import Spyderisk.Model.Generate (generateCausalModelWide, generateStructuralModel)
import Spyderisk.Model.Sort (Nid(..))
import Spyderisk.Turtle.Causal (Cardinality(Singleton, NonSingleton))
import Spyderisk.Turtle.Graph
import Spyderisk.Turtle.Model (TangibleReading(..), readTangible)
import Spyderisk.Turtle.Write
import qualified Spyderisk.Vocab.Cardinality as V

-- The tangible populations as the grounding generation starts from.
startGrounding :: TangibleReading -> Grounding V.Cardinality
startGrounding r = Map.fromList
  [ (Nid (NodeId n), case c of Singleton -> V.One; NonSingleton -> V.Many)
  | (n, c) <- Map.toList (trPopulations r) ]

-- | Tangible model to structural model, as Turtle text.
structuralStep :: DomainModel -> Graph -> Either String String
structuralStep dm g = do
  r <- either (Left . renderDefects) Right (readTangible dm g)
  (sm, recipes) <- either (Left . ("generation failed: " ++) . show) Right
                     (generateStructuralModel dm noRelationArities (trModel r))
  pops <- either (Left . ("generation failed: " ++) . show) Right
            (groundWith recipes (startGrounding r))
  Right (renderTurtle (prefixesOf g) (triplesOf g ++ structuralTriples dm g sm pops))

-- | Structural model to causal model, as Turtle text.
causalStep :: DomainModel -> Graph -> Either String String
causalStep dm g = do
  r <- either (Left . renderDefects) Right (readTangible dm g)
  (full, recipes, _) <- either (Left . ("generation failed: " ++) . show) Right
                          (generateCausalModelWide dm noRelationArities (trModel r))
  pops <- either (Left . ("generation failed: " ++) . show) Right
            (groundWith recipes (startGrounding r))
  Right (renderTurtle (prefixesOf g) (causalTriples dm g full pops))
