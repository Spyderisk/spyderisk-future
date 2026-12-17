-- | __Two models in Turtle, compared as models.__
--
-- Both files are read at the same level, turned into labelled graphs
-- ("Spyderisk.Model.Compare"), and compared by isomorphism
-- ("Math.Isomorphism"). The text of a file is never compared: triple order,
-- prefix lines and the names of generated classes carry no meaning.
--
-- [structural] each file read by 'Spyderisk.Turtle.Model.readTangible' against a
--   domain model; a class that is no structural type of the domain is not read,
--   which is what lets a structural model written by the SPARQL pipeline, with its
--   generated property classes, be compared with one that has none
-- [causal] each file read by 'Spyderisk.Turtle.Causal.readCausal' with the
--   domain model's Turtle; a class is labelled by its type and its cardinality
--
-- Checked in "Test.Turtle.CompareSpec".
module Spyderisk.Turtle.Compare
  ( Level(..)
  , compareStructural
  , compareCausal
  , describe
  ) where

import qualified Data.Map.Strict as Map

import Math.Isomorphism
import Spyderisk.Exchange.Model (buildExchange, ExchangeModel(..))
import Spyderisk.Exchange.Syntax (Defect)
import Spyderisk.Model.Compare (modelGraph, modelGraphWith)
import Spyderisk.Model.Domain (DomainModel)
import Spyderisk.Turtle.Causal (CausalReading(..), readCausal)
import Spyderisk.Turtle.Graph (Graph)
import Spyderisk.Turtle.Model (TangibleReading(..), readTangible)

-- | Which level two files are compared at.
data Level = Structural | Causal deriving (Eq, Show)

-- | Compare two tangible or structural models, read against a domain.
compareStructural :: DomainModel -> Graph -> Graph -> Either [Defect] Verdict
compareStructural dm a b = do
  ra <- readTangible dm a
  rb <- readTangible dm b
  pure (isomorphism (modelGraph (trModel ra)) (modelGraph (trModel rb)))

-- | Compare two causal models, read with the domain model's Turtle.
compareCausal :: Graph -> Graph -> Graph -> Either [Defect] Verdict
compareCausal domain a b = do
  ma <- load a
  mb <- load b
  pure (isomorphism ma mb)
  where
    -- a class is labelled by its type and its cardinality, where it has one
    load g = do
      r <- readCausal domain g
      ex <- buildExchange Nothing (crDeclarations r)
      pure (modelGraphWith (card (crPopulations r)) (exCausal ex))
    card pops n = maybe "" (\c -> "|" ++ show c) (Map.lookup n pops)

-- | A verdict as lines of text; the first line says which.
describe :: String -> String -> Verdict -> [String]
describe l r v = case v of
  Isomorphic m -> ["the same model: " ++ show (Map.size m) ++ " classes match"]
  NoBijection  -> ["not the same model: refinement cannot tell them apart and no bijection exists"]
  Different ds -> "not the same model:" :
    [ "  " ++ show (dLeft d) ++ " in " ++ l ++ " and " ++ show (dRight d) ++ " in " ++ r
      ++ " of a kind of class (" ++ unwords (dLabels d) ++ "); e.g. "
      ++ unwords (dLeftEx d) ++ " | " ++ unwords (dRightEx d)
    | d <- ds ]

