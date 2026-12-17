{-# LANGUAGE DataKinds #-}

-- | __A model as a labelled graph__, for comparing two models that were made
-- apart.
--
-- A model is typed over a domain, and the domains of two models made by two
-- engines name their relations differently. What does not depend on that is
-- each class's __type__ and each edge's __core kind__, so that is the label:
-- a class is labelled by the name of its type with any prefix dropped
-- (@spaces:S.F.S.1@ and @S.F.S.1@ are the same type), and an edge by the core
-- kind of its relation.
--
-- 'Math.Isomorphism.isomorphism' of two such graphs is then "the same model up
-- to renaming of its classes and edges": the same classes of the same types,
-- joined by the same kinds of edge. It does not look at populations or
-- arities.
--
-- Checked in "Test.Spyderisk.ModelCompareSpec".
module Spyderisk.Model.Compare
  ( modelGraph
  , modelGraphWith
  , typeName
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.Isomorphism (LGraph(..))
import Math.TypedGraph
       ( EdgeId(..), FiberedTypedGraph, IsTypedGraph, NodeId(..), PlainMap, TypedGraph
       , qArrows, qObjects, tgBase, tgTypeGraph )
import Spyderisk.Model.Domain (domainEdgeType)
import Spyderisk.Model.Sort (Eid(..), Nid(..))
import Spyderisk.Model.System (systemEdgeType, systemNodeType)

-- | A type's name without its prefix: everything after the first colon.
typeName :: String -> String
typeName s = case break (== ':') s of
  (_, ':' : rest) -> rest
  _               -> s

-- | The model as a graph of types and kinds.
modelGraph :: IsTypedGraph t => FiberedTypedGraph (TypedGraph PlainMap t) -> LGraph String String
modelGraph = modelGraphWith (const "")

-- | As 'modelGraph', with something more said of each class: the function
-- maps a class's name to text appended to its label. A population, say, so that
-- two models that differ only in how many instances a class stands for are
-- told apart.
modelGraphWith :: IsTypedGraph t => (String -> String) -> FiberedTypedGraph (TypedGraph PlainMap t) -> LGraph String String
modelGraphWith extra m = LGraph
  { lgNodes = Map.fromList
      [ (n, typeName ty ++ extra n)
      | NodeId n <- Set.toList (qObjects b)
      , let Nid (NodeId ty) = systemNodeType m (Nid (NodeId n)) ]
  , lgEdges =
      [ (s, t, k)
      | (EdgeId e, (NodeId s, NodeId t)) <- Map.toList (qArrows b)
      , let Eid a = systemEdgeType m (Eid (EdgeId e))
            Eid (EdgeId k) = domainEdgeType (tgTypeGraph m) (Eid a) ]
  }
  where b = tgBase m
