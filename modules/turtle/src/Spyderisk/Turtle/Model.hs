{-# LANGUAGE DataKinds #-}

-- | __A tangible or structural model, read from Turtle__, against a domain
-- model.
--
-- A model file states a class of assets by being a subclass of a domain type,
-- and a relation between two classes by a class that is a subclass of a
-- relation type and says what it links:
--
-- @
--   test1:Office      rdfs:subClassOf spaces:PrivateSpace ; score:cardinality score:Singleton .
--   test1:Vestibule-Office-to-Office
--                     rdfs:subClassOf spaces:to, spaces:with ;
--                     score:links_from test1:Vestibule-Office ;
--                     score:links_to   test1:Office .
-- @
--
-- A class is a node typed by its __most specific__ structural domain type
-- among those it is a subclass of; a relation class is a node of its relation
-- type with two edges, from the class it links from ('Spyderisk.Model.Core.assetRelationSrcEdge')
-- and to the one it links to ('Spyderisk.Model.Core.assetRelationTrgEdge'), typed to the relation type's
-- arrows of those kinds. A type is named by its prefixed name, @spaces:Space@,
-- by the prefixes the file declares; so is a class.
--
-- A class whose superclasses are no structural type of the domain is not read:
-- a property class (a trustworthiness attribute, a behaviour, a control) is a
-- causal entity, so a file that carries some is read at this level without
-- them. They are counted, and returned.
module Spyderisk.Turtle.Model
  ( TangibleReading(..)
  , readTangible
  ) where

import Control.Monad (foldM)
import Data.List (nub, sort)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import qualified Data.Set as Set

import Math.Preorder (leq)
import Math.Quiver (addArrow, addObject, emptyQuiver)
import Math.TypedGraph
       ( EdgeId(..), NodeId(..), PlainMap, QuiverHom(..), fromList
       , qArrows, qObjects, tgBase, tgPreorder )
import Spyderisk.Exchange.Syntax (Defect(..))
import Spyderisk.Model.Core (assetRelationSrcEdge, assetRelationTrgEdge, assetRelationTypeNode)
import Spyderisk.Model.Domain
       (DomainModel(..), domainEdgeType, domainNodeType)
import Spyderisk.Model.Sort (Eid(..), Nid(..))
import Spyderisk.Model.System (TangibleModel, mkTangibleModel)
import Spyderisk.Turtle.Causal (Cardinality(..))
import Spyderisk.Turtle.Graph

-- | A model read from a file.
data TangibleReading = TangibleReading
  { trModel       :: TangibleModel
  , trPopulations :: Map String Cardinality
    -- ^ By class (prefixed name), for each that declares a cardinality.
  , trSkipped     :: [String]
    -- ^ The classes that were not read, by prefixed name, because none of their
    -- superclasses is a structural type of the domain.
  }

rdfsSubClassOf, score :: String
rdfsSubClassOf = "http://www.w3.org/2000/01/rdf-schema#subClassOf"
score = "http://ontology.spyderisk.org/ns/core#"

-- | Read a tangible (or structural) model.  \(O(n \log n)\).
readTangible :: DomainModel -> Graph -> Either [Defect] TangibleReading
readTangible dm g
  | not (null problems) = Left problems
  | otherwise = case built of
      Nothing -> Left [Defect 0 "" "the model is not typed over the domain's structural \
                                   \graph: an edge's endpoints contradict the domain"]
      Just tm -> Right TangibleReading
        { trModel = tm
        , trPopulations = Map.fromList
            [ (n, c) | (n, _) <- classes
            , Just c <- [cardinalityOf n] ]
        , trSkipped = sort skipped }
  where
    sg    = structuralGraph dm
    types = qObjects (tgBase sg)
    order = tgPreorder sg

    iriOf = Map.fromList [ (curie g i, i) | Iri i <- map fst (pairsOf g rdfsSubClassOf) ]

    subjects = nub [ i | (Iri i, Iri _) <- pairsOf g rdfsSubClassOf ]

    parentsOf i = [ NodeId (curie g p) | p <- iris (objectsOf g i rdfsSubClassOf) ]

    -- most specific structural types among a class's parents
    typeOf i =
      let cands = [ t | t <- nub (parentsOf i), Set.member t types ]
          minimal = [ t | t <- cands, not (any (\u -> u /= t && leq order u t) cands) ]
      in (cands, minimal)

    (classes, skipped, ambiguous) =
      foldr step ([], [], []) subjects
      where
        step i (cs, sk, am) = case typeOf i of
          ([], _)  -> (cs, curie g i : sk, am)
          (_, [t]) -> ((curie g i, t) : cs, sk, am)
          (_, ts)  -> (cs, sk, (curie g i, ts) : am)

    classType = Map.fromList classes
    isRelation t = Nid (lhObjOf t) == assetRelationTypeNode
    lhObjOf (NodeId t) = let Nid (NodeId k) = domainNodeType sg (Nid (NodeId t)) in NodeId k

    cardinalityOf n = do
      i <- Map.lookup n iriOf
      let cs = objectsOf g i (score ++ "cardinality")
      if Set.member (Iri (score ++ "NonSingleton")) cs then Just NonSingleton
      else if Set.member (Iri (score ++ "Singleton")) cs then Just Singleton
      else Nothing

    arrowOf t kindE = case [ a | (a, (s, _)) <- Map.toList (qArrows (tgBase sg)), s == t
                               , domainEdgeType sg (Eid a) == kindE ] of
      (a : _) -> Just a
      []      -> Nothing

    links name pred_ =
      [ (name, curie g l) | Just i <- [Map.lookup name iriOf], l <- iris (objectsOf g i (score ++ pred_)) ]

    relEdges =
      [ (EdgeId (n ++ suffix), NodeId n, NodeId tgt, a)
      | (n, t) <- classes, isRelation t
      , (suffix, p, kindE) <- [("-src", "links_from", assetRelationSrcEdge), ("-tgt", "links_to", assetRelationTrgEdge)]
      , (_, tgt) <- links n p
      , Just a <- [arrowOf t kindE] ]

    problems = concat
      [ [ Defect 0 "" ("the class " ++ n ++ " has several structural types, none below the rest: "
                         ++ unwords [ t | NodeId t <- ts ]) | (n, ts) <- ambiguous ]
      , [ Defect 0 "" ("the relation class " ++ n ++ " has no " ++ w ++ ": it must say what it links")
        | (n, t) <- classes, isRelation t
        , (w, p) <- [("links_from", "links_from"), ("links_to", "links_to")]
        , null (links n p) ]
      , [ Defect 0 "" ("the relation class " ++ n ++ " links to " ++ x
                         ++ ", which is not a class of this model")
        | (n, t) <- classes, isRelation t
        , p <- ["links_from", "links_to"], (_, x) <- links n p
        , not (Map.member x classType) ]
      , [ Defect 0 "" ("the relation type " ++ unNode t ++ " has no arrow of the kind needed for "
                         ++ n)
        | (n, t) <- classes, isRelation t
        , kindE <- [assetRelationSrcEdge, assetRelationTrgEdge]
        , Nothing <- [arrowOf t kindE] ]
      ]

    unNode (NodeId s) = s

    built = do
      q0 <- foldM (\q (n, _) -> addObject (NodeId n) q) emptyQuiver classes
      q1 <- foldM (\q (e, s, t, _) -> addArrow e s t q) q0 relEdges
      let h = QuiverHom
            { qhSrc    = q1
            , qhTrg    = tgBase (domainGraph dm)
            , qhObjMap = fromList [ (NodeId n, t) | (n, t) <- classes ] :: PlainMap NodeId NodeId
            , qhArrMap = fromList [ (e, a) | (e, _, _, a) <- relEdges ] :: PlainMap EdgeId EdgeId
            }
      mkTangibleModel dm h

