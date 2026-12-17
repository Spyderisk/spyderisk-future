-- | __Structural models, parametric in size__ — the generation layer's
-- counterpart to "Test.Infer.Shapes".
--
-- Those shapes vary the network; these vary the /model the rules run
-- on/, so that the cost of matching, amalgamation and application conditions
-- can be watched as a curve. Each isolates one thing:
--
-- @
--   corridor n     1 public space, n private rooms off it    FOLD WIDTH
--   chainOfRooms n n rooms in a line                          HOST SIZE
--   grid r c       r*c rooms, each joined to its neighbours    DEGREE
-- @
--
-- @corridor@ is the one that stresses the fold: @S.D.nBPS.0@ gathers every
-- boundary of a space onto one threat, so the corridor's own threat folds all
-- @n@ of them, while @E.D.BnS.0@ gives each of the @n@ boundaries a threat
-- folding its two spaces. @chainOfRooms@ grows the host with the fold width
-- held at 2. @grid@ raises both at once, and is the control.
--
-- Every room is a @PrivateSpace@ and every door an @Entrance@, so the
-- @from@/@to@ arrow subtyping is exercised throughout: the rules ask for
-- @with@ and the model never provides one except at the street.
module Test.Spyderisk.Shapes
  ( corridor
  , chainOfRooms
  , grid
  , modelSize
    -- * The builder underneath
  , Doorway
  , build
  ) where

import Control.Monad (foldM)
import Data.Maybe (fromJust)
import qualified Data.Set as Set

import Math.Quiver (emptyQuiver, addObject, addArrow)
import Math.TypedGraph
import Spyderisk.Model.Domain (domainGraph)
import Spyderisk.Model.System (TangibleModel, mkTangibleModel)
import Test.Spyderisk.Spaces.Domain

-- | One space, one door, one neighbouring space: the unit every shape is
-- built from.  @(door, outside, inside)@ becomes an Entrance @from@ the
-- outside space and @to@ the inside one.
type Doorway = (String, String, String)

-- | Assemble a tangible model from named private spaces plus one public
-- street, and a list of doorways between them.
--
-- __Every node's identity is its name__, so two calls listing the same
-- doorways in different orders build the same model with a different
-- /insertion/ order — which is what
-- @amalgamation\/THE-FOLD-IS-SYMMETRIC-IN-ITS-NON-UNIQUE-ROLE@ varies.
build :: [String] -> [Doorway] -> TangibleModel
build rooms doors = fromJust $ do
  q0 <- foldM (flip addObject) emptyQuiver (map NodeId allNodes)
  q1 <- foldM (\q (e, s, t) -> addArrow (EdgeId e) (NodeId s) (NodeId t) q) q0 allEdges
  let h = QuiverHom
            { qhSrc    = q1
            , qhTrg    = tgBase (domainGraph spacesDomain)
            , qhObjMap = fromList [ (NodeId n, ty) | (n, ty) <- nodeTypes ] :: PlainMap NodeId NodeId
            , qhArrMap = fromList [ (EdgeId e, ty) | (e, _, _, ty) <- edgeTypes ] :: PlainMap EdgeId EdgeId
            }
  mkTangibleModel spacesDomain h
  where
    spaces    = Set.toList (Set.fromList (rooms ++ concat [ [o, i] | (_, o, i) <- doors ]))
    relFrom d = d ++ ":from"
    relTo   d = d ++ ":to"

    nodeTypes =
      [ (s, if s == "Street" then publicSpaceNode else privateSpaceNode) | s <- spaces ]
      ++ [ (d, entranceNode) | (d, _, _) <- doors ]
      ++ concat [ [(relFrom d, fromRelTypeNode), (relTo d, toRelTypeNode)]
                | (d, _, _) <- doors ]

    edgeTypes = concat
      [ [ (relFrom d ++ ":src", relFrom d, d, e_from_src)
        , (relFrom d ++ ":tgt", relFrom d, o, e_from_tgt)
        , (relTo   d ++ ":src", relTo   d, d, e_to_src)
        , (relTo   d ++ ":tgt", relTo   d, i, e_to_tgt) ]
      | (d, o, i) <- doors ]

    allNodes = map fst nodeTypes
    allEdges = [ (e, s, t) | (e, s, t, _) <- edgeTypes ]

-- | @n@ private rooms opening onto one public street.
--
-- The street's own \"no way out\" threat folds all @n@ doors, so this is the
-- shape whose __fold width__ grows.
corridor :: Int -> TangibleModel
corridor n = build ("Street" : rooms)
                   [ ("D" ++ show i, "Street", "R" ++ show i) | i <- [1 .. m] ]
  where
    m     = max 1 n
    rooms = [ "R" ++ show i | i <- [1 .. m] ]

-- | @n@ rooms in a line, the first opening onto the street.
--
-- Fold width stays at 2 (a room has a door in and a door out), so growth here
-- is __host size__ and nothing else.
chainOfRooms :: Int -> TangibleModel
chainOfRooms n = build ("Street" : rooms) doors
  where
    m     = max 1 n
    rooms = [ "R" ++ show i | i <- [1 .. m] ]
    doors = ("D0", "Street", "R1")
              : [ ("D" ++ show i, "R" ++ show i, "R" ++ show (i + 1))
                | i <- [1 .. m - 1] ]

-- | An @r@-by-@c@ grid of rooms, each joined to its right and lower
-- neighbour.  Both host size and fold width grow; the control.
grid :: Int -> Int -> TangibleModel
grid r c = build ("Street" : [ room i j | i <- [1 .. rs], j <- [1 .. cs] ]) doors
  where
    rs = max 1 r
    cs = max 1 c
    room i j = "R" ++ show i ++ "_" ++ show j
    doors =
      ("D0", "Street", room 1 1)
        : [ ("H" ++ show i ++ "_" ++ show j, room i j, room i (j + 1))
          | i <- [1 .. rs], j <- [1 .. cs - 1] ]
        ++ [ ("V" ++ show i ++ "_" ++ show j, room i j, room (i + 1) j)
           | i <- [1 .. rs - 1], j <- [1 .. cs] ]

-- | How many nodes a tangible model has — for labelling a row.
modelSize :: TangibleModel -> Int
modelSize m = Set.size (qObjects (tgBase m))
