-- | __Isomorphism of labelled directed multigraphs__ (laws I1–I3 of
-- "Math.Isomorphism").
--
-- @
--   I1  a verdict of Isomorphic carries a bijection that preserves labels and edges
--   I2  renaming the nodes of a graph gives an isomorphic graph
--   I3  changing a label, an endpoint or a multiplicity does not
--   I4  refinement alone cannot tell a 6-cycle from two 3-cycles; the search does
--   I5  a difference names the colour classes the graphs fill differently
-- @
module Test.Math.IsomorphismSpec (tests) where

import Data.List (sort)
import qualified Data.Map.Strict as Map

import Math.Isomorphism
import Test.Harness

graph :: [(String, Char)] -> [(String, String, Char)] -> LGraph Char Char
graph ns es = LGraph (Map.fromList ns) es

-- | A directed cycle of the given nodes.
cycleOf :: [String] -> [(String, String, Char)]
cycleOf ns = zip3 ns (drop 1 ns ++ take 1 ns) (repeat 'e')

preserves :: LGraph Char Char -> LGraph Char Char -> Map.Map String String -> Bool
preserves a b m =
  and [ lgNodes a Map.! v == lgNodes b Map.! w | (v, w) <- Map.toList m ]
  && Map.size m == Map.size (lgNodes a)
  && sort [ (m Map.! s, m Map.! t, l) | (s, t, l) <- lgEdges a ] == sort (lgEdges b)

tests :: [Test]
tests =
  [ ( "I1/I2 a renaming is isomorphic, and the bijection preserves everything", do
        let a = graph [("a",'x'),("b",'y'),("c",'y'),("d",'z')]
                      [("a","b",'p'),("a","c",'p'),("b","d",'q'),("c","d",'q')]
            b = graph [("w",'z'),("x",'y'),("y",'y'),("z",'x')]
                      [("z","y",'p'),("z","x",'p'),("y","w",'q'),("x","w",'q')]
        case isomorphism a b of
          Isomorphic m -> assertBool "the map preserves labels and edges" (preserves a b m)
          other        -> assertBool ("isomorphic, not " ++ show other) False
    )
  , ( "I3 a changed label, endpoint or multiplicity is not isomorphic", do
        let a  = graph [("a",'x'),("b",'y')] [("a","b",'p')]
            lab = graph [("a",'x'),("b",'z')] [("a","b",'p')]
            dir = graph [("a",'x'),("b",'y')] [("b","a",'p')]
            mul = graph [("a",'x'),("b",'y')] [("a","b",'p'),("a","b",'p')]
            elab = graph [("a",'x'),("b",'y')] [("a","b",'q')]
        mapM_ (\(what, g) -> assertBool what (notIso (isomorphism a g)))
          [("a node label", lab), ("an edge direction", dir), ("a multiplicity", mul), ("an edge label", elab)]
    )
  , ( "I4 a 6-cycle is not two 3-cycles, though refinement cannot say so", do
        let six = graph [ (show i, 'n') | i <- [1 .. 6 :: Int] ] (cycleOf (map show [1 .. 6 :: Int]))
            two = graph [ (show i, 'n') | i <- [1 .. 6 :: Int] ]
                        (cycleOf ["1","2","3"] ++ cycleOf ["4","5","6"])
        assertEqual "no bijection" NoBijection (isomorphism six two)
        case isomorphism six (six { lgNodes = Map.fromList [ (v ++ "'", l) | (v, l) <- Map.toList (lgNodes six) ]
                                  , lgEdges = [ (s ++ "'", t ++ "'", l) | (s, t, l) <- lgEdges six ] }) of
          Isomorphic m -> assertEqual "all six nodes mapped" 6 (Map.size m)
          other        -> assertBool ("a relabelled 6-cycle is isomorphic, not " ++ show other) False
    )
  , ( "I5 a difference names where the graphs differ", do
        let a = graph [("a",'x'),("b",'y'),("c",'y')] []
            b = graph [("a",'x'),("b",'y'),("c",'x')] []
        case isomorphism a b of
          Different ds -> assertBool "some class has unequal counts" (any (\d -> dLeft d /= dRight d) ds)
          other        -> assertBool ("different, not " ++ show other) False
    )
  ]
  where
    notIso (Isomorphic _) = False
    notIso _              = True
