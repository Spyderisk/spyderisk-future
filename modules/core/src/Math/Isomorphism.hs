-- | __Isomorphism of labelled directed multigraphs.__
--
-- Two graphs are isomorphic when a bijection of their nodes, and of their
-- edges, preserves every label and every incidence. A typed graph is such a
-- graph with its type as the label, so this is also the question
-- "are these two typed graphs the same up to renaming", which is the one a
-- name-independent comparison of two models asks.
--
-- == The algorithm
--
-- Colour refinement, then search. Every node starts with its label's rank; each
-- round replaces a node's colour with the rank of (colour, sorted labelled
-- colours of its out-edges, sorted labelled colours of its in-edges), ranked
-- over both graphs together so the colours are comparable. When a round adds no
-- colour the colouring is stable. If the two graphs' colour histograms then
-- differ, they are not isomorphic, and the classes that differ are the report.
-- If they agree, any class with more than one node is broken by trying each
-- candidate in the other graph for the first node of this one, giving the pair
-- a colour of its own and refining again; a candidate is accepted when the
-- search under it ends in a discrete colouring whose induced map is checked
-- against every edge.
--
-- Refinement alone is /sound for rejection/ and not complete for acceptance
-- (a directed 6-cycle and two directed 3-cycles refine identically), which is
-- why the search is there and why a bijection is always verified before it is
-- returned (law I1).
--
-- \(O(r\,(n+m)\log(n+m))\) for \(r\) refinement rounds, \(r \le n\); and the
-- search multiplies that by the product of the sizes of the classes it must
-- break, which is one for the models here: their nodes are told apart by
-- their types and neighbourhoods, and the nodes left in a class are
-- interchangeable.
--
-- Checked in "Test.Math.IsomorphismSpec".
--
-- [I1 a verdict of 'Isomorphic' carries a bijection that preserves labels and edges]
-- [I2 a relabelling of the names is isomorphic to the original]
-- [I3 changing one label, one endpoint or one multiplicity is not]
module Math.Isomorphism
  ( LGraph(..)
  , Verdict(..)
  , Difference(..)
  , isomorphism
  ) where

import Data.List (sort)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Maybe (listToMaybe)

-- | A graph: named nodes with labels, and edges as (source, target, label).
-- Parallel edges are allowed and count.
data LGraph n e = LGraph
  { lgNodes :: Map String n
  , lgEdges :: [(String, String, e)]
  } deriving (Eq, Show)

-- | A colour class the two graphs fill differently.
data Difference = Difference
  { dLeft     :: Int       -- ^ how many nodes of the left graph are in it
  , dRight    :: Int
  , dLeftEx   :: [String]  -- ^ some of them, by name
  , dRightEx  :: [String]
  , dLabels   :: [String]  -- ^ the labels of those examples, shown, without repeats
  } deriving (Eq, Show)

data Verdict
  = Isomorphic (Map String String)
    -- ^ a node bijection, left to right, that preserves labels and edges
  | Different [Difference]
    -- ^ refinement told the graphs apart; the classes that differ
  | NoBijection
    -- ^ refinement could not, and the search found no bijection
  deriving (Eq, Show)

type Colouring = Map String Int

-- | Decide whether two graphs are isomorphic.
isomorphism :: (Ord n, Ord e, Show n) => LGraph n e -> LGraph n e -> Verdict
isomorphism a b
  | Map.size (lgNodes a) /= Map.size (lgNodes b) || length (lgEdges a) /= length (lgEdges b) =
      Different (histogramDiff (initial a labelRank) (initial b labelRank))
  | histA /= histB = Different (histogramDiff ca cb)
  | otherwise = maybe NoBijection Isomorphic (search ca cb)
  where
    labelRank = Map.fromList (zip (sort (Map.elems (lgNodes a) ++ Map.elems (lgNodes b)) `dedupe` ()) [0 ..])
    (ca, cb) = stable a b (initial a labelRank) (initial b labelRank)
    histA = histogram ca
    histB = histogram cb

    search colA colB =
      let (sa, sb) = stable a b colA colB
      in if histogram sa /= histogram sb then Nothing else
           case smallestClass sa of
             Nothing -> verified sa sb
             Just (c, aNode) ->
               listToMaybe
                 [ m | bNode <- [ v | (v, k) <- Map.toList sb, k == c ]
                     , let fresh = 1 + maximum (Map.elems sa ++ Map.elems sb)
                     , Just m <- [search (Map.insert aNode fresh sa) (Map.insert bNode fresh sb)] ]

    -- A discrete colouring defines a map; it is accepted only if it preserves edges.
    verified sa sb =
      let byColour = Map.fromList [ (k, v) | (v, k) <- Map.toList sb ]
          m = Map.fromList [ (v, byColour Map.! k) | (v, k) <- Map.toList sa ]
          mapped = sort [ (m Map.! s, m Map.! t, l) | (s, t, l) <- lgEdges a ]
          there = sort (lgEdges b)
          labelsOk = and [ lgNodes a Map.! v == lgNodes b Map.! w | (v, w) <- Map.toList m ]
      in if Map.size m == Map.size (lgNodes a) && labelsOk && mapped == there then Just m else Nothing

    smallestClass col =
      let classes = Map.fromListWith (++) [ (k, [v]) | (v, k) <- Map.toList col ]
          big = [ (length vs, k, minimum vs) | (k, vs) <- Map.toList classes, length vs > 1 ]
      in case sort big of
           ((_, k, v) : _) -> Just (k, v)
           []              -> Nothing

    initial g rank = Map.map (rank Map.!) (lgNodes g)

    histogram col = Map.toList (Map.fromListWith (+) [ (k, 1 :: Int) | k <- Map.elems col ])

    histogramDiff colA colB =
      let classes col = Map.fromListWith (++) [ (k, [v]) | (v, k) <- Map.toList col ]
          ka = classes colA
          kb = classes colB
          labelOf v = show (Map.findWithDefault (lgNodes b Map.! v) v (lgNodes a))
      in [ Difference (length xs) (length ys) (take 3 (sort xs)) (take 3 (sort ys))
             (dedupe (sort [ labelOf v | v <- take 3 (sort xs) ] ++ sort [ show (lgNodes b Map.! v) | v <- take 3 (sort ys) ]) ())
         | k <- Map.keys (Map.union (Map.map (const ()) ka) (Map.map (const ()) kb))
         , let xs = Map.findWithDefault [] k ka
         , let ys = Map.findWithDefault [] k kb
         , length xs /= length ys ]

    dedupe xs () = Map.keys (Map.fromList [ (x, ()) | x <- xs ])

-- Refine both colourings together until neither gains a colour.
stable
  :: (Ord n, Ord e)
  => LGraph n e -> LGraph n e -> Colouring -> Colouring -> (Colouring, Colouring)
stable a b = go
  where
    outA = adjacency (\(s, t, l) -> (s, (l, t))) (lgEdges a)
    inA  = adjacency (\(s, t, l) -> (t, (l, s))) (lgEdges a)
    outB = adjacency (\(s, t, l) -> (s, (l, t))) (lgEdges b)
    inB  = adjacency (\(s, t, l) -> (t, (l, s))) (lgEdges b)

    go colA colB =
      let sigsA = Map.mapWithKey (sig outA inA colA) colA
          sigsB = Map.mapWithKey (sig outB inB colB) colB
          rank = Map.fromList (zip (dedupeSorted (sort (Map.elems sigsA ++ Map.elems sigsB))) [0 :: Int ..])
          colA' = Map.map (rank Map.!) sigsA
          colB' = Map.map (rank Map.!) sigsB
      in if count colA colB == count colA' colB' then (colA, colB) else go colA' colB'

    count x y = Map.size (Map.fromList [ (k, ()) | k <- Map.elems x ++ Map.elems y ])

    sig out inn col v k =
      ( k
      , sort [ (l, col Map.! t) | (l, t) <- Map.findWithDefault [] v out ]
      , sort [ (l, col Map.! s) | (l, s) <- Map.findWithDefault [] v inn ] )

    dedupeSorted [] = []
    dedupeSorted (x : xs) = x : dedupeSorted (dropWhile (== x) xs)

adjacency :: Ord k => (a -> (k, v)) -> [a] -> Map k [v]
adjacency f xs = Map.fromListWith (++) [ (k, [v]) | x <- xs, let (k, v) = f x ]

