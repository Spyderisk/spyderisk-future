-- | A __frame__: a 'Domain' together with how many states each variable has,
-- and the assignment arithmetic that follows from it.
--
-- @
--   Domain   which variables a valuation is about        "Math.ValuationAlgebra"
--   Frame    that, plus what each of them ranges over    here
-- @
--
-- __This is a carrier's vocabulary, not the algebra's.__  V1--V5 never mention
-- frames: 'Math.ValuationAlgebra.ValuationAlgebra' is stated over domains, so
-- widening a variable from two states to many costs nothing structurally and
-- no algorithm in "Math.LocalComputation.Algorithm" notices.  Only a carrier
-- that materialises an entry per assignment —
-- "Math.LocalComputation.Carrier.Table" and everything built on it — knows the
-- sizes, and this module is what those carriers share.
--
-- Kept as an association list in 'Math.ValuationAlgebra.domain' order on the
-- keys, so that the domain is recoverable by projection and equality is
-- structural.  'normFrame' is the normaliser; every function here returns a
-- frame in that form and every carrier is required to as well.
--
-- __Remark.__ At the Spyderisk layer a variable's states are the counts of a
-- population, through 'Spyderisk.Likelihood.Impl.Carrier.frameSize'.
module Math.LocalComputation.Frame
  ( Frame
  , normFrame
  , frameVars
  , frameDomain
  , frameSizeOf
  , frameMeet
  , assignments
  , project
  , projector
  ) where

import Data.List (elemIndex)
import Data.Maybe (fromMaybe)

import Math.ValuationAlgebra (VarId, Domain, domain, domElems)

-- | A 'Domain' with each variable's number of states — the configuration space
-- a valuation is defined over.
--
-- __Invariant.__  Sorted by variable and duplicate-free, i.e. @map fst@ is in
-- 'Math.ValuationAlgebra.domain' normal form.  'normFrame' establishes it.
type Frame = [(VarId, Int)]

-- | Sort by variable, drop duplicates, and check that any duplicate agreed on
-- its size; a disagreement is an error.
--
-- \(O(n^2)\) in the number of variables, which is one clique's worth.
normFrame :: Frame -> Frame
normFrame cs =
  [ (x, sizeOf x) | x <- domElems (domain (map fst cs)) ]
  where
    sizeOf x = case [ n | (y, n) <- cs, y == x ] of
      (n : rest) | all (== n) rest -> n
                 | otherwise -> error $
                     "Math.LocalComputation.Frame.normFrame: variable " ++ show x
                       ++ " given two different frame sizes"
      [] -> error "Math.LocalComputation.Frame.normFrame: impossible"

-- | __The variables a frame covers, in frame order.__  \(O(n)\).
--
-- A list, and deliberately: this is the order the frame's cells are laid out
-- in, so entry \(i\) of an 'assignments' vector is the state of
-- @frameVars fr !! i@.  A caller wanting the /set/ of variables — to
-- intersect, to test containment — wants 'frameDomain' instead, and a caller
-- wanting a position wants this.
frameVars :: Frame -> [VarId]
frameVars = map fst

-- | The variables a frame covers, as a set.
--
-- \(O(n)\): 'frameVars' is already sorted and duplicate-free (the invariant
-- above), which 'Math.Set.fromList' recognises and builds from linearly
-- rather than by insertion.
frameDomain :: Frame -> Domain
frameDomain = domain . frameVars

-- | How many states a variable has.  Errors if the variable has no frame.
frameSizeOf :: Frame -> VarId -> Int
frameSizeOf fr x = fromMaybe
  (error ("Math.LocalComputation.Frame.frameSizeOf: no frame for " ++ show x))
  (lookup x fr)

-- | Restrict a frame to a sub-domain, preserving each variable's size.
frameMeet :: Frame -> Domain -> Frame
frameMeet fr xs = [ (x, n) | (x, n) <- fr, x `elem` xs ]

-- | Every assignment to a frame, in a fixed order: the last variable varies
-- fastest, and entry @i@ of each list is the state of the @i@th variable of the
-- frame.
--
-- \(\prod_v |\Omega_v|\) lists of length @length fr@, which is the size of the
-- table a carrier is about to build.
assignments :: Frame -> [[Int]]
assignments []            = [[]]
assignments ((_, n) : fr) = [ b : r | b <- [0 .. n - 1], r <- assignments fr ]

-- | Restrict an assignment over @from@ to the sub-domain @to@.
--
-- Variables of @to@ absent from @from@ are dropped rather than defaulted, so
-- the result is as long as @to \`'Math.ValuationAlgebra.domMeet'\` frameDomain from@.
project :: Frame -> Domain -> [Int] -> [Int]
project = projector

-- | The same restriction with the assignment left off, so that the positions
-- it reads are worked out once.
--
-- __A carrier projects the same two frames through each other once per cell__,
-- and which positions of @from@ the sub-domain occupies does not vary over the
-- cells.  Partially applying this hoists that out of the loop; 'project' is it
-- applied straight away, and the two are the same function.
--
-- __The target's positions are the sub-domain's ascending order__, which is
-- 'frameMeet' 's order: it filters a frame and a frame is sorted, so the two
-- agree and a projected assignment indexes the projected frame.
--
-- \(O(|from| \cdot |to|)\) once, then \(O(|from| \cdot |to|)\) per
-- assignment with nothing allocated but the result.
projector :: Frame -> Domain -> [Int] -> [Int]
projector from to = \c -> [ c !! i | i <- is ]
  where
    xs = frameVars from
    is = [ i | x <- domElems to, Just i <- [elemIndex x xs] ]
