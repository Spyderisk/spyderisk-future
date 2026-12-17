-- | __Cycles, by unrolling.__  The route "Spyderisk.Infer.Solver.Solve" uses,
-- and the one that needs no algebra at all.
--
-- == The semantics this implements
--
-- A Spyderisk edge is a /possible/ cause.  An actual causal chain never uses
-- the same event twice: @A → B@ and @B → A@ together say that either direction
-- may occur, __not__ that @A → B → A@ is a way for @A@ to happen.  So a
-- derivation is a chain in which no node repeats along a branch — repeats
-- /across/ branches are fine, and are exactly the diamond.
--
-- For a monotone system these are the same thing:
--
-- @
--   X is derivable by a repetition-free chain
--   X is derivable by a well-founded derivation
--   X holds in the LEAST FIXPOINT
-- @
--
-- This is what "Test.Oracle" has always assumed — every endogenous node a
-- deterministic function of its parents, all randomness in the exogenous
-- priors — so it is the semantics we have been /measuring against/ all along.
--
-- == The construction
--
-- The rule bounds its own cost.  A repetition-free chain inside a component
-- cannot be longer than the component, so replacing the component by finitely
-- many layered copies loses nothing:
--
-- @
--   level k of a member reads level k-1 for its feedback parents
--                        and level k   for its other in-component parents
--   level 1's feedback parents are constants pinned to "does not fire"
--   everything outside the component is read unchanged
-- @
--
-- Removing the feedback set leaves the component acyclic, so a whole level
-- settles in one sweep and the levels form a chain — the result is a __DAG__.
-- The existing junction tree then solves it exactly, in __any__ semiring, with
-- correlations intact.
--
-- __That is the point.__  No 'Math.Lattice', no idempotence,
-- no order, and no new algebra: this is a graph transformation, sitting in
-- the same slot as "Math.LocalComputation.Algorithm.Condense".  It therefore
-- works for probability, for count frames, and for carriers that have no
-- fixpoint theory at all.
--
-- == Depth
--
-- @|fvs| + 1@ sweeps suffice for a monotone system: with the feedback set
-- clamped the rest settles in one sweep, and each sweep either turns on one
-- more feedback node or has converged.  On the reference model that is 2, 2,
-- 2, 4, 2 for the five components.
--
-- == Precondition
--
-- __Monotone cycles only.__  A negative-polarity edge inside a component
-- destroys the equivalence above: the least fixpoint may not exist or may not
-- be unique, and "repetition-free chain" and "derivable" come apart.
-- 'unrollable' checks it, and 'unroll' refuses rather than answering quietly.
-- On the reference model there are __eleven__ negative edges and none of them
-- is inside a cycle, which is why this route is available there where the
-- fixpoint one is not; "Spyderisk.Infer.Solver.Polarity" is the guard for both.
module Spyderisk.Infer.Solver.Unroll
  ( unroll
  , unrollDepths
  , unrollable
  ) where

import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map

import Math.Graph (emptyGraph, addNode, addEdge)
import Math.LocalComputation.Algorithm.Condense
import Math.ValuationAlgebra (domElems)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API.Gate
  (Polarity(..), esPolarity, edgePops, edgeSpecs)
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics (ClassId)

-- ---------------------------------------------------------------------------
-- The precondition

-- | The classes inside a cycle whose gate has a negative-polarity edge from
-- another member of the same cycle.  Empty means the model is unrollable.
--
-- Only edges /inside/ a component matter.  A negative edge entering a cycle
-- from outside is an ordinary input and breaks nothing.
unrollable :: Network val pop -> [ClassId]
unrollable net =
  [ a
  | CyclicComp ms <- condense (allClasses net) (parentsOf net)
  , a <- domElems ms
  , Gated g <- [specOf net a]
  , or [ p `elem` ms && esPolarity e == Negative
       | (p, e) <- zip (parentsOf net a) (edgeSpecs g) ]
  ]

-- ---------------------------------------------------------------------------
-- The plan

-- | How many levels each class gets: one for anything outside a cycle,
-- @|fvs| + 1@ for a member of one.
unrollDepths :: Network val pop -> Map ClassId Int
unrollDepths net = Map.fromList
  [ (a, d)
  | c <- condense (allClasses net) (parentsOf net)
  , let ms = membersOf c
  , let d  = case c of
               AcyclicComp _ -> 1
               CyclicComp _  ->
                 1 + length (feedbackVertexSet ms (inComponent ms))
  , a <- domElems ms ]
  where
    inComponent ms v = [ p | p <- parentsOf net v, p `elem` ms ]

-- ---------------------------------------------------------------------------
-- The transformation

-- | Replace every cyclic component by its unrolling.
--
-- Returns the acyclic network and, for each original class, the copy that
-- carries its answer — its __top level__.  A class outside every cycle maps to
-- its own single copy.
--
-- The first argument is the value meaning \"does not fire\", used to pin the
-- constants that stand in for a feedback parent below level 1.  It is the same
-- notion 'Spyderisk.Infer.Solver.Solve.kleeneAll' takes, and for the same
-- reason: the floor of an ascent is a modelling fact, not an algebraic one.
unroll :: val -> Network val pop -> (Network val pop, Map ClassId ClassId)
unroll floorVal net
  | (bad : _) <- unrollable net = error $
      "Spyderisk.Infer.Solver.Unroll.unroll: class " ++ show bad
        ++ " has a negative-polarity edge from inside its own cycle.  Only \
           \monotone cycles have a least fixpoint to unroll to; see the \
           \module header."
  | otherwise = (mkNetwork topo specs, tops)
  where
    classes = allClasses net
    depths  = unrollDepths net
    depthOf a = Map.findWithDefault 1 a depths

    comps   = condense (allClasses net) (parentsOf net)
    compIx  = Map.fromList
                [ (a, i)
                | (i, c) <- zip [0 :: Int ..] comps, a <- domElems (membersOf c) ]
    sameComp a p = Map.lookup a compIx == Map.lookup p compIx

    feedback = Map.fromList
      [ (a, True)
      | CyclicComp ms <- comps
      , a <- domElems (feedbackVertexSet ms
               (\v -> [ p | p <- parentsOf net v, p `elem` ms ])) ]
    isFeedback a = Map.findWithDefault False a feedback

    -- 1. allocate one node per (class, level), in a fixed order
    (copies, topo1) = foldl' alloc (Map.empty, emptyGraph)
                        [ (a, k) | a <- classes, k <- [1 .. depthOf a] ]
    alloc (m, t) key = let (n, t') = addNode t in (Map.insert key n m, t')

    copyOf a k = Map.findWithDefault
      (error ("Spyderisk.Infer.Solver.Unroll: no copy of " ++ show a
                ++ " at level " ++ show k))
      (a, k) copies

    -- 2. wire each copy's parents, in the original order, allocating a pinned
    --    constant wherever a feedback parent would point below level 1
    (floorSpecs, topo) = foldl' wire ([], topo1)
      [ (a, k) | a <- classes, k <- [1 .. depthOf a] ]

    wire acc (a, k) = foldl' (edgeFor a k) acc (zip [0 :: Int ..] (parentsOf net a))

    edgeFor a k (fs, t) (slot, p)
      | not (sameComp a p) = (fs, connect (copyOf p (depthOf p)) child t)
      | isFeedback p, k <= 1 =
          let (fl, t') = addNode t
              pop      = popOfSlot a slot
          in  ((fl, pop) : fs, connect fl child t')
      | isFeedback p = (fs, connect (copyOf p (k - 1)) child t)
      | otherwise    = (fs, connect (copyOf p k) child t)
      where child = copyOf a k

    connect s d t = case addEdge s d t of
      Just (_, t') -> t'
      Nothing      -> error "Spyderisk.Infer.Solver.Unroll: duplicate edge"

    popOfSlot a slot = case specOf net a of
      Gated g -> edgePops g !! slot
      Input n _ -> n

    -- 3. every copy keeps its original spec; the pinned constants are inputs
    specs = [ (copyOf a k, specOf net a) | a <- classes, k <- [1 .. depthOf a] ]
              ++ [ (fl, Input pop floorVal) | (fl, pop) <- floorSpecs ]

    tops = Map.fromList [ (a, copyOf a (depthOf a)) | a <- classes ]
