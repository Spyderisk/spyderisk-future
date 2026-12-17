-- | __Negation: where it is, and how much of it can be removed.__
--
-- A causal edge is 'Spyderisk.Likelihood.API.Gate.Negative' when what contributes is the
-- parent /not/ holding — @triggeredBy@, and nothing else, produces one.  Six
-- of them are in the reference model.  They are what stands between it and the
-- fixpoint family:
--
-- @
--   Spyderisk.Infer.Solver.Unroll            no negative edge INSIDE a cycle
--   Spyderisk.Infer.Solver.Solve.kleeneWith  no negative edge ANYWHERE
--   Test.Oracle                              the same precondition
-- @
--
-- 'nonMonotone' is the check.
--
-- == The transformation
--
-- A negative edge from an /exogenous/ class is not an approximation to remove
-- but a change of variable.  A class of population @N@ at per-instance rate
-- @p@ holds a count @k ~ Binomial(N, p)@, and the edge reads @N − k@; that is
-- the count of a class at rate @1 − p@.  So inverting the prior and flipping
-- the edge to positive is __exact__, and needs only the graph and an
-- involution on values ('Spyderisk.Likelihood.Impl.Value.Ordinal.invert', or @(1 −)@).
--
-- == What blocks it
--
-- The step is exact because it __replaces__ the class rather than adding its
-- complement.  Two things block it, and both are reported:
--
-- [an endogenous parent] The complement of a gated class is not a prior to
--     invert but a whole dual model — @¬(A ∨ B) = ¬A ∧ ¬B@ — which is not
--     built here.
--
-- [a parent read both ways] If some other child reads the class positively,
--     replacing it by its complement breaks that child.  'mixedPolarity' is
--     the guard.
--
-- == What it costs the reader
--
-- A flipped class __is__ its own complement afterwards, so its own answer is
-- the involution of what it was.  Every other class's answer is unchanged.
-- 'negFlipped' names them so a caller can invert them back; nothing else in
-- the model needs to know.  Checked by
-- @polarity\/ELIMINATION-PRESERVES-EVERY-OTHER-ANSWER@.
module Spyderisk.Infer.Solver.Polarity
  ( -- * The guards
    negativeEdges
  , nonMonotone
  , mixedPolarity
    -- * Negation elimination
  , Negation(..)
  , eliminateNegation
  ) where

import Data.List (nub, sort)

import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics (ClassId)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.API.Gate
  ( EdgeSpec(..), Gate(..), GateBody(..), Polarity(..)
  , edgeSpecs, mkGate )

-- ---------------------------------------------------------------------------
-- The guards

-- | Every negative edge, as @(child, slot, parent)@.
--
-- The slot is the position in the child's gate, because a child may read one
-- parent through two edges and only one of them be negative.
-- \(O(n \cdot d \log n)\).
negativeEdges :: Network val pop -> [(ClassId, Int, ClassId)]
negativeEdges net =
  [ (a, i, p)
  | a <- allClasses net
  , Gated g <- [specOf net a]
  , (i, p, e) <- zip3 [0 ..] (parentsOf net a) (edgeSpecs g)
  , esPolarity e == Negative ]

-- | __The classes at which the model is not monotone__: those whose gate reads
-- some parent negatively.
--
-- A gate is monotone in each parent it reads positively and antitone in each
-- it reads negatively, so this is the whole of it: the model's step function
-- is monotone exactly when this is empty.
--
-- The precondition "Spyderisk.Infer.Solver.Solve.kleeneWith" and "Test.Oracle"
-- both state.  A property of the __model alone__, so a function and not a
-- class.
-- \(O(n \cdot d \log n)\).
nonMonotone :: Network val pop -> [ClassId]
nonMonotone net = sort (nub [ a | (a, _, _) <- negativeEdges net ])

-- | __The classes read with both polarities__, somewhere in the model.
--
-- Empty is the ordinary case and is what 'eliminateNegation' needs: a class
-- read only negatively can be replaced by its complement, and one read both
-- ways cannot.  A non-empty answer is not an error — the model is perfectly
-- meaningful — it is a statement that 'eliminateNegation' will leave those
-- alone.
-- \(O(n \cdot d \log n)\).
mixedPolarity :: Network val pop -> [ClassId]
mixedPolarity net = sort
  [ c | c <- allClasses net
      , let ps = [ esPolarity e | (_, p, e) <- readings, p == c ]
      , Positive `elem` ps, Negative `elem` ps ]
  where
    readings = [ (a, p, e)
               | a <- allClasses net
               , Gated g <- [specOf net a]
               , (p, e) <- zip (parentsOf net a) (edgeSpecs g) ]

-- ---------------------------------------------------------------------------
-- Negation elimination

-- | The result of 'eliminateNegation': the rewritten model, what it changed,
-- and what it could not.
data Negation val pop = Negation
  { negNetwork :: Network val pop
    -- ^ The model with every removable negation gone.  Same topology and the
    -- same class identifiers, so an answer map is comparable with the
    -- original's.
  , negFlipped :: [ClassId]
    -- ^ The exogenous classes whose prior was inverted.  __Their own answers
    -- are now the involution of what they were__; every other class's is
    -- unchanged.
  , negResidue :: [ClassId]
    -- ^ The parents of the negative edges that remain — endogenous ones, and
    -- ones read with both polarities.  Empty means the result is monotone.
  }

-- | __Negation elimination.__  Remove every negative edge whose parent is
-- exogenous and read negatively only, by inverting that class's prior.
--
-- Takes the involution on values as its first argument, which is the whole of
-- what the transformation needs beyond the graph.  It must satisfy
-- @inv . inv = id@ and mean the complement in the carrier's own reading —
-- @(1 −)@ for a rate, 'Spyderisk.Likelihood.Impl.Value.Ordinal.invert' for a level.  Nothing
-- checks that; it is the caller's statement of what negation means.
--
-- @
--   negResidue == []   ⟹   nonMonotone (negNetwork …) == []
-- @
--
-- so an empty residue is exactly the licence the fixpoint family wants.
-- \(O(n \cdot d \log n)\).
eliminateNegation :: (val -> val) -> Network val pop -> Negation val pop
eliminateNegation inv net = Negation
  { negNetwork = mkNetwork (netTopology net) [ (a, respec a) | a <- classes ]
  , negFlipped = flippable
  , negResidue = sort (nub [ p | (_, _, p) <- negativeEdges net
                               , p `notElem` flippable ])
  }
  where
    classes   = allClasses net
    mixed     = mixedPolarity net
    negated   = nub [ p | (_, _, p) <- negativeEdges net ]
    flippable = sort [ p | p <- negated
                         , isInput net p
                         , p `notElem` mixed ]

    respec a = case specOf net a of
      Input n v
        | a `elem` flippable -> Input n (inv v)
        | otherwise          -> Input n v
      Gated g -> Gated (repolarise (parentsOf net a) g)

    -- An edge from a flipped class now reads its complement, so it becomes
    -- positive.  Every other edge is untouched, including a negative one whose
    -- parent could not be flipped.
    repolarise ps g = case gateBody g of
      Combine comb _ -> mkGate (gateNodePop g) comb
        [ if p `elem` flippable then e { esPolarity = Positive } else e
        | (p, e) <- zip ps (edgeSpecs g) ]
