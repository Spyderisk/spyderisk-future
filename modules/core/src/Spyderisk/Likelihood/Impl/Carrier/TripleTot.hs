{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE UndecidableInstances #-}

-- | __The propagated triple, on a total carrier.__
--
-- @
--   TripleTot v  =  PerClass (Triple v)
-- @
--
-- "Spyderisk.Likelihood.Impl.Carrier.PerClass" is the bookkeeping — one value
-- per class, gates held until their parents are known — and
-- 'Spyderisk.Likelihood.Impl.Value.Triple.Triple' is the value, whose
-- 'Spyderisk.Likelihood.API.GateEval.GateEval' instance supplies the gate
-- evaluator.  This module is the two named together; it declares nothing of
-- its own.
--
-- 'Spyderisk.Likelihood.Impl.Carrier.TripleFac.TripleFac' carries the same
-- arithmetic but defines 'Math.ValuationAlgebra.combine' and
-- 'Math.ValuationAlgebra.marginalise' for one shape only and refuses the rest,
-- where 'Spyderisk.Likelihood.Impl.Carrier.PerClass' is total.
--
-- == What it computes
--
-- 'Spyderisk.Likelihood.Impl.Value.Triple.gateEvalTriple': each edge
-- reads its parent's cached @tAll@ or @tAny@ according to the edge's
-- quantifier, and the child's own triple is re-derived from its typical level
-- and its /own/ population by
-- 'Spyderisk.Likelihood.Impl.Value.Triple.tripleOf'.  A parent's @tAll@ and @tAny@
-- are therefore computed once, at that parent's own population, and every
-- edge that reads the parent reads that one pair — whatever effective
-- population the edge itself carries
-- ('Spyderisk.Vocab.Population.share').
--
-- Because of that, this carrier and a carrier that recomputes \"all fire\" /
-- \"any fire\" per edge — "Spyderisk.Likelihood.Impl.Carrier.LevelFac", and
-- @Tab ('Spyderisk.Likelihood.Impl.Value.LevelFrame.Lvl' v)@ with it — read a
-- parent at two different populations: this one at @esParentPop e@, the other
-- at
--
-- @
--   share (esMultiplicity e) (esParentPop e) (gateNodePop g)
-- @
--
-- Where those two coincide the carriers cannot differ, which covers every
-- @AnyAny@ edge, every @ManyToOne@ edge into a singleton child, and every
-- other edge out of a singleton parent —
-- @perclass\/AN-EDGE-WHOSE-SHARE-IS-THE-PARENT-POPULATION-CANNOT-SEPARATE-THEM@.
--
-- __That condition is sufficient and not necessary.__  The scale is finite, so
-- 'Spyderisk.Likelihood.Impl.Value.SemiOrdinal.firesL' can carry two different
-- populations to the same level by saturating at an end of it.  What decides
-- agreement at an edge is therefore whether the spread /reaches the same
-- level/ from the two populations, not whether the populations are equal —
-- measured over every edge shape by
-- @perclass\/AND-OTHERWISE-THEY-AGREE-EXACTLY-WHEN-THE-SPREAD-SATURATES@.
--
-- Where they do differ, they differ by design: this carrier reproduces the
-- deployed algorithm's answers rather than the level-framed reading of the
-- model.
--
-- == The laws
--
-- V1--V4 hold and V5 holds under a stated condition; both are
-- "Spyderisk.Likelihood.Impl.Carrier.PerClass"'s and are documented there.
--
-- [agrees with the partial carrier]
--     On every shape
--     'Spyderisk.Likelihood.Impl.Carrier.TripleFac.TripleFac' defines — which is
--     every shape "Math.LocalComputation.Algorithm.Kleene" builds — this
--     carrier gives the same triple for every class.  Checked by
--     @tripletot\/AGREES-WITH-TRIPLEFAC-ON-KLEENES-SCHEDULE@ in
--     "Test.Infer.PerClassSpec".
module Spyderisk.Likelihood.Impl.Carrier.TripleTot
  ( TripleTot
  ) where

import Math.Lattice ()
import Spyderisk.Likelihood.Impl.Carrier.PerClass
import Spyderisk.Likelihood.Impl.Value.Triple (Triple)

-- | The triple carried per class, with the bookkeeping that makes it total.
type TripleTot v = PerClass (Triple v)

