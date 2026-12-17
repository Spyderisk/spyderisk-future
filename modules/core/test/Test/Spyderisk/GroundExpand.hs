{-# LANGUAGE DataKinds #-}
{-# LANGUAGE PatternSynonyms #-}

-- | __Expand a condensed structural model into its ground reading__, computed
-- rather than hand-written.
--
-- "Test.Infer.InvarianceSpec" compares a /condensed/ and a /ground/ reading
-- of one model, but both are built by hand as two separate
-- "Spyderisk.Infer.Solver.Network"s — so an order-sensitivity or a typo in the ground
-- reading would be indistinguishable from a real disagreement. This module
-- computes the ground /structural/ model from the condensed one instead, so
-- the same domain rules can be fired over both and their outputs compared:
-- the check becomes a claim about "Spyderisk.Model.Generate", not about two
-- fixtures that happen to agree.
--
-- == What it does
--
-- A class of population @n@ (from the 'Grounding' given) is split into @n@
-- singleton copies, one 'Spyderisk.Likelihood.Input.Grounding.checkCoherence'-legal
-- biregular relation at a time:
--
-- @
--   OneToOne    a bijection between the two copy sets
--   ManyToOne   the source's own copies, tiled contiguously onto the target's
--   OneToMany   symmetric, tiled the other way
--   AnyAny      the full product of the two copy sets
-- @
--
-- A structural relation is a /node/
-- ("Spyderisk.Likelihood.Input.Grounding" — "A structural relation is a node of the
-- model"), so what a domain calls a relation's two ends are its own outgoing
-- edges, found by their /core/ type
-- ('Spyderisk.Model.Core.assetRelationSrcEdge' \/
-- 'Spyderisk.Model.Core.assetRelationTrgEdge') rather than by a
-- domain-specific naming convention — the same route
-- 'Spyderisk.Model.Domain.causalRuleDefects' uses. A relation's own population
-- is derived from its two ends and its 'Spyderisk.Vocab.Cardinality.Arity',
-- by the same four cases 'Spyderisk.Likelihood.Input.Grounding.fanOut' computes; nothing
-- needs to be asserted for it directly, which is what stops the two copy
-- counts from being able to disagree.
--
-- Every non-relation node (an asset) copies from the 'Grounding' directly,
-- 'Math.Residuated.unit' — i.e. one copy, itself — where absent, exactly as
-- 'Spyderisk.Likelihood.Input.Grounding.populationOf'
-- reads it.
module Test.Spyderisk.GroundExpand (groundExpand) where

import Data.Maybe (fromMaybe)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.TypedGraph
import Math.Quiver (emptyQuiver, addObject, addArrow)
import Math.Preorder (trivialPreorder)

import Spyderisk.Model.Core (assetRelationTypeNode, assetRelationSrcEdge, assetRelationTrgEdge)
import Spyderisk.Model.Domain
import Spyderisk.Likelihood.Input.Grounding (Grounding)
import Spyderisk.Model.Sort (Nid(..), Eid(..))
import Spyderisk.Model.System (StructuralModel, systemNodeType, systemEdgeType)

-- | Compute the ground reading of a condensed structural model under a given
-- 'Grounding'.  Crashes on a relation with no arity or with no distinct
-- source and target edge, which is a malformed domain rather than a
-- malformed model — the same posture "Spyderisk.Model.System" takes.
groundExpand :: DomainModel -> Grounding Int -> StructuralModel -> StructuralModel
groundExpand dm g m =
  fromMaybe (error "groundExpand: the expanded graph does not type over the domain")
            (mkTypedGraph hom (structuralGraph dm))
  where
    baseQ     = tgBase m
    baseNodes = Set.toList (qObjects baseQ)
    baseArrows = qArrows baseQ

    coreOfNode n = domainNodeType (domainGraph dm) (systemNodeType m (Nid n))
    coreOfEdge e = domainEdgeType (domainGraph dm) (systemEdgeType m (Eid e))

    isRelation n = coreOfNode n == assetRelationTypeNode
    relationNodes = filter isRelation baseNodes

    edgesFrom n = [ (e, t) | (e, (s, t)) <- Map.toList baseArrows, s == n ]

    endOfKind k r = case [ (e, t) | (e, t) <- edgesFrom r, coreOfEdge e == k ] of
      ((e, t) : _) -> (e, t)
      []           -> error ("groundExpand: relation with no " ++ show k ++ " end")
    srcEndOf = endOfKind assetRelationSrcEdge
    tgtEndOf = endOfKind assetRelationTrgEdge

    arityOf' r = fromMaybe (error "groundExpand: relation with no arity")
                   (lookupRelationArity (systemNodeType m (Nid r)) (arityAnnotation dm))

    -- | An asset's population, straight from the 'Grounding'; 'unit' (one
    -- copy, itself) where absent.
    assetPop n = Map.findWithDefault 1 (Nid n) g

    -- | A relation's population, derived from its two ends and its own
    -- 'Arity' rather than asserted, mirroring
    -- 'Spyderisk.Likelihood.Input.Grounding.fanOut'\/'fanIn'.
    relPop r = case arityOf' r of
      OneToOne  -> assetPop (snd (srcEndOf r))
      ManyToOne -> assetPop (snd (srcEndOf r))
      OneToMany -> assetPop (snd (tgtEndOf r))
      AnyAny    -> assetPop (snd (srcEndOf r)) * assetPop (snd (tgtEndOf r))

    popOf n | isRelation n = relPop n
            | otherwise    = assetPop n

    copiesOf n
      | popOf n <= 1 = [n]
      | otherwise    = [ indexed n i | i <- [1 .. popOf n] ]
    indexed (NodeId base) i = NodeId (base ++ "#" ++ show i)

    -- | For the @k@-th (0-based) copy of relation @r@, which copy of its
    -- source and of its target it is wired to — the biregular relation the
    -- header table describes, realised as a concrete pairing.
    --
    -- __What this does not cover.__ The tiling case needs the /many/ side's
    -- population to be an actual multiple of the /few/ side's — @ManyToOne@
    -- needs @nTgt@ to divide @nSrc@, @OneToMany@ the reverse — which is what
    -- makes a contiguous chunking well defined. A relation whose two given
    -- populations do not fit its own domain arity this way is refused with a
    -- named error rather than silently producing an uneven or empty chunk;
    -- 'Spyderisk.Likelihood.Input.Grounding.checkCoherence' is the same check, stated for
    -- the causal step instead of this one.
    endIxOf r k = case arityOf' r of
      OneToOne  -> (k, k)
      ManyToOne -> (k, k `div` chunk nSrc nTgt)
      OneToMany -> (k `div` chunk nTgt nSrc, k)
      AnyAny    -> (k `div` nTgt, k `mod` nTgt)
      where
        nSrc = assetPop (snd (srcEndOf r))
        nTgt = assetPop (snd (tgtEndOf r))
        chunk many few
          | few > 0, many `mod` few == 0 = many `div` few
          | otherwise = error
              ("groundExpand: " ++ show r ++ " does not tile: "
                ++ show nSrc ++ " against " ++ show nTgt)

    -- Every asset and every relation, at its own type, one entry per copy.
    nodePairs =
      [ (c, unNid (systemNodeType m (Nid n))) | n <- baseNodes, c <- copiesOf n ]

    -- Every relation's two ends, one edge pair per copy of the relation.
    edgeTriples = concatMap relationEdges relationNodes
    relationEdges r =
      let (srcE, srcA) = srcEndOf r
          (tgtE, tgtA) = tgtEndOf r
          rCopies       = copiesOf r
          srcCopies     = copiesOf srcA
          tgtCopies     = copiesOf tgtA
          srcTy         = unEid (systemEdgeType m (Eid srcE))
          tgtTy         = unEid (systemEdgeType m (Eid tgtE))
          eid base i    = let EdgeId s = base in EdgeId (s ++ "#" ++ show i)
      in concat
           [ [ (eid srcE i, rc, srcCopies !! si, srcTy)
             , (eid tgtE i, rc, tgtCopies !! ti, tgtTy) ]
           | (i, rc) <- zip [(0 :: Int) ..] rCopies
           , let (si, ti) = endIxOf r i
           ]

    srcQ = foldl' (\q (n, _) -> fromMaybe (error "groundExpand: duplicate node") (addObject n q))
                   emptyQuiver nodePairs
    fullQ = foldl' (\q (e, s, t, _) -> fromMaybe (error "groundExpand: duplicate edge") (addArrow e s t q))
                    srcQ edgeTriples

    hom = LaxQuiverHom
            { lhSrc    = PQuiver fullQ trivialPreorder trivialPreorder
            , lhTrg    = lhSrc (fibMap (structuralGraph dm))
            , lhObjMap = fromList [ (n, ty) | (n, ty) <- nodePairs ]
            , lhArrMap = fromList [ (e, ty) | (e, _, _, ty) <- edgeTriples ]
            }
