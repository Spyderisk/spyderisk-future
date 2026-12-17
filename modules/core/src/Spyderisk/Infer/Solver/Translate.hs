{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Translating a 'CausalModel' into a lifted causal 'Network'.
--
-- The graph walk is instance-independent --- which classes exist, how they are
-- wired, what quantifier and polarity each edge carries, and what arity the
-- domain gives it.  Only one thing depends on the implementation and is passed
-- in: how to turn an exogenous class of the causal model into a prior value.
--
-- __What is read, exhaustively.__  The causal model's classes and edges, and
-- the core kind of each --- which is the typing morphism, and is what reading a
-- typed graph /is/.  Nothing else: no asset, no @hasProperty@ edge, and no
-- structure of the domain graph beyond the kind each type and each relation
-- stands for.  Every relation this module acts on is an edge of the model it
-- was handed.
--
-- That includes the dual pairing behind an OR node below.  A domain declares
-- @undermines@ between /types/, and quantifying that over a model's assets is a
-- modelling step: 'Spyderisk.Model.Generate.deriveUnderminesEdges' does it, at
-- generation, and records the result as an edge.  This module reads the edge.
--
-- __The four inputs beside the graph.__  An edge's 'Arity' comes from the
-- model's own 'Spyderisk.Model.Arity.CausalArities' — the wiring of the
-- edge — and a class's population from the 'Grounding'
-- annotating it.  'Spyderisk.Likelihood.API.Gate.gateApply' is what puts the two
-- together into an effective count.  The fourth, 'Correlation', decides how
-- an otherwise-exogenous class's own population is read; see the synthetic
-- root below.
--
-- __Populations are not converted.__  They arrive from the grounding already
-- at the instance's own population type, which is what
-- 'Spyderisk.Vocab.Population.Population' is for, and pass into the network's
-- node specifications and gates unchanged.  So the same model can be run
-- through any instance --- see the @--impl@ flag of the demo.
--
-- The second component of the result maps each network node back to the
-- originating causal-model node.  Synthetic OR nodes have no counterpart and
-- are absent from it.
--
-- === OR nodes
--
-- A threat caused by a trustworthiness attribute is really caused by /that
-- attribute, or one of the behaviours that erode it/.  So when a @causedBy@
-- edge targets an @assetTWAttributeNode@ that the model joins to one or more
-- behaviours by an @undermines@ edge, a synthetic OR node is inserted:
--
-- @
--   TWAttribute    --(1,E,+)--+
--                              +--> [OR node, Disjunctive] --(1,A,+)--> Threat
--   AssetBehaviour --(1,E,+)--+
--   ... one per dual         --+
-- @
--
-- __The node is the one thing here that is not in the model.__  A network node
-- carries a combinator and a causal model has nowhere to record \"these causes
-- are disjunctive among themselves while the rest of this threat's are
-- conjunctive\", so the disjunction is built here.  What it is built /over/ is
-- read, not derived.
--
-- An attribute may have several duals: @undermines@ is a relation in the core
-- schema, with no uniqueness on it, and each dual becomes a parent.  Checked by
-- @exchange\/an-attribute-may-have-two-duals@ in
-- "Test.Spyderisk.ExchangeSpec".
--
-- === The correlated root
--
-- An otherwise-exogenous class whose 'Correlation' is 'Correlated' is given
-- a second kind of synthetic node — not a combination of existing edges, as
-- the OR node is, but a single new singleton parent @R@, carrying the
-- class's own prior:
--
-- @
--   [R, population 1, Exogenous] --(1,E,+)--> Class (now Endogenous)
-- @
--
-- At a population-one parent every arity gives the same degree-one reading
-- (@'Spyderisk.Likelihood.Input.Grounding.fanOut'@ and the module header of
-- "Spyderisk.Likelihood.Input.Grounding"), so the one edge above, at whichever
-- arity, reads the class's population as the two-point distribution a
-- correlated reading needs — every instance tied to the same, only, parent
-- instance — rather than the binomial an independent population reads as. @R@
-- is, like an OR node, absent from the causal model and from the map back to it
-- that 'toNetwork' returns: it exists only to give the lift something to point
-- the class's one edge at, and has no name a caller could act on.
--
-- === Control strategies
--
-- A control strategy that has controls is a gated class, a union over them:
--
-- @
--   Control --(arity,E,+)--+
--   Control --(arity,E,+)--+--> [Strategy, Disjunctive]
--   ... one per control  --+
-- @
--
-- Each control edge's arity is the one generation derived when it created the
-- strategy: one control instance for each strategy instance where the control's
-- asset determines the strategy's others, and a control instance shared by the
-- strategy instances it takes part in where it does not
-- ("Spyderisk.Model.Generate").  A model that carries no arities, read from a
-- Turtle file say, reads each as 'ManyToOne', every control instance feeding the
-- one strategy.
--
-- A strategy and a control are both stated as the likelihood that they /fail/
-- — the convention is that a modal state is true when a threat is not
-- prevented — and a strategy fails if any of its controls does.  The
-- strategy then enters a threat it blocks as one necessary cause, and a threat
-- it triggers through a negative edge.  A strategy with no control has nothing
-- to be derived from, and is an input.  Which classes these are is
-- 'Spyderisk.Model.System.derivedClasses', checked by
-- @translate\/a-control-strategy-is-the-union-of-its-controls@.
--
-- === Edge translation
--
-- @
--   causedBy    : threat -> other |->  cause -> threat   (arity-derived, A, +)
--   induces     : threat -> behav |->  threat -> behav   (OneToOne, E, +)
--   hasControl  : CSG   -> ctrl   |->  ctrl  -> CSG      (ManyToOne, E, +)  CSG is Disjunctive
--   triggeredBy : threat -> ctrl  |->  ctrl  -> threat   (OneToOne, A, -)
-- @
module Spyderisk.Infer.Solver.Translate
  ( toNetwork
  , toNetworkIndependent
  ) where

import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.List (sort)
import Data.Maybe (fromMaybe)

import qualified Math.Graph as T
import Math.TypedGraph (tgBase, tgTypeGraph, qArrows)
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Spyderisk.Model.Core
  ( causedByEdge, inducesEdge, hasControlEdge, triggeredByEdge, underminesEdge
  , assetTWAttributeNode
  , threatNode )
import Spyderisk.Model.Domain (domainNodeType, domainEdgeType)
import Spyderisk.Likelihood.Input.Correlation (Correlation(..))
import Spyderisk.Likelihood.Input.Grounding (Grounding, populationOf)
import Spyderisk.Model.Arity (CausalArities, causalArity)
import Spyderisk.Model.System (CausalModel, systemNodeType, systemEdgeType, derivedClasses)
import Spyderisk.Likelihood.API.Gate
import Spyderisk.Vocab.Population (Population, ResiduatedMonoid(..))
import Spyderisk.Infer.Solver.Network

-- Private domain types (consumed during compilation; not exported)

-- | What the translator needs to know about one causal edge: the arity
-- generation derived for it, and its polarity.
--
-- The quantifier is not here.  It is a reading of the core schema — which node
-- kind the edge points at — and 'quantifierOf' computes it from that, in the
-- same place polarity and the combinator are decided.
data EdgeInfo = EdgeInfo
  { eiArity :: Arity
  , eiPol   :: Polarity
  }

data CausalType = Sufficient | Necessary

data NodeRole
  = Exogenous  (Nid 'System)   -- ^ the class itself; the caller maps it to a prior
  | Endogenous CausalType

data SpyderiskNode pop = SpyderiskNode pop NodeRole

snPopulation :: SpyderiskNode pop -> pop
snPopulation (SpyderiskNode p _) = p


quantifierOf :: CausalType -> Quantifier
quantifierOf Sufficient = Existential
quantifierOf Necessary  = Universal

-- | Translate a 'Spyderisk.Model.System.CausalModel' into a lifted causal
-- 'Spyderisk.Infer.Solver.Network.Network' ready for
-- 'Spyderisk.Infer.Solver.Solve.solveAll'.
--
-- The second component maps each network 'T.NodeId' (as 'Int') back to the
-- originating 'NodeId' in the causal model.  Synthetic OR nodes have no
-- causal-model counterpart and are absent from the map.
toNetwork
  :: forall val pop. Population pop
  => CausalModel
  -> CausalArities                 -- ^ the model's wiring, from 'Spyderisk.Model.Generate.generateCausalModel'
  -> (Nid 'System -> Correlation)  -- ^ how an otherwise-exogenous class's own population is read
  -> (Nid 'System -> val)          -- ^ prior for an exogenous class of the causal model
  -> Grounding pop                 -- ^ the populations annotating it
  -> (Network val pop, IntMap (Nid 'System))
toNetwork cm arities correlated priorOf grounding = (network, backMap)
  where
    dg = tgTypeGraph cm

    coreType :: Nid 'System -> Nid 'Core
    coreType = domainNodeType dg . systemNodeType cm

    coreEdgeType :: Eid 'System -> Eid 'Core
    coreEdgeType = domainEdgeType dg . systemEdgeType cm

    -- Every arrow of the causal model, tagged.
    modelArrows :: [(Eid 'System, (Nid 'System, Nid 'System))]
    modelArrows = [ (Eid e, (Nid s, Nid t))
                  | (e, (s, t)) <- Map.toList (qArrows (tgBase cm)) ]

    -- -----------------------------------------------------------------------
    -- Step 1a: the duals, read straight off the model
    --
    -- A trustworthiness attribute and the behaviours that erode it, from the
    -- model's own @undermines@ edges.  'Spyderisk.Model.Generate.deriveUnderminesEdges'
    -- is what puts them there: the domain declares the relation between
    -- /types/, and quantifying it over a model's assets is a modelling step.
    --
    -- A __relation__ and not a function.  The core schema puts no uniqueness
    -- on @undermines@, so an attribute may have several duals, and each one is
    -- a parent of the disjunctive node below.

    duals :: Map (Nid 'System) [Nid 'System]
    duals = Map.fromListWith (++)
      [ (t, [s])
      | (eid, (s, t)) <- modelArrows
      , coreEdgeType eid == underminesEdge
      ]

    dualsOf :: Nid 'System -> [Nid 'System]
    dualsOf t = sort (Map.findWithDefault [] t duals)

    -- -----------------------------------------------------------------------
    -- Step 1b: classify causal edges into direct edges and OR-node requests.
    --
    -- directEdges  :: [(parent, child, multiplicity)]
    -- orRequests   :: [(twa, behaviour, threat)]  — each becomes a synthetic OR node

    -- An edge's arity, where a firing derived one, and its intrinsic default
    -- otherwise.  'hasControl' is a union over a control strategy's controls,
    -- wired by the firing that created the strategy, and 'triggeredBy' is a
    -- single-threat relationship; neither is a role.
    infoFor :: Eid 'System -> Arity -> Polarity -> EdgeInfo
    infoFor eid dflt pol = EdgeInfo (fromMaybe dflt (causalArity arities eid)) pol

    classifyEdges
      :: [(Eid 'System, (Nid 'System, Nid 'System))]
      -> ( [(Nid 'System, Nid 'System, EdgeInfo)]
         , [(Nid 'System, [Nid 'System], Nid 'System)] )
    classifyEdges [] = ([], [])
    classifyEdges ((eid, (s, t)) : rest) =
      let (ds, ors) = classifyEdges rest
          ce        = coreEdgeType eid
          cause     = (t, s, infoFor eid OneToOne Positive)
      in if ce == causedByEdge
         then if coreType t == assetTWAttributeNode
              then case dualsOf t of
                     [] -> (cause : ds, ors)
                     bs -> (ds, (t, bs, s) : ors)
              else (cause : ds, ors)
         else if ce == inducesEdge
              then ((s, t, infoFor eid OneToOne Positive) : ds, ors)
              else if ce == hasControlEdge
                   then ((t, s, infoFor eid ManyToOne Positive) : ds, ors)
                   else if ce == triggeredByEdge
                        then ((t, s, EdgeInfo OneToOne Negative) : ds, ors)
                        else (ds, ors)

    (directEdges, orRequests) =
      classifyEdges modelArrows

    -- -----------------------------------------------------------------------
    -- Step 2: collect real nodes

    realNodes :: [Nid 'System]
    realNodes = Set.toList $ Set.fromList $
      [ p | (p, _, _) <- directEdges ] ++
      [ c | (_, c, _) <- directEdges ] ++
      [ twa | (twa, _, _) <- orRequests ] ++
      [ b   | (_, bs, _)  <- orRequests, b <- bs ] ++
      [ thr | (_, _, thr) <- orRequests ]

    -- -----------------------------------------------------------------------
    -- Step 3: insert real nodes into the graph

    insertRealNode :: Nid 'System
                   -> (T.Graph, Map (Nid 'System) T.NodeId)
                   -> (T.Graph, Map (Nid 'System) T.NodeId)
    insertRealNode n (topo, m) =
      let (bid, topo') = T.addNode topo
      in  (topo', Map.insert n bid m)

    (topoWithReal, tgToBLN) =
      foldl' (flip insertRealNode) (T.emptyGraph, Map.empty) realNodes

    blnToTG :: IntMap (Nid 'System)
    blnToTG = IntMap.fromList
      [ (T.unNodeId bid, tgId) | (tgId, bid) <- Map.toList tgToBLN ]

    lookupBLN :: Nid 'System -> Maybe T.NodeId
    lookupBLN n = Map.lookup n tgToBLN

    -- -----------------------------------------------------------------------
    -- Step 3b: give each correlated, otherwise-exogenous class a synthetic
    -- singleton root — see "the correlated root" above.  A class is
    -- otherwise-exogenous exactly when 'derivedClasses' does not list it, which
    -- is also what 'mkRole' asks, read here before any 'SpyderiskNode' exists.

    derived :: Set.Set (Nid 'System)
    derived = derivedClasses cm

    correlatedExogenous :: [Nid 'System]
    correlatedExogenous =
      [ n | n <- realNodes
          , not (Set.member n derived)
          , correlated n == Correlated ]

    -- The root's edge carries the one arity that reads the class's
    -- population back as a two-point distribution rather than a binomial —
    -- see "the correlated root" above — so it must be recorded here exactly
    -- as 'addDirect' records a direct edge's, or 'specFor' falls back to its
    -- @OneToOne@ default and the redirect stops being exact.
    addCorrelatedRoot
      :: Nid 'System
      -> (T.Graph, IntMap (SpyderiskNode pop), IntMap EdgeInfo)
      -> (T.Graph, IntMap (SpyderiskNode pop), IntMap EdgeInfo)
    addCorrelatedRoot n (topo, synMap, multMap) =
      case lookupBLN n of
        Just nb ->
          let (rootId, topo1) = T.addNode topo
          in  case T.addEdge rootId nb topo1 of
                Just (eid, topo2) ->
                  let rootNode = SpyderiskNode unit (Exogenous n)
                  in  ( topo2
                      , IntMap.insert (T.unNodeId rootId) rootNode synMap
                      , IntMap.insert (T.unEdgeId eid) (EdgeInfo OneToMany Positive) multMap
                      )
                Nothing -> (topo1, synMap, multMap)
        Nothing -> (topo, synMap, multMap)

    (topoWithRoots, rootNodeMap, rootMultMap) =
      foldl' (flip addCorrelatedRoot) (topoWithReal, IntMap.empty, IntMap.empty)
             correlatedExogenous

    -- -----------------------------------------------------------------------
    -- Step 4a: add direct edges, recording each edge's multiplicity

    addDirect :: (Nid 'System, Nid 'System, EdgeInfo)
              -> (T.Graph, IntMap EdgeInfo)
              -> (T.Graph, IntMap EdgeInfo)
    addDirect (p, c, info) (topo, multMap) =
      case (lookupBLN p, lookupBLN c) of
        (Just pb, Just cb) ->
          case T.addEdge pb cb topo of
            Just (eid, topo') -> (topo', IntMap.insert (T.unEdgeId eid) info multMap)
            Nothing           -> (topo, multMap)
        _ -> (topo, multMap)

    (topoAfterDirect, directMultMapReal) =
      foldl' (flip addDirect) (topoWithRoots, IntMap.empty) directEdges

    directMultMap :: IntMap EdgeInfo
    directMultMap = IntMap.union rootMultMap directMultMapReal

    -- -----------------------------------------------------------------------
    -- Step 4b: add synthetic OR nodes and their edges
    -- (OR node edges are not in directMultMap; they default to OneToOne)

    addOrNode
      :: (Nid 'System, [Nid 'System], Nid 'System) -- (twa, duals, threat)
      -> (T.Graph, IntMap (SpyderiskNode pop))
      -> (T.Graph, IntMap (SpyderiskNode pop))
    addOrNode (twa, bs, thr) (topo, synMap) =
      case (lookupBLN twa, mapM lookupBLN bs, lookupBLN thr) of
        (Just twab, Just bbs, Just thrb) ->
          let (orId, topo1) = T.addNode topo
              -- The attribute first, then its duals in identifier order, then
              -- the edge to the threat.  A gate's edges are read in insertion
              -- order, so this order is part of the answer and is fixed here.
              topo2 = addEdgeSafe twab orId topo1
              topo3 = foldl' (\g bb -> addEdgeSafe bb orId g) topo2 bbs
              topo4 = addEdgeSafe orId thrb topo3
              orNode = SpyderiskNode unit (Endogenous Sufficient)
          in  (topo4, IntMap.insert (T.unNodeId orId) orNode synMap)
        _ -> (topo, synMap)

    (finalTopo, syntheticNodeMap) =
      foldl' (flip addOrNode) (topoAfterDirect, IntMap.empty) orRequests

    -- -----------------------------------------------------------------------
    -- Step 5: build each node's 'Gate' via a private SpyderiskNode map

    mkSpyderiskNode :: Nid 'System -> SpyderiskNode pop
    mkSpyderiskNode n =
      SpyderiskNode (populationOf grounding n) (mkRole (coreType n) n)

    -- Exogenous roles carry the causal-model node; the caller turns it into a
    -- prior, which is the only implementation-specific part of the walk.  A
    -- correlated class is endogenous here even though its core kind alone
    -- would make it exogenous — it now has the one edge Step 3b gave it, and
    -- reads its prior through that edge's source instead of directly.
    mkRole :: Nid 'Core -> Nid 'System -> NodeRole
    mkRole ct n
      | ct == threatNode             = Endogenous Necessary
      | Set.member n derived         = Endogenous Sufficient  -- behaviour, or a
                                       -- control strategy: a union
      | correlated n == Correlated   = Endogenous Sufficient
      | otherwise                    = Exogenous n

    realSnMap :: IntMap (SpyderiskNode pop)
    realSnMap = IntMap.fromList
      [ (T.unNodeId bid, mkSpyderiskNode tgn)
      | (rawInt, tgn) <- IntMap.toList blnToTG
      , let bid = T.NodeId rawInt
      ]

    snMap :: IntMap (SpyderiskNode pop)
    snMap = IntMap.unions [rootNodeMap, syntheticNodeMap, realSnMap]

    causalTypeOf :: SpyderiskNode pop -> CausalType
    causalTypeOf (SpyderiskNode _ (Endogenous ct)) = ct
    causalTypeOf _                                  = Sufficient

    defaultSn :: SpyderiskNode pop
    defaultSn = SpyderiskNode unit (Endogenous Sufficient)

    -- Each edge stores its multiplicity and the /parent/ population (as a
    -- Double); 'gateApply' derives the effective-N.
    specFor :: T.NodeId -> T.EdgeId -> EdgeSpec pop
    specFor tgtId eid =
      let info  = fromMaybe (EdgeInfo OneToOne Positive)
                            (IntMap.lookup (T.unEdgeId eid) directMultMap)
          tgtSn = fromMaybe defaultSn (IntMap.lookup (T.unNodeId tgtId) snMap)
      in  case T.srcOf eid finalTopo of
            Just srcId ->
              let srcSn = fromMaybe defaultSn (IntMap.lookup (T.unNodeId srcId) snMap)
                  np    = snPopulation srcSn
                  ct    = causalTypeOf tgtSn
              in  EdgeSpec (eiArity info) np (quantifierOf ct) (eiPol info)
            Nothing -> EdgeSpec OneToOne unit Existential Positive

    -- The gate is built at whatever arity the graph gives the node, so it
    -- agrees with 'parentEdgesOf' by construction --- both derive from the
    -- same edge list, in the same order.  The driver re-checks that against
    -- 'parentsOf' when it applies the gate.
    gateFor :: T.NodeId -> pop -> CausalType -> Gate pop
    gateFor bid np ct =
      mkGate np (combOf ct) (map (specFor bid) (T.parentEdgesOf bid finalTopo))
      where
        combOf Sufficient = Disjunctive
        combOf Necessary  = Conjunctive

    -- Exogenous nodes are seeded 'ClassDist's; endogenous nodes carry a gate.
    nodeSpecFor :: T.NodeId -> NodeSpec val pop
    nodeSpecFor bid = case IntMap.lookup (T.unNodeId bid) snMap of
      Nothing -> Gated (mkGate unit Disjunctive [])
      Just (SpyderiskNode pop role) -> case role of
        Exogenous n   -> Input pop (priorOf n)
        Endogenous ct -> Gated (gateFor bid pop ct)

    backMap :: IntMap (Nid 'System)
    backMap = blnToTG

    network :: Network val pop
    network = mkNetwork finalTopo [ (bid, nodeSpecFor bid) | bid <- T.allNodeIds finalTopo ]

addEdgeSafe :: T.NodeId -> T.NodeId -> T.Graph -> T.Graph
addEdgeSafe p c topo = case T.addEdge p c topo of
  Just (_, topo') -> topo'
  Nothing         -> topo

-- | 'toNetwork' with every class read as 'Independent' — today's reading,
-- and the one a caller with no exogenous class meant to be read any other
-- way should use, so that it need not spell out a correlation function it
-- has no use for.
toNetworkIndependent
  :: Population pop
  => CausalModel -> CausalArities -> (Nid 'System -> val) -> Grounding pop
  -> (Network val pop, IntMap (Nid 'System))
toNetworkIndependent cm arities = toNetwork cm arities (const Independent)