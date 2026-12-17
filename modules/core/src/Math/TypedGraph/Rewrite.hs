-- | __Rules over typed graphs, and the fixpoint that applies them.__
--
-- A 'Rule' is addition-only: an injective, type-preserving embedding
-- @lhs ↪ rhs@ where @rhs@ extends @lhs@ with new elements and deletes nothing.
-- Firing it at a match @m : lhs → host@ is the pushout of the embedding along
-- @m@, computed by 'Math.Quiver.abstractPushout' and given concrete
-- identifiers by "Math.TypedGraph.Fresh".
--
-- Three things constrain when a rule may fire:
--
-- @
--   DistinctConstraints   two pattern nodes must not match the same host node
--   AppCond               a graph extending the lhs must, or must not, be there
--   MultiRule             a variable is folded over rather than copied
-- @
--
-- Matching itself is not here: it is "Math.PQuiver.Rewrite", specialised to
-- 'NodeId' and 'EdgeId', and it is subtype-aware.
--
-- 'applyRules' and 'closure' are the two control flows — one exhaustive pass,
-- and passes repeated to a global fixpoint.  Their @Logged@ twins
-- additionally return what fired where.
--
-- Exercised in "Test.Spyderisk.AmalgamationSpec" and
-- "Test.Spyderisk.ArrowSubtypingSpec".
--
-- __Remark.__ "Spyderisk.Model.Generate" drives both the causal and the
-- structural step with 'closure'; the causal rules go through 'closureRules',
-- which makes each fire once at a match, so that the closure exists and does not
-- depend on the order of the rules.
module Math.TypedGraph.Rewrite
  ( DistinctConstraints
  , mkDistinctConstraints
  , distinctNeighbours
  , Rule
  , lhs, rhs, embedding, distinct, multiRules, appConds
  , mkRule
    -- * Amalgamation: folding over a role with many matches
  , MultiRule
  , mLhs, mRhs, mEmbedding, mKernel, mDistinct
  , mkMultiRule
  , withMultiRules
    -- * Application conditions
  , Sign(..)
  , AppCond
  , acGraph, acEmbedding, acSign
  , mkAppCond
  , withAppConds
  , closure
  , closureRules
  , applyRules
    -- * What fired, and where
  , Comatch(..)
  , Firing(..)
  , Amalgam(..)
  , closureLogged
  , applyRulesLogged
  ) where

import Control.Monad (foldM)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Maybe (fromJust, listToMaybe)

import Math.Category (commutes)
import Math.Quiver (abstractPushout)
import qualified Math.PQuiver.Rewrite as PQR
import Math.TypedGraph
  ( FiberedTypedGraph
  , IsTypedGraph, tgBase
  , NodeId(..), EdgeId(..)
  , Hom, InjHom
  , tgPreorder, tgArrPreorder
  , QuiverHom(..), qhSrc, qhTrg, qhObj, qhArr
  , LaxQuiverHom(..), lhSrc, lhObj, lhArr
  , PQuiver(..)
  , toStrictHom
  , FinMap(..)
  , PlainMap, fromList, member
  , extendWithNode, extendWithEdge
  , qObjects, qArrows
  , fibMap, fibTgt
  , mkTypedGraph
  , mkQuiverHom, mkInjQuiverHom
  , TypedGraph(..)
  , toPlainHom
  )
import Math.TypedGraph.Fresh
  ( Fresh, initFresh, runFresh, normalize )

-- ---------------------------------------------------------------------------
-- DistinctConstraints — specialised to NodeId

-- | Pairwise distinctness constraints on lhs nodes for rule matching.
type DistinctConstraints = PQR.DistinctConstraints NodeId

-- | Build from the user-facing pair representation.
mkDistinctConstraints :: Set (NodeId, NodeId) -> DistinctConstraints
mkDistinctConstraints = PQR.mkDistinctConstraints

-- | The set of lhs nodes that @n@ must be mapped to distinct host nodes from.
distinctNeighbours :: DistinctConstraints -> NodeId -> Set NodeId
distinctNeighbours = PQR.distinctNeighbours

-- ---------------------------------------------------------------------------
-- Rule

-- | An addition-only typed graph rewrite rule, parametric in the map
-- representation @m@ of the lhs and rhs typed graphs.
--
-- A rule is a typed graph morphism:
--   lhs --embedding--> rhs
-- where embedding is injective and type-preserving, and rhs extends lhs
-- with new nodes/edges only (no deletion).
-- Applying the rule to a match @m : lhs → host@ yields the pushout of
-- @embedding@ and @m@.
data Rule m t = Rule
  { lhs        :: TypedGraph m t
    -- ^ The pattern to find.
  , rhs        :: TypedGraph m t
    -- ^ The pattern extended with the elements to create.
  , embedding  :: InjHom
    -- ^ @lhs ↪ rhs@, injective and type-preserving.
  , distinct   :: DistinctConstraints
    -- ^ Pairs of lhs nodes forbidden from matching the same host node.
  , multiRules :: [MultiRule m t]
    -- ^ multi-rules amalgamated with this one as kernel; @[]@ is an ordinary
    -- rule and is what 'mkRule' builds.  See 'MultiRule'.
  , appConds   :: [AppCond m t]
    -- ^ conditions every match must satisfy before the rule fires.
  }

-- | Which way an 'AppCond' is read.
data Sign
  = Forbid   -- ^ the match is admissible only if the condition does /not/ extend it
  | Require  -- ^ the match is admissible only if it /does/
  deriving (Eq, Ord, Show)

-- | A condition on a match: a graph extending the rule's lhs, and a sign
-- saying whether its presence permits the rule or blocks it.  One predicate —
-- /does this graph extend the match/ — read either way.
data AppCond m t = AppCond
  { acGraph     :: TypedGraph m t
    -- ^ The lhs extended with the elements the condition looks for.
  , acEmbedding :: InjHom
    -- ^ @lhs ↪ acGraph@.
  , acSign      :: Sign
    -- ^ Whether finding an extension permits the match or blocks it.
  }

-- | A __multi-rule__: applied once per match /extending/ a given firing of its
-- kernel rule, so all of its firings add to the /same/ created elements.
--
-- This is amalgamated graph transformation.  An ordinary rule fires once per
-- match, and each firing creates its own copy of the rhs additions — so a
-- pattern variable it matches is part of the created elements' /identity/.  A
-- kernel rule with multi-rules fires the kernel once and then gathers /every/
-- extension of that one firing onto the one result — so a pattern variable the
-- multi-rule matches is __folded over__ instead.
--
-- Which variables go which way is the modelling question, and it belongs to
-- whoever writes the rules, not here.
--
-- __'mKernel' is the anchor__, and it is what makes this a multi-rule rather
-- than a second independent rule: it says which elements of 'mLhs' /are/ the
-- kernel's, including the elements the kernel created.  Given the kernel
-- firing's comatch @m₀ : rhs(kernel) → H@, the admissible multi-matches are
-- exactly those @m@ with
--
-- @
--   m . mKernel  =  m₀
-- @
--
-- so every one of them lands on the same created elements.
--
-- __Relation to the textbook version.__  Classical amalgamated graph
-- transformation connects kernel to multi-rule by a /rule morphism/ — a pair
-- @L₀ ↪ Lᵢ@, @R₀ ↪ Rᵢ@ commuting with both rules' embeddings — and glues the
-- created elements by the amalgamated pushout rather than matching them.  For
-- addition-only rules with injective embeddings the two coincide: 'mKernel' is
-- that pair with the kernel pushout already taken, which is why a multi-rule
-- may simply /match/ what the kernel created.
--
-- The general construction, the amalgamation theorem, and the conditions
-- under which the amalgamated rule's effect equals the kernel's followed by
-- each multi-rule's, are in H. Ehrig, K. Ehrig, U. Prange and G. Taentzer,
-- /Fundamentals of Algebraic Graph Transformation/, Springer 2006, ch. 7
-- (<https://doi.org/10.1007/3-540-31188-2>), following P. Boehm, H. Fonio and
-- A. Habel, /Amalgamation of graph transformations: a synchronization
-- mechanism/, JCSS 34(2–3), 1987
-- (<https://doi.org/10.1016/0022-0000(87)90030-4>).
--
-- Checked in "Test.Spyderisk.AmalgamationSpec".
data MultiRule m t = MultiRule
  { mLhs       :: TypedGraph m t
    -- ^ The pattern each extension must match; contains the kernel's rhs.
  , mRhs       :: TypedGraph m t
    -- ^ @mLhs@ extended with what this multi-rule creates.
  , mEmbedding :: InjHom
    -- ^ @mLhs ↪ mRhs@, as 'embedding' is for 'Rule'.
  , mKernel    :: InjHom
    -- ^ @rhs(kernel) ↪ mLhs@ — the anchor.
  , mDistinct  :: DistinctConstraints
    -- ^ Distinctness constraints on @mLhs@, as 'distinct' is for 'Rule'.
  }

-- | Smart constructor for 'Rule'.
-- Returns 'Nothing' if any coherence condition fails:
-- (1) @qhSrc embedding == base of lhs@   (embedding domain = lhs base)
-- (2) @qhTrg embedding == base of rhs@   (embedding codomain = rhs base)
-- (3) the typing triangle commutes: @embedding ; fibMap rhs == fibMap lhs@
-- (4) every node in @distinct@ is present in the lhs base graph
--
-- The rule's initial 'appConds' are 'uniqueOutgoingAppConds' — the
-- unique-outgoing-edge constraint, made explicit as 'Forbid' conditions
-- rather than enforced by a hardcoded guard.  'withAppConds' adds to these,
-- it does not replace them.
mkRule
  :: (FinMap m, IsTypedGraph t)
  => TypedGraph m t
  -> TypedGraph m t
  -> InjHom
  -> DistinctConstraints
  -> Maybe (Rule m t)
mkRule l r emb dist
  | qhSrc emb /= pqBase (lhSrc (fibMap l))   = Nothing
  | qhTrg emb /= pqBase (lhSrc (fibMap r))   = Nothing
  | not (triangleCommutes l emb r)            = Nothing
  | not (distinctInLhs l dist)                = Nothing
  | otherwise = Just (Rule l r emb dist [] (uniqueOutgoingAppConds l r emb))

-- | Smart constructor for a 'MultiRule' amalgamated with a given kernel.
--
-- Checks the same coherence conditions 'mkRule' does for @mLhs ↪ mRhs@, and
-- the same three again for the anchor @rhs(kernel) ↪ mLhs@: its domain is the
-- kernel's rhs, its codomain is @mLhs@, and it is type-preserving.  Without
-- the last, a multi-rule could claim a node of a different type is the
-- kernel's.
mkMultiRule
  :: (FinMap m, IsTypedGraph t)
  => Rule m t          -- ^ the kernel rule this folds over
  -> TypedGraph m t    -- ^ @mLhs@ — the kernel's rhs plus the folded pattern
  -> TypedGraph m t    -- ^ @mRhs@
  -> InjHom            -- ^ @mLhs ↪ mRhs@
  -> InjHom            -- ^ @rhs(kernel) ↪ mLhs@
  -> DistinctConstraints
  -> Maybe (MultiRule m t)
mkMultiRule kernel ml mr emb anchor dist
  | qhSrc emb    /= pqBase (lhSrc (fibMap ml))              = Nothing
  | qhTrg emb    /= pqBase (lhSrc (fibMap mr))              = Nothing
  | not (triangleCommutes ml emb mr)                        = Nothing
  | qhSrc anchor /= pqBase (lhSrc (fibMap (rhs kernel)))    = Nothing
  | qhTrg anchor /= pqBase (lhSrc (fibMap ml))              = Nothing
  | not (triangleCommutes (rhs kernel) anchor ml)           = Nothing
  | not (distinctInLhs ml dist)                             = Nothing
  | otherwise = Just (MultiRule ml mr emb anchor dist)

-- | Attach multi-rules to a kernel rule.  Replaces any already attached.
withMultiRules :: Rule m t -> [MultiRule m t] -> Rule m t
withMultiRules r ms = r { multiRules = ms }

-- | Smart constructor for an 'AppCond' on a given rule.  The condition graph
-- must extend the rule's __lhs__, type-preservingly.
mkAppCond
  :: (FinMap m, IsTypedGraph t)
  => Rule m t -> TypedGraph m t -> InjHom -> Sign -> Maybe (AppCond m t)
mkAppCond rule g emb sign
  | qhSrc emb /= pqBase (lhSrc (fibMap (lhs rule))) = Nothing
  | qhTrg emb /= pqBase (lhSrc (fibMap g))          = Nothing
  | not (triangleCommutes (lhs rule) emb g)         = Nothing
  | otherwise                                       = Just (AppCond g emb sign)

-- | Attach conditions to a rule, in addition to any already there —
-- notably the unique-outgoing conditions 'mkRule' attaches automatically.
withAppConds :: Rule m t -> [AppCond m t] -> Rule m t
withAppConds r cs = r { appConds = appConds r ++ cs }

-- | The 'Forbid' conditions that state the unique-outgoing-edge constraint:
-- for every edge type the rhs adds out of an lhs node, a match is
-- inadmissible if the host already has an edge of that type out of the node
-- the match sends it to.
--
-- Built from the rule alone — no host needed — as ordinary 'AppCond's, so
-- 'applyExhaustively' enforces the constraint through its admissibility
-- check the same
-- way it enforces every other condition, rather than through a separate
-- hardcoded guard.  One synthetic node and edge per candidate, named
-- disjointly from the lhs's own elements and discarded once the condition is
-- built; a candidate whose edge type is not in the type graph (should not
-- happen for a well-typed rule) contributes no condition rather than erroring.
uniqueOutgoingAppConds
  :: (FinMap m, IsTypedGraph t)
  => TypedGraph m t -> TypedGraph m t -> InjHom -> [AppCond m t]
uniqueOutgoingAppConds l r emb = concatMap mkCond candidates
  where
    lhsBase  = pqBase (lhSrc (fibMap l))
    rhsBase  = pqBase (lhSrc (fibMap r))
    typeBase = tgBase (fibTgt l)
    embObj   = qhObjMap emb
    embArr   = qhArrMap emb

    -- Every rhs edge the embedding does not already account for, paired with
    -- the lhs node it comes out of and its type.  Computed once, against the
    -- rule's own lhs, rather than per host and match.
    candidates =
      [ (lhsSrc, domEdge)
      | (e_rhs, (src_rhs, _)) <- Map.toList (qArrows rhsBase)
      , null (preimage e_rhs embArr)
      , Just lhsSrc <- [listToMaybe (preimage src_rhs embObj)]
      , let domEdge = lhArr (fibMap r) e_rhs
      ]

    freshNode tag = fromJust . listToMaybe $
      [ n | i <- [0 :: Int ..]
      , let n = NodeId (tag ++ show i)
      , not (Set.member n (qObjects lhsBase)) ]
    freshEdge tag = fromJust . listToMaybe $
      [ e | i <- [0 :: Int ..]
      , let e = EdgeId (tag ++ show i)
      , not (Map.member e (qArrows lhsBase)) ]

    mkCond (lhsSrc@(NodeId srcTag), domEdge@(EdgeId typeTag)) =
      case Map.lookup domEdge (qArrows typeBase) of
        Nothing           -> []
        Just (_, tgtType) ->
          let tag    = "unique-outgoing:" ++ srcTag ++ ":" ++ typeTag ++ ":"
              freshN = freshNode tag
              freshE = freshEdge tag
              acLax  = extendWithEdge freshE lhsSrc freshN domEdge
                         (extendWithNode freshN tgtType (fibMap l))
              gb     = pqBase (lhSrc acLax)
              embM   = do
                plain <- mkQuiverHom lhsBase gb
                           (fromList [ (n, n) | n <- Set.toList (qObjects lhsBase) ]
                              :: PlainMap NodeId NodeId)
                           (fromList [ (e, e) | e <- Map.keys (qArrows lhsBase) ]
                              :: PlainMap EdgeId EdgeId)
                mkInjQuiverHom plain
          in case (mkTypedGraph acLax (fibTgt l), embM) of
               (Just g, Just emb') -> [AppCond g emb' Forbid]
               _                   -> []

triangleCommutes :: FinMap m => TypedGraph m t -> InjHom -> TypedGraph m t -> Bool
triangleCommutes l emb r =
  commutes [toPlainHom emb, toPlainHom (toStrictHom (fibMap r))]
           [toPlainHom (toStrictHom (fibMap l))]

distinctInLhs :: TypedGraph m t -> DistinctConstraints -> Bool
distinctInLhs l (PQR.DistinctConstraints m) =
  all (`Set.member` qObjects (pqBase (lhSrc (fibMap l)))) (Map.keys m)

-- ---------------------------------------------------------------------------
-- Match

type Match = Hom

-- ---------------------------------------------------------------------------
-- Closure (public)

-- | Apply a list of rules in a single pass: each rule is applied exhaustively
-- before the next rule starts, but the whole sequence runs only once.
-- The ISA preorder for subtype-aware matching is read from @tgPreorder (fibTgt host)@.
applyRules
  :: (FinMap m, IsTypedGraph t)
  => [Rule m t]
  -> FiberedTypedGraph t
  -> Either String (FiberedTypedGraph t)
applyRules rules host = fst <$> applyRulesLogged rules host

-- | 'applyRules', also returning __what fired and where__, in firing order.
--
-- The graph is identical to what 'applyRules' returns; only the provenance is
-- extra.  A caller deriving a fact /about/ a created element — how many
-- instances it stands for, what its edges mean — reads it from the 'Amalgam'
-- rather than reconstructing the rule's role bindings from the finished graph.
applyRulesLogged
  :: (FinMap m, IsTypedGraph t)
  => [Rule m t]
  -> FiberedTypedGraph t
  -> Either String (FiberedTypedGraph t, [Amalgam m t])
applyRulesLogged rules host =
  runFresh (initFresh host) $ foldM step (host, []) rules
  where
    step (h, acc) r = do
      (h', as) <- applyExhaustively r h
      pure (h', acc ++ as)

-- | Apply a list of rules exhaustively to global fixpoint.
-- Termination is guaranteed for addition-only rules over finite type graphs
-- that fire at most once at a match, which 'closureRules' makes of any rules.
closure
  :: (FinMap m, IsTypedGraph t)
  => [Rule m t]
  -> FiberedTypedGraph t
  -> Either String (FiberedTypedGraph t)
closure rules host = fst <$> closureLogged rules host

-- | 'closure', also returning __what fired and where__, in firing order across
-- every pass.  See 'applyRulesLogged'.
closureLogged
  :: (FinMap m, IsTypedGraph t)
  => [Rule m t]
  -> FiberedTypedGraph t
  -> Either String (FiberedTypedGraph t, [Amalgam m t])
closureLogged rules host = do
  (host', as) <- applyRulesLogged rules host
  if pqBase (lhSrc (fibMap host')) == pqBase (lhSrc (fibMap host))
    then Right (host', as)
    else do
      (host'', as') <- closureLogged rules host'
      pure (host'', as ++ as')

-- | __The rules as a closure applies them.__  Every rule fires at most once at
-- a match, and every fold is a rule of its own.
--
-- A rule that creates a node, as a threat rule does, would otherwise fire
-- again at the match it has already fired at, and a closure would not stop.  So
-- each rule is given the condition that its own right-hand side must not
-- already extend the match: a match whose additions are all present is not a
-- match to fire at.  A fold is a rule over the kernel's right-hand side, so it
-- finds the threat that exists and adds what one more instance of its role
-- brings, whenever that instance appears and not only when the kernel fires.
-- It is not given the unique-outgoing condition a kernel has, because a fold
-- adds one edge of a type for every instance it gathers.
--
-- What a closure then reaches does not depend on the order of the rules, because
-- every rule only adds and each match is used once: it is the least graph closed
-- under all of them.  Checked by
-- @closure\/THE-RESULT-DOES-NOT-DEPEND-ON-THE-ORDER-OF-THE-RULES@ in
-- "Test.Spyderisk.GenerateSpec".
closureRules :: (FinMap m, IsTypedGraph t) => [Rule m t] -> [Rule m t]
closureRules = concatMap one
  where
    one r = fireOnce (r { multiRules = [] }) : map (foldRule r) (multiRules r)

    foldRule r m = fireOnce r
      { lhs = mLhs m, rhs = mRhs m, embedding = mEmbedding m
      , distinct = mDistinct m, multiRules = [], appConds = [] }

    fireOnce r = case mkAppCond r (rhs r) (embedding r) Forbid of
      Just c  -> withAppConds r [c]
      Nothing -> r

-- ---------------------------------------------------------------------------
-- Rule application

-- | Where each element of the rhs pattern landed in the host after a firing.
--
-- Elements in the image of the rule's embedding land where the match already
-- put them; the added ones land on the fresh elements just created.  This is
-- the __comatch__ @rhs → H@, and it is what a 'MultiRule' anchors against.
data Comatch = Comatch
  { comatchNodes :: Map.Map NodeId NodeId
  , comatchEdges :: Map.Map EdgeId EdgeId
  }

-- | __One firing of one pattern__: the pattern that fired, where each of its
-- elements landed, and which of those landings are new.
--
-- A caller that needs to know what a rule /meant/ by a firing — which host
-- element played which pattern role, and which elements the firing brought
-- into existence — reads it here rather than trying to recover it from the
-- rewritten graph afterwards.  The pattern is carried alongside the 'Comatch'
-- because the two are only useful together: the comatch's keys are pattern
-- elements, and their types are in the pattern.
--
-- A rule is addition-only, so 'fCreatedNodes' splits the comatch's image in
-- two: a host node is either one the match found or one this firing added.
data Firing m t = Firing
  { fPattern     :: TypedGraph m t
    -- ^ the rhs that fired, whose elements are the 'Comatch' keys
  , fComatch     :: Comatch
    -- ^ where each of them landed in the host
  , fCreatedNodes :: Set NodeId
    -- ^ the host nodes this firing added
  , fCreatedEdges :: Set EdgeId
    -- ^ the host edges this firing added
  }

-- | __One kernel firing, with the fold firings amalgamated onto it.__
--
-- An ordinary rule has no folds and gives @'aFolds' = []@.  For an amalgamated
-- rule the kernel fired once and each 'MultiRule' fired once per match
-- extending it, which is exactly the grouping a caller wants: everything in
-- 'aFolds' is /about/ the element 'aKernel' created.
data Amalgam m t = Amalgam
  { aKernel :: Firing m t
  , aFolds  :: [Firing m t]
  }

-- | Fire an addition-only rule, given its rhs and embedding directly rather
-- than a whole 'Rule' — so that 'MultiRule's can reuse it.
applyAt
  :: (FinMap m, IsTypedGraph t)
  => TypedGraph m t -> InjHom -> Match -> FiberedTypedGraph t
  -> Fresh ( FiberedTypedGraph t
           , [(NodeId, NodeId)]
           , [(EdgeId, (EdgeId, NodeId, NodeId))]
           , Comatch )
applyAt rhsTG emb m host = do
  (nodeMap, edgeMap) <- normalize abstractPO
  -- A host element kept its own ID; only an added one was renamed.
  let resolve (Left n)  = n
      resolve (Right n) = nodeMap Map.! n
  let newNodes = [ (lhObj rhsTyping b, n) | (b, n) <- Map.toList nodeMap ]
  let rightArrows = Map.fromList [ (b, st) | (Right b, st) <- Map.toList (qArrows abstractPO) ]
  let newEdges = [ (lhArr rhsTyping b, (e, resolve s', resolve t'))
                 | (b, e) <- Map.toList edgeMap
                 , let (s', t') = rightArrows Map.! b ]
  let hom1   = foldl (\acc (τ, n)         -> extendWithNode n τ acc)       (fibMap host) newNodes
  let newHom = foldl (\acc (τ, (e, s, t)) -> extendWithEdge e s t τ acc)   hom1         newEdges
  -- Every rhs element has an image: injBN sends it either to a host element
  -- the match picked (Left) or to one of the fresh ones (Right), and both are
  -- keys of nodeMap by construction of the pushout.
  let resolveE (Left e)  = e
      resolveE (Right e) = edgeMap Map.! e
  let comatch = Comatch
        (Map.fromList [ (b, resolve  (injBN b)) | b <- Set.toList (qObjects rhsBase) ])
        (Map.fromList [ (b, resolveE (injBE b)) | b <- Map.keys  (qArrows  rhsBase) ])
  -- qhTrg (toStrictHom newHom) == tgBase (fibTgt host) by construction
  return (fromJust (mkTypedGraph newHom (fibTgt host)), newNodes, newEdges, comatch)
  where
    (abstractPO, injBN, injBE) = abstractPushout emb m
    rhsTyping                  = fibMap rhsTG
    rhsBase                    = pqBase (lhSrc rhsTyping)

applyRule
  :: (FinMap m, IsTypedGraph t)
  => Rule m t -> Match -> FiberedTypedGraph t
  -> Fresh ( FiberedTypedGraph t
           , [(NodeId, NodeId)]
           , [(EdgeId, (EdgeId, NodeId, NodeId))]
           , Comatch )
applyRule rule = applyAt (rhs rule) (embedding rule)

applyExhaustively
  :: (FinMap m, IsTypedGraph t)
  => Rule m t -> FiberedTypedGraph t
  -> Fresh (FiberedTypedGraph t, [Amalgam m t])
applyExhaustively rule host = go host queue0
  where
    order    = tgPreorder    (fibTgt host)
    arrOrder = tgArrPreorder (fibTgt host)
    lhsTyp = toStrictHom (fibMap (lhs rule))
    queue0 = PQR.findAllMatches lhsTyp (distinct rule) order arrOrder
               (toStrictHom (fibMap host))

    -- Every condition, read according to its sign.  The seed is the match
    -- itself, composed into the condition's own pattern.
    admissible h m = all ok (appConds rule)
      where
        ok c = case acSign c of
                 Forbid  -> null (extensions c)
                 Require -> not (null (extensions c))
        extensions c =
          PQR.findMatchesExtending
            (toStrictHom (fibMap (acGraph c))) (distinct rule) order arrOrder
            (toStrictHom (fibMap h))
            (fromList [ (qhObj (acEmbedding c) n, qhObj m n)
                      | n <- Set.toList (qObjects (pqBase (lhSrc (fibMap (lhs rule))))) ]
               :: PlainMap NodeId NodeId)
            (fromList [ (qhArr (acEmbedding c) e, qhArr m e)
                      | e <- Map.keys (qArrows (pqBase (lhSrc (fibMap (lhs rule))))) ]
               :: PlainMap EdgeId EdgeId)

    go h []       = pure (h, [])
    go h (m : ms)
      | not (admissible h m) = go h ms
      | otherwise = do
          (h1, ns1, es1, comatch) <- applyRule rule m h
          (h2, ns2, es2, folds) <- foldM (fold comatch) (h1, ns1, es1, []) (multiRules rule)
          let newNodeIds = Set.fromList [n | (_,        n      ) <- ns2]
          let newEdgeIds = Set.fromList [e | (_, (e, _, _)) <- es2]
          let newMatches = PQR.findNewMatches lhsTyp (distinct rule) order arrOrder
                             (toStrictHom (fibMap h2)) newNodeIds newEdgeIds
          let here = Amalgam (mkFiring (rhs rule) comatch ns1 es1) folds
          (h3, rest) <- go h2 (ms ++ newMatches)
          pure (h3, here : rest)

    -- One multi-rule, anchored to the kernel firing that just happened.
    --
    -- The multi-matches are enumerated ONCE, against the host as it stands
    -- here, and each is then fired.  They are not re-derived as the
    -- amalgamation proceeds: the fold is over what matched at the kernel
    -- firing.  The unique-outgoing 'Forbid' conditions 'mkRule' attaches to
    -- an ordinary rule — which are what stop it re-firing at a match it has
    -- already served — are a 'Rule' concept and a 'MultiRule' has no
    -- 'appConds' of its own, so they are deliberately not checked here,
    -- since "several additions of the same type out of the created element"
    -- is the whole intent.  Termination comes from the match list being
    -- finite and consumed, not from a guard.
    --
    -- Firing one multi-match only adds to the host, so the matches found
    -- before it remain matches after it.
    fold comatch (h, ns, es, fs) mr = foldM step (h, ns, es, fs) matches
      where
        anchorN = qhObjMap (mKernel mr)
        anchorE = qhArrMap (mKernel mr)
        seedN   = fromList [ (qhObj (mKernel mr) b, hn)
                           | (b, hn) <- Map.toList (comatchNodes comatch)
                           , member b anchorN ] :: PlainMap NodeId NodeId
        seedE   = fromList [ (qhArr (mKernel mr) b, he)
                           | (b, he) <- Map.toList (comatchEdges comatch)
                           , member b anchorE ] :: PlainMap EdgeId EdgeId
        matches = PQR.findMatchesExtending
                    (toStrictHom (fibMap (mLhs mr))) (mDistinct mr) order arrOrder
                    (toStrictHom (fibMap h)) seedN seedE
        step (h', ns', es', fs') mm = do
          (h'', ns'', es'', cm') <- applyAt (mRhs mr) (mEmbedding mr) mm h'
          pure ( h'', ns' ++ ns'', es' ++ es''
               , fs' ++ [mkFiring (mRhs mr) cm' ns'' es''] )

-- | A 'Firing' from what 'applyAt' returned: the created elements are the
-- host-side ones it allocated.
mkFiring
  :: TypedGraph m t -> Comatch
  -> [(NodeId, NodeId)] -> [(EdgeId, (EdgeId, NodeId, NodeId))]
  -> Firing m t
mkFiring pat cm ns es = Firing
  { fPattern      = pat
  , fComatch      = cm
  , fCreatedNodes = Set.fromList [ n | (_, n)         <- ns ]
  , fCreatedEdges = Set.fromList [ e | (_, (e, _, _)) <- es ]
  }
