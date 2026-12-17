{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE PatternSynonyms #-}

-- | __A domain__: the vocabulary a modeller works in, and the rules that
-- expand a model written in it.
--
-- A 'DomainGraph' names asset types, relation types and causal subtypes, and
-- is typed over the fixed schema of "Spyderisk.Model.Core"; its own @IS-A@
-- preorder is what makes subtype-aware matching possible.  A 'DomainModel'
-- bundles that graph with everything that sits beside it:
--
-- @
--   domainGraph        the named types, typed over the core model
--   structuralRules    generation rules over the structural half
--   causalRules        generation rules that add threats and behaviours
--   arityAnnotation    the arity of each asset relation type
--   roleAnnotation     the uniqueness of each involves role
-- @
--
-- The annotations sit beside the graph rather than in it, so the typed-graph
-- machinery of "Math.TypedGraph" stays free of Spyderisk vocabulary.
--
-- == Two rule kinds, and two different reasons each is trustworthy
--
-- A 'StructuralRule' cannot touch a causal node __by construction__: it is
-- typed over 'StructuralDomainGraph', whose schema has no causal node to
-- name, so "the LHS and RHS are all structural" is a fact about the type
-- rather than something checked. A 'CausalRule' cannot avoid the check —
-- its LHS may read structural nodes deliberately, since later rules routinely
-- match what earlier ones created — so 'mkCausalRule' verifies at
-- construction that every node it /adds/, including its multi-rules', is
-- causal.
--
-- == Roles
--
-- The domain says of each role in a causal rule whether it is unique,
-- non-unique or prohibited ('Uniqueness'), and that single statement decides
-- both the shape of the rule ('CausalRule') and, downstream, the arity and
-- population of every edge it generates ("Spyderisk.Model.Generate").
--
-- Checked in "Test.Spyderisk.AmalgamationSpec" and "Test.Spyderisk.GenerateSpec".
module Spyderisk.Model.Domain
  ( -- * Graph types
    DomainGraph
    -- * The two halves, genuinely typed apart
  , StructuralDomainGraph
  , CausalDomainGraph
    -- * The typing morphism, in sorted identifiers
  , domainNodeType
  , domainEdgeType
    -- * Rule types
  , ModelRule
  , StructuralRule, getStructuralRule, mkStructuralRule
  , CausalRule,     getCausalRule,     mkCausalRule
    -- * Arity annotations (cardinality vocabulary from "Spyderisk.Vocab.Cardinality")
  , Cardinality(..)
  , Arity(..)
  , pattern OneToOne, pattern OneToMany, pattern ManyToOne, pattern AnyAny
  , reverseArity
  , AssetRelationNodes
  , ArityAnnotation
  , lookupRelationArity
    -- * Role uniqueness (annotations on @involves@ edges)
  , Uniqueness(..)
  , RoleAnnotation
  , uniquenessOf
    -- * Rule well-formedness for generation
  , RuleDefect(..)
  , causalRuleDefects
    -- * What a rule says about its roles
  , RuleRoles(..)
  , ruleRoles
    -- * Domain model
  , DomainModel(..)
  , mkDomainModel
    -- * Concreteness check
  , isConcrete
  ) where

import Control.Monad (guard)
import Data.List (nub, sort)
import Data.Maybe (listToMaybe)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.TypedGraph
import Math.TypedGraph.Union (Connector(..), ConnectorEnd(..), union, widen)
import Math.TypedGraph.Rewrite
import Math.Preorder (Preorder, isLeaf)
import Math.PQuiver (isValidLaxHom, refinesEndpoints)
import Spyderisk.Vocab.Cardinality
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..))
import Spyderisk.Model.Core

-- ---------------------------------------------------------------------------
-- Graph types

-- | A domain graph: names for asset types and causal subtypes, typed over the core model.
type DomainGraph = SimpleTypedGraph CoreModel

-- | __The core kind of a domain node.__  The domain graph is typed over the
-- core model, and this is that typing morphism read at 'Nid': the upper step of
-- the chain @System -> Domain -> Core@, whose lower step is
-- 'Spyderisk.Model.System.systemNodeType'.
--
-- \(O(\log n)\), one lookup in the typing morphism.
-- | __Generalised beyond 'DomainGraph'__: reads only the graph's own typing
-- morphism, so it reads 'Spyderisk.Model.Domain.CausalDomainGraph' or
-- 'Spyderisk.Model.Domain.StructuralDomainGraph' exactly as it reads the full
-- domain graph — every one of them is a 'SimpleTypedGraph', differing only in
-- @t@. This is what lets 'Spyderisk.Infer.Solver.Translate.toNetwork' read
-- core kinds off a 'Spyderisk.Model.System.CausalModel' without ever naming
-- 'DomainGraph'.
domainNodeType :: TypedGraph PlainMap t -> Nid 'Domain -> Nid 'Core
domainNodeType dg = Nid . lhObj (fibMap dg) . unNid

-- | __The core kind of a domain edge.__  See 'domainNodeType'.
domainEdgeType :: TypedGraph PlainMap t -> Eid 'Domain -> Eid 'Core
domainEdgeType dg = Eid . lhArr (fibMap dg) . unEid

-- ---------------------------------------------------------------------------
-- Arity annotations

-- 'Cardinality', 'Arity' and the flat pattern synonyms come from
-- "Spyderisk.Vocab.Cardinality" — the arity of an AssetRelation is the same 'Arity' the
-- inference gate uses for edge multiplicity.  A 1-to-many relation dilutes
-- likelihood; a many-to-1 concentrates it.

-- | Phantom type marking the annotation domain for AssetRelation nodes.
data AssetRelationNodes

instance AnnotationDomain AssetRelationNodes where
  type DomainCtx AssetRelationNodes = DomainGraph
  isMemberOf dg n = Nid (lhObj (fibMap dg) n) == assetRelationTypeNode

-- | Map from AssetRelation node IDs in a domain graph to their relation arity.
type ArityAnnotation = NodeAnnotation AssetRelationNodes Arity

-- | Look up the arity of an AssetRelation node.
lookupRelationArity :: Nid 'Domain -> ArityAnnotation -> Maybe Arity
lookupRelationArity nid ann = Map.lookup (unNid nid) (annValues ann)

-- | The structural half of a domain: asset types and their relations, typed
-- over 'StructuralCoreModel'. A domain author declares this directly; a
-- 'DomainModel'\'s own 'domainGraph' is the 'Math.TypedGraph.Union.union' of
-- this and 'CausalDomainGraph'.
type StructuralDomainGraph = SimpleTypedGraph StructuralCoreModel

-- | The causal half: the causal entity types a domain names, and the causal
-- relations between them, typed over 'CausalCoreModel'.
type CausalDomainGraph = SimpleTypedGraph CausalCoreModel

-- ---------------------------------------------------------------------------
-- Rule types

-- | A rule operating on model-level graphs typed over the domain graph.
type ModelRule = Rule PlainMap DomainGraph

-- | A rule that cannot name a causal node, because it is typed over
-- 'StructuralDomainGraph' rather than the full domain schema.
newtype StructuralRule = StructuralRule
  { getStructuralRule :: Rule PlainMap StructuralDomainGraph
    -- ^ The rule, typed apart from a causal rule by construction.
  }

-- | A rule whose LHS contains only structural nodes, and whose added nodes
-- (RHS minus the embedding of LHS) are all causal.
-- Constructed only via 'mkCausalRule'.
--
-- == Roles, and which of them are folded
--
-- A generation rule's pattern variables are its __roles__, and the domain says
-- of each whether it is __unique__ or __non-unique__.  That distinction lands
-- here as the split between the kernel rule and its
-- 'Math.TypedGraph.Rewrite.MultiRule's, which is a purely structural notion in
-- the rewriting layer and carries none of this vocabulary:
--
-- * a __unique__ role is part of the generated threat's identity, so distinct
--   bindings give distinct threats — it belongs to the __kernel__ rule;
-- * a __non-unique__ role is folded: for one binding of the unique roles,
--   /every/ instance filling it contributes to the /one/ threat — it belongs
--   to a __multi-rule__.  "Zero or more", so an empty fold is legal;
-- * a __prohibited__ role negates the weakness if anything fulfils it — it is
--   a 'Math.TypedGraph.Rewrite.Forbid' application condition.
--
-- Uniqueness is independent of population: an all-singleton model needs the
-- fold just as much.
newtype CausalRule = CausalRule
  { getCausalRule :: ModelRule   -- ^ The checked rule.
  }

-- | __Wrap a rule as a structural rule.__ No check is made — none is needed:
-- a @'Rule' 'PlainMap' 'StructuralDomainGraph'@ is typed over a schema with no
-- causal node in it at all, so "the LHS and RHS are all structural" is a fact
-- about the type, not a predicate over a value. This is what "Spyderisk.Model.Domain"'s
-- module header calls moving the check from a runtime predicate to a type.
mkStructuralRule :: Rule PlainMap StructuralDomainGraph -> StructuralRule
mkStructuralRule = StructuralRule

-- | Validate and wrap a rule as a causal rule.
-- Fails unless every added node (in RHS but not in the image of the embedding)
-- types to a causal core model node.  The LHS may contain any mix of structural and
-- causal nodes — later rules routinely pattern-match on nodes added by earlier rules.
-- The check covers the rule's 'multiRules' as well: a fold may add nodes, and
-- they are as much a causal-model addition as the kernel's.
mkCausalRule :: DomainGraph -> ModelRule -> Maybe CausalRule
mkCausalRule dg rule
  | allAddedCausal = Just (CausalRule rule)
  | otherwise      = Nothing
  where
    schemaKind tg ni = Nid (lhObj (fibMap dg) (lhObj (fibMap tg) ni))
    added l r emb =
      let lhsImages = Set.map (qhObj emb) (qObjects (pqBase (lhSrc (fibMap l))))
      in  Set.difference (qObjects (pqBase (lhSrc (fibMap r)))) lhsImages
    causalAdditions l r emb =
      all (isCausalNode . schemaKind r) (Set.toList (added l r emb))
    allAddedCausal =
      causalAdditions (lhs rule) (rhs rule) (embedding rule)
        && all (\mr -> causalAdditions (mLhs mr) (mRhs mr) (mEmbedding mr))
               (multiRules rule)

-- ---------------------------------------------------------------------------
-- Role uniqueness

-- | Whether a generation rule distinguishes the instances filling a role, or
-- folds over them.  See 'CausalRule' for what the distinction /means/.
-- A role is fulfilled by one asset per threat, by zero or more, or by none
-- at all.
data Uniqueness
  = UniqueRole      -- ^ one asset per threat; part of the threat's identity
  | NonUniqueRole   -- ^ __zero or more__ per threat; folded over
  | ProhibitedRole  -- ^ zero: fulfilling it negates the weakness
  deriving (Eq, Ord, Show)

-- | Which roles a threat type distinguishes, keyed by the domain's @involves@
-- edge — of which each threat type has exactly one per role, so the edge /is/
-- the role.
--
-- Unlisted means 'UniqueRole': a rule that says nothing distinguishes every
-- binding, which is both the conservative reading and what every rule did
-- before folds existed.
type RoleAnnotation = Map.Map (Eid 'Domain) Uniqueness

-- | The uniqueness of the role an @involves@ edge names.
uniquenessOf :: RoleAnnotation -> Eid 'Domain -> Uniqueness
uniquenessOf ann e = Map.findWithDefault UniqueRole e ann

-- ---------------------------------------------------------------------------
-- Rule well-formedness for generation

-- | __A causal rule from which no population could be derived__, and why.
--
-- Both defects are about the rule's own pattern, so they are settled once here
-- rather than rediscovered at every firing.  Node identifiers name /pattern/
-- nodes, not model nodes: this is a statement about the rule.
data RuleDefect
  = RuleCyclicRoles (Nid 'Pattern) [Nid 'Pattern]
    -- ^ threat, and the unique roles whose pattern relations form a cycle.
  | RuleUnreachableRole (Nid 'Pattern) (Nid 'Pattern)
    -- ^ threat, folded role: no pattern relation joins it to any unique role.
  deriving (Eq, Ord, Show)

-- | __Can a population ever be derived from this rule?__
--
-- A threat class stands for one instance per tuple of its unique roles, and
-- "Spyderisk.Model.Generate" counts those tuples as a product along the pattern
-- relations joining the roles.  That requires two things of the pattern:
--
-- [a forest]
--     The unique roles, joined by the relations between them, must contain no
--     cycle.  A cycle makes the tuple count depend on a correlation no model
--     states, and the product is not well defined.
--
-- [a reachable fold]
--     Every folded role must be joined by some relation to some unique role,
--     or how many of it one threat sees is unstated.
--
-- Both are properties of the rule, so a rule that fails either can never be
-- generated from, whatever model it is run against.
--
-- __This does not make generation total.__  It is necessary and not sufficient:
-- the condition generation actually evaluates is about the /bound/ roles, and
-- two distinct pattern roles may bind to the same asset class unless the rule
-- forbids it with a 'Math.TypedGraph.Rewrite.DistinctConstraints'.  A firing
-- can therefore still be underivable from a rule that passes here, which is why
-- 'Spyderisk.Model.Generate.GenerateError' keeps its own cases.  What this buys
-- is that a malformed /rule/ is reported as a rule, before any model exists.
--
-- Checked in "Test.Spyderisk.GenerateSpec".
causalRuleDefects :: DomainGraph -> RoleAnnotation -> ModelRule -> [RuleDefect]
causalRuleDefects dg roles r = nub (concatMap patternDefects patterns)
  where
    -- Each multi-rule's rhs contains the kernel's, through the anchor, so the
    -- folds see every role; a rule with no folds has only its kernel.
    patterns = case multiRules r of
      [] -> [rhs r]
      ms -> map mRhs ms

    patternDefects pat = concatMap forThreat threats
      where
        nodes :: [Nid 'Pattern]
        nodes = map Nid (Set.toList (qObjects (pqBase (lhSrc (fibMap pat)))))

        edges :: [(Eid 'Pattern, (Nid 'Pattern, Nid 'Pattern))]
        edges = [ (Eid e, (Nid s, Nid t))
                | (e, (s, t)) <- Map.toList (qArrows (pqBase (lhSrc (fibMap pat)))) ]

        coreN :: Nid 'Pattern -> Nid 'Core
        coreN n = Nid (lhObj (fibMap dg) (lhObj (fibMap pat) (unNid n)))

        coreE :: Eid 'Pattern -> Eid 'Core
        coreE e = Eid (lhArr (fibMap dg) (lhArr (fibMap pat) (unEid e)))

        domE :: Eid 'Pattern -> Eid 'Domain
        domE  e = Eid (lhArr (fibMap pat) (unEid e))

        threats = [ n | n <- nodes, coreN n == threatNode ]

        rolesOf t u =
          [ a | (e, (s, a)) <- edges, coreE e == involvesEdge, s == t
              , uniquenessOf roles (domE e) == u ]

        -- The pattern's asset relations, as unordered pairs of role nodes.
        relations =
          [ (s, t)
          | rn <- nodes, coreN rn == assetRelationTypeNode
          , Just s <- [via rn assetRelationSrcEdge]
          , Just t <- [via rn assetRelationTrgEdge] ]
        via rn ce = listToMaybe [ t | (e, (s, t)) <- edges, s == rn, coreE e == ce ]

        joined x y = any (\(s, t) -> (s == x && t == y) || (s == y && t == x)) relations

        forThreat t = cyclic ++ unreachable
          where
            us = rolesOf t UniqueRole
            ns = rolesOf t NonUniqueRole

            unreachable =
              [ RuleUnreachableRole t a | a <- ns, not (any (`joined` a) us) ]

            cyclic = go us
              where
                go [] = []
                go (a : as) =
                  let comp  = component [a] [a]
                      links = [ () | u <- comp, v <- comp, u < v, joined u v ]
                      rest  = go (filter (`notElem` comp) as)
                  in  if length links > length comp - 1
                        then RuleCyclicRoles t comp : rest
                        else rest

                component seen []       = seen
                component seen (x : xs) =
                  let next = [ y | y <- us, y `notElem` seen, joined x y ]
                  in  component (seen ++ next) (xs ++ next)

-- ---------------------------------------------------------------------------
-- What a rule says about its roles

-- | __The roles of a domain's threat rules, and what each belongs to.__
--
-- A rule's pattern names its roles (the @involves@ edge types out of the
-- threat) and says, for every cause and effect, which node has the property
-- and so which role it belongs to.  That is a fact about the rule, the same at
-- every firing, so it is read once from the patterns and does not have to be
-- kept on every edge a firing makes.
data RuleRoles = RuleRoles
  { causeRole   :: Map.Map (Eid 'Domain) (Eid 'Domain)
    -- ^ for each @causedBy@, @triggeredBy@ and @induces@ edge type, the
    -- @involves@ edge type of the role it belongs to: the role of the node that
    -- has the property, or, for a control strategy, of the nodes that have its
    -- controls (the least of them, if there are several).  An edge type used
    -- for more than one role is absent.
  , threatRoles :: Map.Map (Nid 'Domain) [Eid 'Domain]
    -- ^ for each threat type, the roles its rules declare, in order.
  }
  deriving (Eq, Show)

-- | __The roles the domain's causal rules declare, and what belongs to each.__
--
-- Read from the right-hand side of every pattern of every causal rule, folds
-- included.  An edge type that the rules attach to more than one role is not
-- in the map, so that the answer does not depend on the order of the rules and
-- a rule that wants its edges placed gives each role its own edge type.
--
-- \(O(r \cdot (n+e)^2)\) for \(r\) rules of \(n\) nodes and \(e\) edges; rules are
-- small and the result is computed once per write.
ruleRoles :: DomainModel -> RuleRoles
ruleRoles dm = RuleRoles
    { causeRole   = unambiguous (Map.fromListWith (++) [ (k, [v]) | (k, v) <- concatMap fst perPattern ])
    , threatRoles = Map.map (nub . sort) (Map.fromListWith (++) (concatMap snd perPattern)) }
  where
    dg = domainGraph dm
    perPattern = concatMap (patterns . getCausalRule) (causalRules dm)

    -- An edge type that the rules attach to more than one role says nothing of
    -- the role, so it is left out.
    unambiguous = Map.mapMaybe (\rs -> case nub rs of [r] -> Just r; _ -> Nothing)

    patterns r = map viewOf (case multiRules r of
      [] -> [rhs r]
      ms -> map mRhs ms)
      where
        viewOf pat = (concatMap forThreat threats, [ (domN t, [ domE e | (e, (s, _)) <- edges, coreE e == involvesEdge, s == t ])
                                                | t <- threats ])
          where
            nodes :: [Nid 'Pattern]
            nodes = map Nid (Set.toList (qObjects (pqBase (lhSrc (fibMap pat)))))

            edges :: [(Eid 'Pattern, (Nid 'Pattern, Nid 'Pattern))]
            edges = [ (Eid e, (Nid s, Nid t))
                    | (e, (s, t)) <- Map.toList (qArrows (pqBase (lhSrc (fibMap pat)))) ]

            coreN :: Nid 'Pattern -> Nid 'Core
            coreN n = Nid (lhObj (fibMap dg) (lhObj (fibMap pat) (unNid n)))

            coreE :: Eid 'Pattern -> Eid 'Core
            coreE e = Eid (lhArr (fibMap dg) (lhArr (fibMap pat) (unEid e)))

            domE :: Eid 'Pattern -> Eid 'Domain
            domE e = Eid (lhArr (fibMap pat) (unEid e))

            domN :: Nid 'Pattern -> Nid 'Domain
            domN n = Nid (lhObj (fibMap pat) (unNid n))

            threats = [ n | n <- nodes, coreN n == threatNode ]

            roleOfNode t o = listToMaybe (sort
              [ domE e | (e, (s, a)) <- edges, coreE e == involvesEdge, s == t, a == o ])

            owners tp
              | coreN tp == controlStrategyNode =
                  [ o | (e, (s, ctl)) <- edges, coreE e == hasControlEdge, s == tp
                      , (e', (o, c')) <- edges, coreE e' == hasPropertyEdge, c' == ctl ]
              | otherwise =
                  [ o | (e, (o, c')) <- edges, coreE e == hasPropertyEdge, c' == tp ]

            forThreat t =
              [ (domE e, role)
              | (e, (s, tp)) <- edges, s == t
              , coreE e `elem` [causedByEdge, inducesEdge, triggeredByEdge]
              , Just role <- [listToMaybe (sort [ r' | o <- owners tp, Just r' <- [roleOfNode t o] ])] ]

-- ---------------------------------------------------------------------------
-- Domain model

-- | __A domain model.__ 'structuralGraph' and 'causalGraph' are what a domain
-- author declares — the two halves, each typed over its own core schema
-- ("Spyderisk.Model.Core") — and 'domainGraph' is their
-- 'Math.TypedGraph.Union.union', kept as a field rather than recomputed so
-- that every reader sees exactly the value 'mkDomainModel' validated.
-- 'domainEmbedStructural'\/'domainEmbedCausal' are what
-- 'Math.TypedGraph.Union.widen' needs to move a structural or causal
-- model one level up onto the full domain schema — see
-- "Spyderisk.Model.System".
--
-- ISA subtype relationships are declared on 'structuralGraph' and
-- 'causalGraph' individually, by their own author, and 'union' combines them;
-- retrieve the combined order via @tgPreorder (domainGraph dm)@ exactly as
-- before.
data DomainModel = DomainModel
  { structuralGraph        :: StructuralDomainGraph
  , causalGraph             :: CausalDomainGraph
  , domainEmbedStructural   :: Hom
  , domainEmbedCausal       :: Hom
  , domainGraph             :: DomainGraph
  , arityAnnotation         :: ArityAnnotation
  , roleAnnotation          :: RoleAnnotation
  , structuralRules         :: [StructuralRule]
  , causalRules             :: [CausalRule]
  }

-- | __Smart constructor.__ Widens 'structuralGraph' and 'causalGraph' onto the
-- full core schema (via 'embedStructuralCore'\/'embedCausalCore'), unions them
-- with the domain's own connecting edges — its @hasProperty@\/@involves@
-- instances between named types — and validates the result exactly as before:
-- 'Math.PQuiver.refinesEndpoints' (arrow subtyping refines node subtyping),
-- every @AssetRelation@ node present in the arity annotation, and every causal
-- rule free of 'RuleDefect's.
--
-- __What is no longer checked here, and why.__ 'Math.PQuiver.isValidLaxHom' on
-- the result is not re-checked: 'union' already calls the identical validation
-- internally and fails before returning if it does not hold, so a 'DomainModel'
-- this function returns satisfies it by construction. Nor is a structural
-- rule's own well-formedness — a 'Rule' typed over 'StructuralDomainGraph'
-- cannot name a causal node at all, so 'mkStructuralRule' is now a bare
-- wrapper; see "Spyderisk.Model.Domain"'s module header.
mkDomainModel
  :: StructuralDomainGraph
  -> CausalDomainGraph
  -> [Connector]
  -> ArityAnnotation
  -> RoleAnnotation
  -> [Rule PlainMap StructuralDomainGraph]
  -> [ModelRule]
  -> Maybe DomainModel
mkDomainModel sg cg connectors ann roles sRules cRules = do
  wideS <- widen embedStructuralCore anchoredCore sg
  wideC <- widen embedCausalCore     anchoredCore cg
  (dg, embedS, embedC) <- union wideS wideC connectors
  let h = fibMap dg
      relNodes = Set.filter (\n -> Nid (lhObj h n) == assetRelationTypeNode)
                   (qObjects (pqBase (lhSrc h)))
  guard (refinesEndpoints (lhSrc h))
  guard (all (\n -> Map.member n (annValues ann)) (Set.toList relNodes))
  guard (all (null . causalRuleDefects dg roles) cRules)
  cRules' <- mapM (mkCausalRule dg) cRules
  return DomainModel
    { structuralGraph      = sg
    , causalGraph           = cg
    , domainEmbedStructural = embedS
    , domainEmbedCausal     = embedC
    , domainGraph           = dg
    , arityAnnotation       = ann
    , roleAnnotation        = roles
    , structuralRules       = map mkStructuralRule sRules
    , causalRules           = cRules'
    }

-- ---------------------------------------------------------------------------
-- Concreteness

-- | A model graph is @concrete@ with respect to a domain model iff every
-- model node is typed to a leaf domain node — one with no subtypes in the
-- domain ISA preorder.
--
-- __It is a property of a model, not an invariant of the machinery.__  A
-- domain may leave a supertype inhabitable, and the spaces domain does: the
-- reference model instantiates @Boundary@, @PublicSpace@ and @with@ directly
-- while each has a subtype, so it is not concrete.  Nothing enforces
-- concreteness and no rule application requires it — matching is lax, so a
-- pattern typed to a supertype matches an instance typed below it either way.
-- Measured by @subtype\/AN-ABSTRACT-PATTERN-FIRES-ON-A-CONCRETE-INSTANCE@ in
-- "Test.Spyderisk.ArrowSubtypingSpec", which also checks that a firing adds no
-- abstractly-typed node of its own.
-- | __Generalised beyond 'FiberedTypedGraph' 'DomainGraph'__: reads only the
-- checked model's own typing morphism against the domain's ISA preorder, so
-- this reads a narrow model exactly as it reads a full one.
isConcrete :: DomainModel -> FiberedTypedGraph t -> Bool
isConcrete dm mg = all isLeafType (Set.toList (qObjects (pqBase (lhSrc (fibMap mg)))))
  where
    order      = tgPreorder (domainGraph dm)
    isLeafType n = isLeaf order (lhObj (fibMap mg) n)
