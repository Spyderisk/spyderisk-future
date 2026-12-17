{-# LANGUAGE DataKinds #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | __Running the domain's rules, and deriving what they create.__
--
-- Both modelling steps of the pipeline are here.  Each applies a set of the
-- domain's rules and, at every firing, derives what that firing created: how
-- to count a new class (its 'PopRecipe'), and — for a causal edge — which
-- wirings it permits (its 'Spyderisk.Model.Arity.CausalArities').
--
-- @
--   generateStructuralModel   tangible   -> structural   structural rules
--   generateCausalModel       structural -> causal       causal rules
-- @
--
-- 'Spyderisk.Likelihood.Input.Grounding.groundWith' evaluates the recipes, and
-- is not here: a recipe is a statement of the model, and evaluating one takes
-- a population type the model does not name.
--
-- The graphs these produce are exactly
-- 'Spyderisk.Model.System.applyStructuralRules' and
-- 'Spyderisk.Model.System.applyCausalRules'; the recipes and the arities are
-- what these add.
--
-- == Neither step reads a population
--
-- Neither takes a 'Spyderisk.Likelihood.Input.Grounding.Grounding', and
-- neither is polymorphic in a population type.  What a firing records is how
-- the class it created is /counted/ — the roles it matched, and the arity of
-- each relation joining them — and both of those are statements of the model.
-- 'Spyderisk.Likelihood.Input.Grounding.groundWith' evaluates those recipes
-- against the modeller's tangible populations, at whatever
-- 'Spyderisk.Vocab.Population.Population' the caller reads the model through.
--
-- 'tupleCount' /is/ polymorphic in the population, and this module runs it at
-- one scale: 'Spyderisk.Vocab.Cardinality.Cardinality', to derive what a
-- wiring permits.  See the next section.
--
-- This is what makes the population an annotation and the model not: the same
-- generated model grounds at @Int@, at 'Spyderisk.Likelihood.Impl.Value.Ordinal.Opop' or at
-- 'Spyderisk.Vocab.Cardinality.Cardinality', and a class's population may be
-- restated without regenerating anything.
--
-- == Derived at the firing
--
-- A rule fires at a match, and the match says which asset class played which
-- role.  A created class stands for one instance per distinct tuple of the
-- roles that identify it, so its population is a product over exactly those
-- bindings.  The relations joining two roles are in the rule's own pattern, so
-- whether they form a tree is a property of the /rule/.
--
-- == The arity is a wiring, and is not read off the populations
--
-- An 'Arity' says which wiring the model has, so a firing derives it from
-- the /declared/ arities of the relations it matched and from role uniqueness,
-- and reads no population at all.  The derivation runs at
-- 'Spyderisk.Vocab.Cardinality.Cardinality' — the coarsest population scale —
-- with every class read as large as its relations allow, which is
-- 'permittedAlong'.
--
-- == A role is a slot, not an asset
--
-- A threat's roles are the slots of its rule, each named by the @involves@
-- edge type that fills it.  A slot is filled by an asset, or by the assets a
-- fold gathers, and two slots may be filled by the same asset and stay two
-- slots: in @S.C.SBSmE.3@ the door is one of the exits.  Every cause and
-- effect belongs to one slot, the one that has its property (or, for a control
-- strategy, the controls), and its arity is a function of that slot and of how
-- the pattern joins it to the others.  It never depends on which asset fills
-- the slot, nor on the order in which slots or relations are listed.  A cause
-- or effect whose owner fills no slot is owned by its asset, which joins the
-- roles as a node of the same graph.
--
-- Two quantities decide every causal edge.  For a cause owned by slot \(\rho\):
--
-- [@spread \(\rho\)@]
--     The cardinality of the set of role-tuples containing a __fixed instance
--     of \(\rho\)__: how many threats is one instance of it in?  It is
--     'tupleCount' again, over the unique slots and \(\rho\) as a node of its
--     own, at the permitted fan-outs, rooted at \(\rho\) with its cardinality
--     set to one.  Another unique role that varies for a fixed \(\rho\)
--     multiplies the threats, so an instance of a folded role is shared by the
--     threats that differ in it, even where the declared relation gives each
--     instance one root.
--
-- [@k@]
--     How many instances of \(\rho\) one threat has.  One for a unique slot.
--     For a folded slot, One if the unique slots determine it, that is if the
--     relation from a determined slot to it permits one instance
--     ('determinedBy'), else Many.
--
-- @
--   no owning slot                         OneToOne, local to the threat
--   a cause                                Arity k (spread \(\rho\))
--   an effect                              Arity (spread \(\rho\)) k
-- @
--
-- so a unique role's cause is @Arity One (spread)@ and a unique role's effect
-- is @Arity (spread) One@; a folded role's are @Many@ on the side of its
-- instances, with @AnyAny@ where its instances are shared between threats and
-- @ManyToOne@ (a cause) or @OneToMany@ (an effect) where they tile.  An
-- effect on a folded role is allowed: a threat induces the behaviour of every
-- instance its fold gathers.
--
-- [Checked by]
--     @generate\/ROLES-ARE-SLOTS-a-unique-and-a-folded-role-may-share-an-asset@
--     and @generate\/D4-an-effect-on-a-FOLDED-role-is-wired-like-a-folded-cause-turned-round@
--     in "Test.Spyderisk.GenerateSpec", and
--     @N1 collapsing exchangeable doors into a class does not change what a threat sees@
--     in "Test.Turtle.CorpusSpec", which states a class of three doors and
--     three classes of one door, and requires every threat to see the same
--     causes in both.
--
-- __Arity is invariant under the populations.__  A relation declared
-- 'Spyderisk.Vocab.Cardinality.OneToMany' between two classes holding one
-- instance apiece derives the same causal arities as it does at a hundred:
-- one server /may/ have many clients whether or not it currently has one.
-- What the populations decide is the /number/ that arity is read for, which is
-- 'Spyderisk.Likelihood.Input.Grounding.fanOut' and happens in the calculator;
-- at singleton populations all four arities give one, so that collapse is the
-- calculator's to make and not the generator's.
-- Checked in "Test.Spyderisk.GenerateSpec", and the calculator's
-- half of it in "Test.Infer.ArityInvarianceSpec".
-- 'Spyderisk.Likelihood.Input.Grounding.checkCoherence' is what says whether a given
-- population annotation fits the derived arities.
--
-- == The one shape both steps compute
--
-- Every population derived here is 'tupleCount': a product, along a spanning
-- forest of the pattern's own asset relations, of the roles that identify the
-- created class.  The two steps differ only in which bindings those roles are
-- read from.
--
-- [a structural rule]
--     Its created assets are identified by __every asset the rule matched__.
--     A structural rule has no @involves@ edges and so no role annotation to
--     read: each match of the pattern yields one instance of each asset the
--     rule adds.
--
-- [a threat]
--     One instance per tuple of its __unique roles__ — those the domain's
--     'Spyderisk.Model.Domain.roleAnnotation' does not mark
--     'Spyderisk.Model.Domain.NonUniqueRole'.
--
-- [an asset property]
--     A behaviour, trustworthiness attribute or control is created by a rule
--     whose pattern joins it to its asset by @hasProperty@, so it is as big as
--     that asset.  This is law D5; it needs no special case: it is the
--     general rule above, read for a one-node pattern.
--
-- [a control strategy]
--     A strategy is a statement about the assets that have its controls —
--     "the door is locked", "the space is policed", "the client has TLS on and
--     the server enforces it" — and not about any one threat that relies on it.
--     It is identified by those assets, so it is as many as the distinct
--     combinations of them, and every threat that agrees on them shares it.  A
--     rule that creates one joins it by @hasControl@ to each control, and each
--     control by @hasProperty@ to its asset.  With one control the recipe is
--     the property's: one role, the asset.  With several, the roles are the
--     assets, and the relations the pattern gives between two of them through
--     the threat's other roles are contracted onto them ('contractRelations'),
--     so a client and a server joined by a link are counted as joined.  The
--     recipe is that of the firing that /created/ the strategy, whose pattern
--     has all its controls.  The edges to the threats that rely on it are wired
--     as for any property of those assets, with all the assets held fixed
--     together.
--
--     Each @hasControl@ edge is wired too: one instance of its control for each
--     instance of the strategy where that control's asset determines the
--     strategy's others, and a control instance shared by the strategy
--     instances it takes part in where it does not.  A strategy is the union of
--     its controls, so this decides which control instances each strategy
--     instance reads.
--
--     The laws, checked in "Test.Spyderisk.GenerateSpec":
--
--     [a strategy is one for each combination of its assets' instances]
--         @strategy\/A-STRATEGY-IS-ONE-FOR-EACH-COMBINATION-OF-THE-ASSETS-BEHIND-ITS-CONTROLS@.
--     [each control is wired by whether its asset determines the others]
--         @strategy\/EACH-CONTROL-IS-WIRED-BY-WHETHER-ITS-ASSET-DETERMINES-THE-OTHERS@.
--     [the lift reads the arity generation derived]
--         @translate\/a-control-strategy-reads-the-arity-generation-derived-for-each-control@
--         in "Test.Infer.TranslateSpec".
--
--     A relation arity read as the largest the path permits is an upper bound
--     on the combinations: where two of the assets are joined only through
--     other roles, which pairs of them occur together is a statement the
--     arities cannot make.
--
-- [anything else]
--     A class the rules create with no asset behind it is local to whatever
--     created it, and stands for a 'unit'.
--
-- == What it refuses to guess
--
-- Two of these are also asked of the /rule/, by
-- 'Spyderisk.Model.Domain.causalRuleDefects' when the domain model is built,
-- so a rule no population could ever be derived from is caught once and named
-- as a rule.  That check is necessary and not sufficient: what is evaluated
-- here is about the __bound__ roles, and two distinct pattern roles may bind to
-- the same asset class unless the rule forbids it with a
-- 'Math.TypedGraph.Rewrite.DistinctConstraints'.  So these cases stay.
--
-- [cyclic roles]
--     The tuple count is a product along a /tree/.  A cycle among the roles
--     makes it depend on a correlation the model does not state.
--
-- [two unique roles filled by one asset]
--     A population is a count of tuples of the unique roles' assets, so a
--     pair of unique roles that share an asset would be counted as one.  A rule
--     that can bind two unique roles to one asset must forbid it with a
--     'Math.TypedGraph.Rewrite.DistinctConstraints'.
--
-- [a control strategy whose assets are not the threat's]
--     An asset that has one of the strategy's controls must be a role of every
--     threat that relies on it, or the threat does not determine which instance
--     of the strategy it needs.  Checked by
--     @strategy\/A-CONTROL-ON-A-SPACE-THE-THREAT-DOES-NOT-INVOLVE-IS-REFUSED@.
--
-- [a control strategy on a folded role together with other assets]
--     One threat would rely on one instance of the strategy for each instance
--     the fold gathers, and no arity states that.  A strategy with one asset,
--     on a folded role, is wired as any property of that asset is.
--
-- [a control strategy whose controls the creating firing does not all bind]
--     The strategy is counted from the firing that created it, so that firing
--     must bind the assets of every control the finished model gives it.
--
-- The causal step is checked in "Test.Spyderisk.GenerateSpec", the structural
-- step in "Test.Spyderisk.StructuralSpec"; between them they cover
-- 'tupleCount' at one role and at several.
module Spyderisk.Model.Generate
  ( -- * Generation
    GenerateError(..)
  , generateStructuralModel
  , generateCausalModel
  , generateCausalModelWide
  , generateCausalClosure
  , generateCausalPass
    -- * Moving between the structural-pass and the union, and back
  , widenToSystem
  , widenCausalToSystem
  , narrowToCausal
    -- * The one relation a rule cannot state, quantified
  , deriveUnderminesEdges
    -- * How a created class is counted, without saying at what scale
  , PopRecipe(..)
  , PopRecipes
    -- * The role graph, and the two readings of a relation
  , roleComponents
  , contractRelations
  , cyclicRoles
  , arityAlong
  , permittedAlong
    -- * The one population formula
  , tupleCount
  ) where

import Data.List (nub, nubBy, sort)
import qualified Data.Map.Strict as Map
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Maybe (fromMaybe, isJust, listToMaybe, mapMaybe)

import Spyderisk.Vocab.Cardinality (composeArity)
import Spyderisk.Vocab.Population (Population, ResiduatedMonoid(..))

import Math.TypedGraph
  ( EdgeId(..), NodeId(..), PlainMap, TypedGraph(..), FiberedTypedGraph
  , IsTypedGraph, PQuiver(..)
  , cartesianLift, extendWithEdge, fibMap, getSubgraph, lhObj, lhArr, lhSrc
  , mkSubgraphOf, qObjects, qArrows, tgBase, tgTypeGraph, toFiberedTypedGraph )
import Math.TypedGraph.Union (widen)
import Math.TypedGraph.Rewrite
  ( Amalgam(..), Firing(..), Comatch(..), Rule
  , applyRulesLogged, closureLogged, closureRules )
import Spyderisk.Model.Sort (Sort(..), Nid(..), Eid(..), nidSet)
import Spyderisk.Model.Core
import Spyderisk.Model.Domain
import Spyderisk.Model.Arity
import Spyderisk.Model.System
  ( CausalModel, StructuralModel, SystemModel, TangibleModel
  , systemEdgeType, systemNodeType )

-- ---------------------------------------------------------------------------
-- Errors

-- | What a firing failed to determine, and why.  Each names the class the rule
-- created, so the offending rule and match can be identified.
--
-- 'CyclicRoles' and 'UnreachableRole' also have a rule-level counterpart in
-- 'Spyderisk.Model.Domain.RuleDefect', checked when the domain is built.  These
-- are what survives that check: the same questions asked of the bindings a
-- particular match produced rather than of the pattern.
data GenerateError
  = UniqueRolesShareAsset (Nid 'System) (Nid 'System)
    -- ^ threat, asset: two unique roles are filled by one asset.  A class's
    -- population is a count of tuples of its unique roles' assets, and a pair
    -- of roles that share an asset would be counted as one.
  | CyclicRoles (Nid 'System) [Nid 'System]
    -- ^ created class, and the roles whose relations form a cycle: the tuple
    -- count is not a product along a tree.
  | UnreachableRole (Nid 'System) (Nid 'System)
    -- ^ threat, folded asset: no relation of the rule's pattern joins it to any
    -- unique role, so how many of it one threat sees is unstated.
  | StrategyOwnersDiffer (Nid 'System)
    -- ^ control strategy: the assets behind its controls, as the firing that
    -- created it bound them, are not those of the finished model.  A strategy's
    -- controls must all be added by the firing that creates it.
  | StrategyOwnerNotARole (Nid 'System) (Nid 'System) (Nid 'System)
    -- ^ threat, control strategy, asset: the asset has one of the strategy's
    -- controls and is not a role of the threat that relies on it, so the
    -- threat does not determine which instance of the strategy it needs.
  | StrategyOnFoldedRole (Nid 'System) (Nid 'System)
    -- ^ threat, control strategy: the strategy has controls on several assets,
    -- and one of them is a folded role.  One threat would rely on one instance
    -- of the strategy for each instance the fold gathers, which no arity
    -- states.
  | RewriteFailed String
    -- ^ the rewriting engine refused; this is a malformed rule, not a
    -- malformed model.
  deriving (Eq, Show)

-- | A role of a threat, as the arity derivation sees it: the domain's
-- @involves@ edge type that fills it, so that two roles filled by one asset
-- are two.  A pattern node that fills no role stands for its asset.
type Slot = Either (Nid 'System) (Eid 'Domain)

-- ---------------------------------------------------------------------------
-- The two steps

-- | __Apply the domain's structural rules, deriving as they fire.__
--
-- One 'PopRecipe' per asset the rules created, being the tuple count of the
-- assets its firing matched.  No population is read: the modeller's, which is
-- the only one asserted anywhere in the pipeline, meets these in 'Spyderisk.Likelihood.Input.Grounding.groundWith'.
--
-- __To fixpoint__, like 'Spyderisk.Model.System.applyStructuralRules', because
-- a structural rule may match what an earlier one built.  The recipes come
-- back in firing order, so evaluating them in order gives a rule that matched
-- a created asset the population that asset's own recipe determines.
--
-- Termination is the rules' responsibility, not this function's.  A pass
-- repeats until the graph stops growing, so every rule must stop matching once
-- it has done its work: either because "Math.TypedGraph.Rewrite" refuses it a
-- second outgoing edge of a type it has already added to a matched node, or
-- because a 'Math.TypedGraph.Rewrite.Forbid' condition says what must not
-- already be there.  A rule that creates a node with neither guard grows the
-- model on every pass and does not converge.
generateStructuralModel
  :: DomainModel -> RelationArities -> TangibleModel
  -> Either [GenerateError] (StructuralModel, PopRecipes)
generateStructuralModel dm ras tm =
  case generateWith closureLogged fromStructuralAmalgam dm
         (map getStructuralRule (structuralRules dm)) ras tm of
    Left  es          -> Left es
    Right (m, rs, _)  -> Right (m, rs)

-- | __Apply the domain's causal rules, deriving as they fire.__
--
-- Equivalent to 'Spyderisk.Model.System.applyCausalRules' in the model it
-- produces; the recipes and the arities are what this adds.  Assets get no
-- recipe — they are not created by any firing — so 'Spyderisk.Likelihood.Input.Grounding.groundWith' leaves them at
-- whatever the structural stage gave them.
--
-- __To the closure of the rules.__  Each rule fires once at every match it has,
-- and the passes repeat until nothing new is added, so a rule that needs what
-- another makes finds it in whatever order they are listed
-- ('Math.TypedGraph.Rewrite.closureRules').  The closure is the least model
-- closed under all the rules, so it does not depend on that order.
generateCausalModel
  :: DomainModel -> RelationArities -> StructuralModel
  -> Either [GenerateError] (CausalModel, PopRecipes, CausalArities)
generateCausalModel dm ras sm =
  case generateCausalModelWide dm ras sm of
    Left es -> Left es
    Right (full, rs, cas) -> Right (narrowToCausal dm full, rs, cas)

-- | __As 'generateCausalModel', without narrowing the result.__
--
-- 'generateCausalModel' narrows its result to 'CausalModel' because that is
-- what a caller of the modelling layer's entry points should receive; the
-- structural content the pass read along the way — which asset a threat
-- @involves@, say — is discarded by that narrowing and cannot be recovered
-- from the narrow result afterwards, because narrowing removes it from the
-- graph rather than merely hiding it. A caller that needs both — the causal
-- model /and/ the structural content behind it, for diagnosis or display —
-- uses this instead.
generateCausalModelWide
  :: DomainModel -> RelationArities -> StructuralModel
  -> Either [GenerateError] (SystemModel, PopRecipes, CausalArities)
generateCausalModelWide dm ras sm =
  withUndermines (generateWith (closureLogged . closureRules) fromCausalAmalgam dm
                    (map getCausalRule (causalRules dm)) ras (widenToSystem dm sm))

-- | __Widen a structural-pass model onto the full domain schema.__  A causal
-- rule's left-hand side may read a structural node, so causal generation
-- always runs here, not at 'StructuralDomainGraph'.  Cannot fail for a
-- 'StructuralModel' this library produced: 'mkDomainModel' is what proves
-- 'domainEmbedStructural' embeds the elements of 'structuralGraph', which is
-- exactly what every 'StructuralModel' is typed over.
widenToSystem :: DomainModel -> StructuralModel -> SystemModel
widenToSystem dm sm = fromMaybe
  (error "Spyderisk.Model.Generate.widenToSystem: a StructuralModel failed \
         \to widen onto its own DomainModel; the two did not come from the \
         \same domain")
  (toFiberedTypedGraph <$> widen (domainEmbedStructural dm) (domainGraph dm) sm)

-- | __Widen a finished 'CausalModel' back onto the full domain schema.__ The
-- symmetric counterpart of 'widenToSystem', for a caller that needs to treat
-- a narrow result as a 'SystemModel' again — writing it through
-- "Spyderisk.Exchange", say, which states a file's model at that width because
-- a file may optionally carry structural content 'CausalModel' cannot.
-- Cannot fail, for the same reason 'widenToSystem' cannot.
widenCausalToSystem :: DomainModel -> CausalModel -> SystemModel
widenCausalToSystem dm cm = fromMaybe
  (error "Spyderisk.Model.Generate.widenCausalToSystem: a CausalModel failed \
         \to widen onto its own DomainModel")
  (toFiberedTypedGraph <$> widen (domainEmbedCausal dm) (domainGraph dm) cm)

-- | __Narrow a finished system model down to its causal content.__  The
-- inverse move: every causal-typed node and edge the pass produced, and
-- nothing structural.  Cannot fail for a model 'widenToSystem' produced, for
-- the same reason.
narrowToCausal :: DomainModel -> SystemModel -> CausalModel
narrowToCausal dm full = fromMaybe
  (error "Spyderisk.Model.Generate.narrowToCausal: causalGraph does not \
         \embed in this SystemModel; the two did not come from the same \
         \DomainModel")
  (getSubgraph . flip cartesianLift full <$> mkSubgraphOf full (causalGraph dm))

-- | __The causal step over rules the caller names__, to a fixpoint.
--
-- 'generateCausalModel' runs /every/ rule the domain declares, to their
-- closure.  A caller that wants a subset of the rules, or the rules in stages,
-- names them here; the result is the closure of those rules alone.
--
-- Same derivation as 'generateCausalModel' otherwise — the recipes accumulate
-- in firing order, and every error is collected before failing.  Two staged
-- calls concatenate: the recipes of the first stage, then those of the
-- second, is the order 'Spyderisk.Likelihood.Input.Grounding.groundWith' wants.
generateCausalClosure
  :: DomainModel -> [ModelRule] -> RelationArities -> SystemModel
  -> Either [GenerateError] (SystemModel, PopRecipes, CausalArities)
generateCausalClosure dm rules ras m =
  withUndermines (generateWith (closureLogged . closureRules) fromCausalAmalgam dm rules ras m)

-- | The causal step over rules the caller names; the same closure as
-- 'generateCausalClosure', kept as the name a staged caller already uses.
generateCausalPass
  :: DomainModel -> [ModelRule] -> RelationArities -> SystemModel
  -> Either [GenerateError] (SystemModel, PopRecipes, CausalArities)
generateCausalPass dm rules ras m =
  withUndermines (generateWith (closureLogged . closureRules) fromCausalAmalgam dm rules ras m)


-- | The common shape: run the rules, then fold the recipes and arities over
-- the firings in firing order.  Every error is collected before failing, so
-- one malformed match does not hide the rest.
-- | __Generalised beyond 'SystemModel'/'DomainGraph'__: every causal caller
-- instantiates @t = 'DomainGraph'@, unchanged from before; 'generateStructuralModel'
-- is the one caller that instantiates @t = 'Spyderisk.Model.Domain.StructuralDomainGraph'@,
-- which is the whole reason this is polymorphic rather than a second,
-- duplicated copy of itself.
generateWith
  :: IsTypedGraph t
  => ([Rule PlainMap t] -> FiberedTypedGraph t -> Either String (FiberedTypedGraph t, [Amalgam PlainMap t]))
  -> (DomainModel -> RelationArities -> FiberedTypedGraph t -> Derived
        -> Amalgam PlainMap t -> ([GenerateError], Derived))
  -> DomainModel -> [Rule PlainMap t] -> RelationArities -> FiberedTypedGraph t
  -> Either [GenerateError] (FiberedTypedGraph t, PopRecipes, CausalArities)
generateWith run step dm rules ras m0 = case run rules m0 of
  Left  e          -> Left [RewriteFailed e]
  Right (m1, ams)  ->
    let (errs, (rs, cas)) = foldl one ([], ([], Map.empty)) ams
        -- Applied once, so that what a step computes from the model alone is
        -- computed once and not at every firing.
        firing = step dm ras m1
        one (es, d) am = let (es', d') = firing d am in (es ++ es', d')
    in  if null errs then Right (m1, rs, cas) else Left errs

-- ---------------------------------------------------------------------------
-- The one relation a rule cannot state

-- | __Quantify the domain\'s @undermines@ relation over the model\'s assets.__
--
-- A domain declares that one behaviour type erodes one trustworthiness
-- attribute type — @Accessible undermines Inaccessible@ — and that is a
-- statement about /types/.  What reads it needs the corresponding statement
-- about /instances/: for __this__ attribute, which behaviour is its dual?  The
-- domain arrow cannot say, because a model holds one attribute and one
-- behaviour of those types per asset, and the arrow does not distinguish them.
--
-- What does is ownership: both are properties of the same asset.  So for every
-- domain arrow @a : Bt -> Tt@ typed to 'Spyderisk.Model.Core.underminesEdge',
-- and every asset holding a property @b@ of type @Bt@ and a property @t@ of
-- type @Tt@, this adds the model edge @b -> t@, typed to @a@.
--
-- __Why it is here and not in a rule.__  It is a consequence of the core
-- schema rather than of any one vocabulary, so every domain would otherwise
-- write the same rule, and a domain that forgot it would produce a model whose
-- answers are quietly wrong.  It is run by all three causal entry points.
--
-- __Idempotent__: a pair already joined by an undermines edge is left alone, so
-- a model that already carries the relation — one read from a file, say — is
-- returned unchanged, and the staged pipeline may run it after every stage.
--
-- __Edge names are derived from the endpoints__, as
-- @undermines:\<behaviour\>-\<attribute\>@, and not from
-- 'Math.TypedGraph.Fresh.freshEdgeFrom'\'s shared counter.  An edge\'s name
-- fixes its position among its target\'s causes, so a name that moves when an
-- unrelated rule takes an identifier is a name that can move an answer.
--
-- \(O(n \log n)\) for \(n\) elements: one pass over the model\'s arrows to
-- index ownership, and one over the index per domain arrow.
--
-- Checked in "Test.Spyderisk.UnderminesSpec".
deriveUnderminesEdges :: SystemModel -> SystemModel
deriveUnderminesEdges m = foldl addOne m wanted
  where
    dg = tgTypeGraph m

    coreEdgeOf :: Eid 'System -> Eid 'Core
    coreEdgeOf = domainEdgeType dg . systemEdgeType m

    domainTypeOf :: Nid 'System -> Nid 'Domain
    domainTypeOf = systemNodeType m

    modelArrows =
      [ (Eid e, (Nid s, Nid t)) | (e, (s, t)) <- Map.toList (qArrows (tgBase m)) ]

    -- Every domain arrow that declares the relation, by its endpoints' types.
    domainUndermines :: [(Eid 'Domain, Nid 'Domain, Nid 'Domain)]
    domainUndermines =
      [ (Eid e, Nid s, Nid t)
      | (e, (s, t)) <- Map.toList (qArrows (tgBase dg))
      , domainEdgeType dg (Eid e) == underminesEdge ]

    -- Which asset each property belongs to, and hence which properties of each
    -- type each asset has.
    propertiesOf :: Map.Map (Nid 'System, Nid 'Domain) [Nid 'System]
    propertiesOf = Map.fromListWith (++)
      [ ((owner, domainTypeOf prop), [prop])
      | (eid, (owner, prop)) <- modelArrows
      , coreEdgeOf eid == hasPropertyEdge ]

    owners = nub [ o | (o, _) <- Map.keys propertiesOf ]

    -- Pairs already joined, so that the pass may be run again.
    joined = Set.fromList
      [ (s, t) | (eid, (s, t)) <- modelArrows, coreEdgeOf eid == underminesEdge ]

    wanted =
      [ (edgeName b t, b, t, de)
      | (de, bt, tt) <- domainUndermines
      , o            <- owners
      , b            <- Map.findWithDefault [] (o, bt) propertiesOf
      , t            <- Map.findWithDefault [] (o, tt) propertiesOf
      , not (Set.member (b, t) joined) ]

    edgeName (Nid (NodeId b)) (Nid (NodeId t)) =
      Eid (EdgeId ("undermines:" ++ b ++ "-" ++ t))

    addOne g (Eid (EdgeId e), Nid (NodeId b), Nid (NodeId t), Eid (EdgeId de)) =
      g { fibMap = extendWithEdge (EdgeId e) (NodeId b) (NodeId t) (EdgeId de)
                     (fibMap g) }

-- | __Every causal route ends with the derived relation__, so that no caller
-- can produce a causal model without it.
--
-- Applied after the firings have been read, not before: the pass creates no
-- class, so it has no 'PopRecipe' and no 'Spyderisk.Model.Arity.Arity' to
-- contribute, and an edge added early would be in front of readers that
-- expect only what a rule made.  The structural route does not use this —
-- structural generation makes no behaviour and no attribute, so there is
-- nothing there to pair.
withUndermines
  :: Either [GenerateError] (SystemModel, PopRecipes, CausalArities)
  -> Either [GenerateError] (SystemModel, PopRecipes, CausalArities)
withUndermines = fmap (\(m, rs, cas) -> (deriveUnderminesEdges m, rs, cas))

-- | What the firings have determined so far: a 'PopRecipe' for each class they
-- created, and the arity of each causal edge.  Accumulated in firing order,
-- which 'Spyderisk.Likelihood.Input.Grounding.groundWith' then evaluates the recipes in.
--
-- No population appears.  A firing records /how/ to count a class, not what
-- the count is, which is the whole of the separation between the model and its
-- grounding.
type Derived = (PopRecipes, CausalArities)

-- ---------------------------------------------------------------------------
-- Reading a firing

-- | __A pattern together with where its elements landed and which of them it
-- created.__  Generic over the schema the pattern was matched at: @t@ is
-- 'DomainGraph' for a causal firing, and
-- 'Spyderisk.Model.Domain.StructuralDomainGraph' for a structural one.  None of
-- the readers below ('patNodes', 'coreNode', 'host', ...) reference
-- 'DomainGraph' by name — only the core-kind lookups they are handed
-- separately (as @dg@) do, and those always take the /full/ domain graph,
-- because a firing's own schema decides what it may match, not what a core
-- kind is.
data Bound t = Bound
  { bPat     :: TypedGraph PlainMap t
  , bCm      :: Comatch
  , bCreated :: Set (Nid 'System)
  }

-- | The kernel firing and its folds, which are all /about/ what the kernel
-- created and so are read together.  The kernel is first.
boundsOf :: Amalgam PlainMap t -> [Bound t]
boundsOf am = map ofFiring (aKernel am : aFolds am)

-- | The kernel firing alone: the one that created whatever the folds elaborate.
kernelOf :: Amalgam PlainMap t -> Bound t
kernelOf = ofFiring . aKernel

ofFiring :: Firing PlainMap t -> Bound t
ofFiring f = Bound (fPattern f) (fComatch f) (nidSet (fCreatedNodes f))

patNodes :: Bound t -> [Nid 'Pattern]
patNodes b = map Nid (Set.toList (qObjects (pqBase (lhSrc (fibMap (bPat b))))))

patEdges :: Bound t -> [(Eid 'Pattern, (Nid 'Pattern, Nid 'Pattern))]
patEdges b = [ (Eid e, (Nid s, Nid t))
             | (e, (s, t)) <- Map.toList (qArrows (pqBase (lhSrc (fibMap (bPat b))))) ]

-- | The domain type of a pattern node.  A rule's pattern is typed over the
-- domain graph exactly as a system model is, so this is the pattern's own
-- typing morphism — the @Pattern -> Domain@ counterpart of
-- 'Spyderisk.Model.System.systemNodeType'.
patNodeType :: Bound t -> Nid 'Pattern -> Nid 'Domain
patNodeType b = Nid . lhObj (fibMap (bPat b)) . unNid

-- | The domain type of a pattern edge, which is what a role annotation is on.
-- See 'patNodeType'.
patEdgeType :: Bound t -> Eid 'Pattern -> Eid 'Domain
patEdgeType b = Eid . lhArr (fibMap (bPat b)) . unEid

-- | The core-model kind of a pattern node: what /sort/ of thing it is.
-- @dg@ is always the /full/ domain graph — a core kind is a fact about the
-- vocabulary, not about which schema this particular firing matched at.
coreNode :: DomainGraph -> Bound t -> Nid 'Pattern -> Nid 'Core
coreNode dg b = domainNodeType dg . patNodeType b

-- | The core-model kind of a pattern edge.
coreEdge :: DomainGraph -> Bound t -> Eid 'Pattern -> Eid 'Core
coreEdge dg b = domainEdgeType dg . patEdgeType b

-- | The domain type of a pattern edge, which is what a role annotation is on.
domEdge :: Bound t -> Eid 'Pattern -> Eid 'Domain
domEdge = patEdgeType

-- | __Where a pattern node landed in the host.__  The comatch, not a typing
-- morphism: this is what carries a @Pattern@ identifier to a @System@ one, and
-- the two are never interchangeable.
host :: Bound t -> Nid 'Pattern -> Maybe (Nid 'System)
host b n = Nid <$> Map.lookup (unNid n) (comatchNodes (bCm b))

-- | Where a pattern edge landed in the host.  See 'host'.
hostE :: Bound t -> Eid 'Pattern -> Maybe (Eid 'System)
hostE b e = Eid <$> Map.lookup (unEid e) (comatchEdges (bCm b))

-- | The host assets the firings bound, split by whether they were created here
-- or found by the match.
--
-- A rule is addition-only, so the two are exhaustive.
boundAssets :: DomainGraph -> [Bound t] -> ([Nid 'System], [Nid 'System])
boundAssets dg bs =
    (nub [ h | (True, h) <- assets ], nub [ h | (False, h) <- assets ])
  where
    assets =
      [ (Set.member h (bCreated b), h)
      | b <- bs, n <- patNodes b
      , coreNode dg b n == assetTypeNode
      , Just h <- [host b n] ]

-- | (source asset, target asset, the arity of the relation instance bound
-- here), for every asset relation of the patterns.
--
-- The arity is the __host relation's__, through
-- 'Spyderisk.Model.Arity.relationArity': the class's own assertion where it
-- makes one, its domain type's otherwise.  It has to be the host's rather than
-- the pattern's, because matching is subtype-aware — a pattern node typed
-- @with@ may have bound a @to@, and it is the bound relation's arity that
-- holds.
-- | __Generalised beyond 'SystemModel'__: nothing here reads @m@'s type
-- beyond 'relationArity', itself generalised the same way, so this reads a
-- narrow structural-pass model exactly as it reads a full one.
boundRelations
  :: DomainModel -> RelationArities -> FiberedTypedGraph t -> [Bound t]
  -> [(Nid 'System, Nid 'System, Arity)]
boundRelations dm ras m bs = nub
    [ (s, t, ar)
    | b <- bs
    , r <- patNodes b
    , coreNode dg b r == assetRelationTypeNode
    , Just sp <- [via b r assetRelationSrcEdge]
    , Just tp <- [via b r assetRelationTrgEdge]
    , Just s  <- [host b sp], Just t <- [host b tp]
    , Just hr <- [host b r]
    , Just ar <- [relationArity dm m ras hr] ]
  where
    dg = domainGraph dm
    via b r ce = listToMaybe
      [ t | (e, (s, t)) <- patEdges b, s == r, coreEdge dg b e == ce ]

-- | __The declared arity joining @x@ to @y@, oriented \(x \to y\)__;
-- 'Nothing' if no relation of the pattern joins them.
--
-- The wiring, kept rather than evaluated: this says which wiring the
-- pattern has between two roles, and says nothing about how many instances
-- either holds.
arityAlong
  :: Eq r => [(r, r, Arity)] -> r -> r -> Maybe Arity
arityAlong rels x y = listToMaybe $
  [ ar              | (s, t, ar) <- rels, s == x, t == y ] ++
  [ reverseArity ar | (s, t, ar) <- rels, s == y, t == x ]

-- | __The fan-out the declared arity gives at its widest__, oriented \(x \to y\);
-- 'Nothing' if no relation of the pattern joins them.
--
-- 'arityAlong' read at the largest populations the arity admits.  On
-- 'Spyderisk.Vocab.Cardinality.Cardinality', @'quotient' a _ = a@, so
-- @'Spyderisk.Likelihood.Input.Grounding.fanOut' ar @Many Many@ is
-- 'Spyderisk.Vocab.Cardinality.trgCard' for all four arities:
--
-- @
--   OneToOne  One      OneToMany  Many      ManyToOne  One      AnyAny  Many
-- @
--
-- The arity derivation runs at this reading rather than at the populations a
-- system happens to hold, so that what it derives is what the wiring
-- /is/.  A relation declared 'Spyderisk.Vocab.Cardinality.OneToMany'
-- between two classes that happen to hold one instance apiece is still a
-- one-to-many relation: the annotation may be restated without the model
-- changing under it.
--
-- \(O(|rels|)\), the same scan 'arityAlong' does.
permittedAlong
  :: Eq r => [(r, r, Arity)] -> r -> r -> Maybe Cardinality
permittedAlong rels x y = trgCard <$> arityAlong rels x y

-- ---------------------------------------------------------------------------
-- The role graph

-- | __The roles split into connected components, each rooted__ — or the first
-- component that is not a tree.
--
-- The roles are the nodes of a graph whose edges are the pattern relations
-- that join them, and @joined@ is the only thing read of those relations:
-- /whether/ two roles are joined, never by how much.  So this is answerable
-- when a rule fires, before any population is stated.
--
-- A component of \(k\) roles is a tree exactly when it has \(k-1\) links,
-- which is what the test counts.  A component with a cycle is returned as
-- 'Left': a product along a tree is well defined, while a product around a
-- cycle would depend on a correlation the model does not state.
--
-- __This is the one traversal.__  'cyclicRoles' reads its 'Left' and
-- 'Spyderisk.Likelihood.Input.Grounding.tupleCount' multiplies along its
-- 'Right', so a cycle one refuses is a cycle the other would have hit.  They
-- cannot drift apart, because there is no second copy to drift from.
--
-- \(O(k^2)\) in the number of roles, from the pairwise link enumeration;
-- \(k\) is the number of roles of one rule, not anything model-sized.
roleComponents
  :: Ord r
  => (r -> r -> Bool)   -- ^ are these two roles joined?
  -> [r]                -- ^ the roles
  -> Either [r] [(r, [r])]
     -- ^ the cyclic component, or each component with the root to walk from
roleComponents joined roles = go [] roles
  where
    go acc []       = Right (reverse acc)
    go acc (a : as) =
      let comp   = component [a] [a]
          inComp = filter (`elem` comp) as
          links  = [ () | u <- comp, v <- comp, u < v, joined u v ]
      in  if length links > length comp - 1
            then Left comp
            else go ((a, comp) : acc) (filter (`notElem` inComp) as)

    component seen []       = seen
    component seen (x : xs) =
      let next = [ y | y <- roles, y `notElem` seen, joined x y ]
      in  component (seen ++ next) (xs ++ next)

-- ---------------------------------------------------------------------------
-- The recipe, and evaluating it

-- | __How to count one created class__, without saying at what scale.
--
-- A firing determines a class's population as 'tupleCount' over the roles it
-- matched, along the pattern relations joining them.  Both of those are
-- population-independent — which classes played which role, and what arity
-- each joining relation declares — so the /recipe/ can be recorded when the
-- rule fires and evaluated later, at whatever
-- 'Spyderisk.Vocab.Population.Population' the caller reads the model through.
--
-- This is what lets generation be monomorphic while grounding is not.
data PopRecipe = PopRecipe
  { prRoles :: [Nid 'System]
    -- ^ The roles that identify the class: one instance per distinct tuple.
  , prRels  :: [(Nid 'System, Nid 'System, Arity)]
    -- ^ The pattern's own asset relations joining those roles, with the arity
    -- each declares.
  }
  deriving (Eq, Show)

-- | The recipes a run of the rules produced, __in firing order__.
--
-- The order is part of the data: a rule matching a created class counts it as
-- a role, so its recipe must be evaluated after that class's own.  'Spyderisk.Likelihood.Input.Grounding.groundWith'
-- relies on this and nothing re-sorts it.
type PopRecipes = [(Nid 'System, PopRecipe)]

-- ---------------------------------------------------------------------------
-- The one population formula

-- | __How many distinct tuples the given roles form.__
--
-- 'roleComponents' splits the roles; each component contributes
--
-- \[ n(r_0) \cdot \prod_{(x,y) \in T} f(x, y) \]
--
-- where \(T\) is a spanning tree of the component rooted at any \(r_0\) and
-- \(f\) is the fan-out along that edge, read through @reach@: fixing one
-- instance of \(r_0\) leaves \(f(r_0, y)\) choices at each neighbour, and so
-- on outward.  The components multiply, since roles no relation joins vary
-- independently.
--
-- The root may be any member: biregularity makes \(n(x) \cdot f(x,y) =
-- n(y) \cdot f(y,x)\) for every edge, which is the coherence law
-- 'Spyderisk.Likelihood.Input.Grounding.checkCoherence' states, so re-rooting
-- the tree does not change the product.
--
-- __Two callers at two scales.__  The arity derivation here runs it at
-- 'Spyderisk.Vocab.Cardinality.Cardinality' through 'permittedAlong', where
-- the answer says whether a threat can vary while one instance of a role is
-- held fixed.  'Spyderisk.Likelihood.Input.Grounding.groundWith' runs it at
-- the population type the caller reads the model through, where the answer is
-- a count.  Both are the same product; only the scale differs.
--
-- \(O(k^2)\) in the number of roles, from 'roleComponents'; \(k\) is the
-- number of roles of one rule, not anything model-sized.
tupleCount
  :: (Population p, Ord r)
  => (r -> r -> Maybe p) -- ^ @reach@: relations of the pattern
  -> (r -> p)            -- ^ the population of a role
  -> [r]                 -- ^ the roles that identify the class
  -> Either [r] p        -- ^ the cyclic component, or the count
tupleCount reach pop roles =
    foldr (times . walkFrom) unit <$> roleComponents joined roles
  where
    joined x y = isJust (reach x y)

    walkFrom (a, _) = walk [a] [(a, pop a)]

    -- Breadth-first from the root, contributing one factor per tree edge.
    -- Each level's factors are the fan-outs /along that level's edges/, not a
    -- running product: the running product is what multiplying the levels
    -- together builds.
    walk seen frontier = case frontier of
      [] -> unit
      _  ->
        let step  = [ (y, f)
                    | (x, _) <- frontier
                    , y <- roles, y `notElem` seen
                    , Just f <- [reach x y] ]
            seen' = seen ++ map fst step
        in  foldr (times . snd) unit frontier `times` walk seen' step

-- | __The assets that have each control strategy's controls__, read from a
-- finished model.
--
-- A strategy's assets are the owners of the controls it has, through
-- @hasControl@ and @hasProperty@.  Read from the model and not from any one
-- pattern, so that it does not depend on which rule found the strategy.
--
-- \(O(n \log n)\) in the model's edges.
strategyOwners :: DomainModel -> SystemModel -> Map.Map (Nid 'System) [Nid 'System]
strategyOwners dm cm = Map.map (sort . nub) $ Map.fromListWith (++)
    [ (c, [a]) | (c, ctl) <- controls, a <- Map.findWithDefault [] ctl ownerOf ]
  where
    dg     = domainGraph dm
    kind   = domainEdgeType dg . systemEdgeType cm :: Eid 'System -> Eid 'Core
    arrows = [ (Eid e, (Nid s, Nid t)) | (e, (s, t)) <- Map.toList (qArrows (tgBase cm)) ]
    controls = [ (s, t) | (e, (s, t)) <- arrows, kind e == hasControlEdge ]
    ownerOf  = Map.fromListWith (++)
      [ (t, [s]) | (e, (s, t)) <- arrows, kind e == hasPropertyEdge ]

-- | __The relations among some roles, with the ones that run through other
-- roles contracted onto them.__
--
-- A strategy is identified by the assets that have its controls, and the
-- relations that tie those assets together are in the pattern only as paths
-- through the threat's other roles: a client and a server joined by a link.
-- Each pair of the given roles joined by a path that passes through none of the
-- others becomes one relation, whose arity is the path's
-- ('Spyderisk.Vocab.Cardinality.composeArity'), so that 'tupleCount' over the
-- given roles counts the combinations the way it counts them over a pattern's
-- own relations.  Roles the pattern does not join stay unjoined, and multiply.
--
-- The composite is the largest relation the path allows, so the count is the
-- largest the wiring permits, which is how a relation's arity is read
-- everywhere else.  With one role the result is empty.
--
-- \(O(k \cdot |rels|)\) for \(k\) roles: one breadth-first walk from each.
contractRelations
  :: [(Nid 'System, Nid 'System, Arity)] -> [Nid 'System]
  -> [(Nid 'System, Nid 'System, Arity)]
contractRelations rels owners =
    [ (a, b, ar) | a <- owners, (b, ar) <- reached a, a < b ]
  where
    neighbours x =
      [ (t, ar)              | (s, t, ar) <- rels, s == x ] ++
      [ (s, reverseArity ar) | (s, t, ar) <- rels, t == x ]

    reached a = walk [a] (neighbours a)

    walk _    []                = []
    walk seen ((n, ar) : rest)
      | n `elem` seen           = walk seen rest
      | n `elem` owners         = (n, ar) : walk (n : seen) rest
      | otherwise               =
          walk (n : seen) (rest ++ [ (m, composeArity ar ar') | (m, ar') <- neighbours n ])

-- | __The roles one instance of each of the given ones determines__: the given
-- roles, and every role reached from a determined one by a relation that
-- permits one instance at its far end, repeatedly.
--
-- Whether a threat can vary while some assets are held fixed is whether some
-- role is outside this set.  For one asset it is the product of fan-outs
-- 'tupleCount' takes away from it, read at 'Spyderisk.Vocab.Cardinality.Cardinality'.
--
-- \(O(k^2 \cdot |rels|)\) for \(k\) roles.
determinedBy
  :: Ord r => [(r, r, Arity)] -> [r] -> [r] -> Set r
determinedBy rels nodes = go . Set.fromList
  where
    go d =
      let new = Set.fromList
            [ y | y <- nodes, Set.notMember y d
                , x <- Set.toList d, permittedAlong rels x y == Just One ]
      in  if Set.null new then d else go (Set.union d new)

-- | __The roles a recipe cannot count__, if any.
--
-- Whether a component has a cycle is decided by which roles the pattern's
-- relations join, never by how many instances they hold, so this is answerable
-- when the rule fires and needs no population at all: it is 'roleComponents'
-- with only the 'Left' kept.
cyclicRoles
  :: [(Nid 'System, Nid 'System, Arity)] -> [Nid 'System] -> Maybe [Nid 'System]
cyclicRoles rels roles =
  case roleComponents (\x y -> isJust (arityAlong rels x y)) roles of
    Left  comp -> Just comp
    Right _    -> Nothing

-- ---------------------------------------------------------------------------
-- One structural firing

-- | What one structural firing determines: a population for each asset it
-- created, being the number of tuples of the assets it matched.
fromStructuralAmalgam
  :: DomainModel -> RelationArities -> FiberedTypedGraph t -> Derived
  -> Amalgam PlainMap t -> ([GenerateError], Derived)
fromStructuralAmalgam dm ras sm (rs, cas) am =
    case mapM sized created of
      Left  e   -> ([e], (rs, cas))
      Right new -> ([], (rs ++ new, cas))
  where
    binds            = boundsOf am
    (created, found) = boundAssets (domainGraph dm) binds
    rels             = boundRelations dm ras sm binds

    sized :: Nid 'System -> Either GenerateError (Nid 'System, PopRecipe)
    sized c = case cyclicRoles rels found of
      Just comp -> Left (CyclicRoles c comp)
      Nothing   -> Right (c, PopRecipe found rels)

-- ---------------------------------------------------------------------------
-- One causal firing

-- | Everything one kernel firing and its folds determine about the causal
-- classes and edges they create.
fromCausalAmalgam
  :: DomainModel -> RelationArities -> SystemModel -> Derived
  -> Amalgam PlainMap DomainGraph -> ([GenerateError], Derived)
fromCausalAmalgam dm ras cm = fromCausalFiring dm ras cm owners
  where
    -- The assets behind each strategy's controls, read from the finished model
    -- once, however many firings there are.
    owners = strategyOwners dm cm

-- | One causal firing, given the strategies' owners as the finished model has
-- them.  See 'fromCausalAmalgam'.
fromCausalFiring
  :: DomainModel -> RelationArities -> SystemModel
  -> Map.Map (Nid 'System) [Nid 'System] -> Derived
  -> Amalgam PlainMap DomainGraph -> ([GenerateError], Derived)
fromCausalFiring dm ras cm owners (rs, cas) am = case threatPats of
    []      -> ( strategyErrors
               , (rs ++ propertyPops ++ strategyPops, withCausalArities strategyArities cas) )
    tp : _  -> forThreat tp
  where
    dg    = domainGraph dm
    binds = boundsOf am

    -- The threat this amalgam creates, if it creates one, as a (bind, pattern
    -- node) pair.  A rule that creates no threat — an asset-property rule —
    -- gives [].
    kernel = kernelOf am
    threatPats =
      [ (kernel, n) | n <- patNodes kernel, coreNode dg kernel n == threatNode ]

    -- Properties -----------------------------------------------------------

    -- D5, and the whole of what a non-threat rule contributes: a class joined
    -- to an asset by hasProperty in the pattern is as big as that asset.
    -- One role and no relation to join it to: 'tupleCount' of @[a]@ is
    -- @n(a)@, which is the law read for a one-node pattern.
    propertyPops :: PopRecipes
    propertyPops =
      [ (c, PopRecipe [a] [])
      | b <- binds
      , (e, (s, t)) <- patEdges b
      , coreEdge dg b e == hasPropertyEdge
      , Just a <- [host b s], Just c <- [host b t] ]

    -- Control strategies ---------------------------------------------------

    -- A strategy is identified by the assets that have its controls, so it is
    -- as many as the distinct combinations of them; with one control that is
    -- the asset's own population, as for any other property of the asset.
    -- It is counted by the firing that created it, whose pattern joins the
    -- assets, and not by the firings that only rely on it.  The relations
    -- between two such assets that run through other roles are contracted
    -- onto the assets themselves ('contractRelations').
    --
    -- Each control's edge is wired by whether one instance of that control's
    -- asset determines the others: if it does, each strategy instance has a
    -- control instance to itself, and otherwise the control instance is shared
    -- between the strategy instances it takes part in.

    createdStrategies :: [Nid 'System]
    createdStrategies = nub
      [ c
      | b <- binds, n <- patNodes b
      , coreNode dg b n == controlStrategyNode
      , Just c <- [host b n], Set.member c (bCreated b) ]

    -- The assets that have a strategy's controls, as the patterns bind them.
    patternOwners :: Nid 'System -> [Nid 'System]
    patternOwners c = sort . nub $
      [ a
      | b <- binds
      , (e, (s, ctl)) <- patEdges b
      , coreEdge dg b e == hasControlEdge, host b s == Just c
      , (e', (a', t')) <- patEdges b
      , coreEdge dg b e' == hasPropertyEdge, t' == ctl
      , Just a <- [host b a'] ]

    readStrategy
      :: Nid 'System
      -> Either GenerateError (Maybe ((Nid 'System, PopRecipe), [(Eid 'System, Arity)]))
    readStrategy c
      | null os            = Right Nothing
      | os /= ownersOf c   = Left (StrategyOwnersDiffer c)
      | otherwise          = Right (Just ((c, PopRecipe os contracted), wiring))
      where
        os         = patternOwners c
        contracted = contractRelations rels os
        wiring =
          [ (he, Arity One (if all (`Set.member` determinedBy contracted os [a]) os
                              then One else Many))
          | b <- binds
          , (e, (s, ctl)) <- patEdges b
          , coreEdge dg b e == hasControlEdge, host b s == Just c
          , Just he <- [hostE b e]
          , (e', (a', t')) <- patEdges b
          , coreEdge dg b e' == hasPropertyEdge, t' == ctl
          , Just a <- [host b a'] ]

    strategyReadings = map readStrategy createdStrategies
    strategyErrors   = [ e | Left e <- strategyReadings ]
    strategyPops     = [ r | Right (Just (r, _)) <- strategyReadings ]
    strategyArities  = concat [ w | Right (Just (_, w)) <- strategyReadings ]

    ownersOf c = Map.findWithDefault [] c owners
    isStrategy n = domainNodeType dg (systemNodeType cm n) == controlStrategyNode

    -- Roles ------------------------------------------------------------------

    -- A role is a slot of the rule, named by the domain's involves edge type
    -- that fills it, and so is one slot however many assets fill it.  Two
    -- slots filled by the same asset stay two slots.  A pattern node that fills
    -- no slot stands for its asset, so that a node outside the roles can still
    -- join them.
    roleOfNode b p = listToMaybe
      [ domEdge b e
      | (e, (s, t)) <- patEdges b
      , coreEdge dg b e == involvesEdge
      , coreNode dg b s == threatNode
      , t == p ]

    slotOfNode b p = case roleOfNode b p of
      Just r  -> Just (Right r)
      Nothing -> Left <$> host b p

    -- The asset a slot holds in one match.
    slotAsset _ (Left a)  = Just a
    slotAsset b (Right r) = listToMaybe
      [ a
      | (e, (s, t)) <- patEdges b
      , coreEdge dg b e == involvesEdge
      , coreNode dg b s == threatNode
      , domEdge b e == r, Just a <- [host b t] ]

    -- Any asset a slot holds in some match of this firing; a folded slot holds
    -- a different one in each, and this is for naming it in an error.
    assetOfSlot sl = listToMaybe [ a | b <- binds, Just a <- [slotAsset b sl] ]

    -- Every slot of the threat, across the kernel and its folds, with whether
    -- the domain makes it unique.
    roleSlots :: [(Bool, Eid 'Domain)]
    roleSlots = nub
      [ (uniquenessOf (roleAnnotation dm) (domEdge b e) == UniqueRole, domEdge b e)
      | b <- binds
      , (e, (s, _)) <- patEdges b
      , coreEdge dg b e == involvesEdge
      , coreNode dg b s == threatNode ]

    uniqueSlots, foldedSlots :: [Slot]
    uniqueSlots = sort [ Right r | (True,  r) <- roleSlots ]
    foldedSlots = sort [ Right r | (False, r) <- roleSlots ]

    -- The pattern's relations, between the slots they join in one match.
    slotRels b = nub
      [ (s, t, ar)
      | r <- patNodes b
      , coreNode dg b r == assetRelationTypeNode
      , Just sp <- [via b r assetRelationSrcEdge]
      , Just tp <- [via b r assetRelationTrgEdge]
      , Just s <- [slotOfNode b sp], Just t <- [slotOfNode b tp]
      , Just hr <- [host b r]
      , Just ar <- [relationArity dm cm ras hr] ]
      where
        via b' r ce = listToMaybe
          [ t | (e, (s, t)) <- patEdges b', s == r, coreEdge dg b' e == ce ]

    -- The unique roles are all in the kernel, and so is what joins them.
    uniqueRels = slotRels kernel
    uniqueHeld = [ (sl, a) | sl <- uniqueSlots, Just a <- [slotAsset kernel sl] ]

    rels = boundRelations dm ras cm binds

    -- The threat ------------------------------------------------------------

    forThreat (kb, tn) = case host kb tn of
      Nothing -> ( strategyErrors
                 , (rs ++ propertyPops ++ strategyPops, withCausalArities strategyArities cas) )
      Just t
        | Left comp <- roleComponents (\x y -> isJust (arityAlong uniqueRels x y)) uniqueSlots
            -> ([CyclicRoles t (mapMaybe assetOfSlot comp)], (rs, cas))
        | (a : _) <- duplicates (map snd uniqueHeld)
            -> ([UniqueRolesShareAsset t a], (rs, cas))
        | otherwise ->
          let results = map (causeArity t)  (causeEdges t)
                     ++ map (effectArity t) (effectEdges t)
              good    = [ x | Right x <- results ]
              bad     = [ x | Left  x <- results ]
              recipe  = PopRecipe (map snd uniqueHeld)
                          [ (a, c, ar)
                          | (s, u, ar) <- uniqueRels
                          , Just a <- [lookup s uniqueHeld], Just c <- [lookup u uniqueHeld] ]
          in  ( bad ++ strategyErrors
              , ( rs ++ (t, recipe) : propertyPops ++ strategyPops
                , withCausalArities good (withCausalArities strategyArities cas) ) )

    duplicates xs = [ x | (i, x) <- zip [0 :: Int ..] xs, x `elem` take i xs ]

    -- Edges the firing created, with the slots that own each cause or effect and
    -- the relations of the match they were found in.
    causeEdges  t = patternEdgesOf causedByEdge t
    effectEdges t = patternEdgesOf inducesEdge  t

    -- (host edge, the property or strategy class, the slots that own it, the
    -- relations of its match).  The threat argument is unused; the pattern
    -- already pins the edges.  The slots are those of the pattern node that has
    -- the property, or of the nodes that have a strategy's controls: the roles,
    -- and not the assets, which two roles may share.
    patternEdgesOf
      :: Eid 'Core -> Nid 'System
      -> [(Eid 'System, Nid 'System, [Slot], [(Slot, Slot, Arity)])]
    patternEdgesOf ce _ = nubBy (\x y -> fst4 x == fst4 y)
      [ (he, c, ownerSlots b tp, slotRels b)
      | b <- binds
      , (e, (s, tp)) <- patEdges b
      , coreEdge dg b e == ce
      , coreNode dg b s == threatNode
      , Just he <- [hostE b e], Just c <- [host b tp] ]
      where fst4 (x, _, _, _) = x

    ownerSlots b tp
      | coreNode dg b tp == controlStrategyNode = sort . nub $
          [ sl
          | (e, (s, ctl)) <- patEdges b
          , coreEdge dg b e == hasControlEdge, s == tp
          , (e', (a', t')) <- patEdges b
          , coreEdge dg b e' == hasPropertyEdge, t' == ctl
          , Just sl <- [slotOfNode b a'] ]
      | otherwise = sort . nub $
          [ sl
          | (e, (s, t)) <- patEdges b
          , coreEdge dg b e == hasPropertyEdge, t == tp
          , Just sl <- [slotOfNode b s] ]

    -- D2/D3.  One cause edge, from the declared wiring alone.
    causeArity
      :: Nid 'System
      -> (Eid 'System, Nid 'System, [Slot], [(Slot, Slot, Arity)])
      -> Either GenerateError (Eid 'System, Arity)
    causeArity t (he, c, holders, rb)
      | isStrategy c = strategyArity t he c holders rb
      | otherwise    = case holders of
          []      -> Right (he, Arity One One)
          o : _   -> (\(k, sg) -> (he, Arity k sg)) <$> wiringOf t rb o

    -- A control strategy hangs on the roles that have its controls, as the
    -- pattern that relies on it joins them.  One role is any other property's
    -- owner; several are held fixed together.
    strategyArity t he c holders rb = case holders of
      []  -> case ownersOf c of
               [] -> Right (he, Arity One One)
               a : _ -> Left (StrategyOwnerNotARole t c a)
      [o] -> do roleCheck t c o
                (\(k, sg) -> (he, Arity k sg)) <$> wiringOf t rb o
      os  -> do mapM_ (roleCheck t c) os
                if any (`elem` foldedSlots) os
                  then Left (StrategyOnFoldedRole t c)
                  else Right (he, Arity One (spreadAll rb os))

    roleCheck t c o
      | o `elem` uniqueSlots || o `elem` foldedSlots = Right ()
      | otherwise = Left (StrategyOwnerNotARole t c (fromMaybe c (assetOfSlot o)))

    -- Can the threat vary while one instance of each of these roles is held
    -- fixed?  Only if some unique role is not determined by them.
    spreadAll :: [(Slot, Slot, Arity)] -> [Slot] -> Cardinality
    spreadAll rb xs
      | all (`Set.member` determinedBy rb (uniqueSlots ++ xs) xs) uniqueSlots = One
      | otherwise = Many

    -- How many instances of the owner one threat has (@k@), and how many
    -- threats one instance of it is in (@spread@): the two numbers an arity
    -- states, read from the owner's role and how the pattern joins it.
    --
    --   a unique role        k = One
    --   a folded role        k = One if the unique roles determine it, else Many
    --
    -- and @spread@ is the same for both: the tuple count of the unique roles
    -- with this one held fixed.  The owner is a node of the role graph of its
    -- own, so a unique and a folded role filled by one asset are two nodes.
    wiringOf
      :: Nid 'System -> [(Slot, Slot, Arity)] -> Slot
      -> Either GenerateError (Cardinality, Cardinality)
    wiringOf t rb o
      | o `elem` foldedSlots
      , not (any (\u -> isJust (arityAlong rb u o)) uniqueSlots)
          = Left (UnreachableRole t (fromMaybe t (assetOfSlot o)))
      | otherwise = do
          sg <- spread t rb o
          let k | o `elem` foldedSlots
                , not (Set.member o (determinedBy rb (uniqueSlots ++ [o]) uniqueSlots)) = Many
                | otherwise = One
          Right (k, sg)

    -- D4.  Several threat instances may induce one behaviour instance.  On a
    -- unique role each threat induces exactly one; on a folded role it induces
    -- the behaviour of every instance the fold gathers: the same two numbers
    -- as a cause, the other way round.
    effectArity
      :: Nid 'System
      -> (Eid 'System, Nid 'System, [Slot], [(Slot, Slot, Arity)])
      -> Either GenerateError (Eid 'System, Arity)
    effectArity t (he, _, holders, rb) = case holders of
      []     -> Right (he, Arity One One)
      o : _  -> (\(k, sg) -> (he, Arity sg k)) <$> wiringOf t rb o

    -- Can the threat vary while one instance of x is held fixed?
    --
    -- The tuple count again, at the cardinality scale and at the /permitted/
    -- fan-outs, rooted at @x@ with @x@'s own cardinality set to one, so that
    -- what comes back is the product of the fan-outs leading away from it —
    -- and of any role component @x@ does not reach, which varies freely and so
    -- contributes @Many@.  @x@ joins the roles whether or not it is one.
    spread
      :: Nid 'System -> [(Slot, Slot, Arity)] -> Slot
      -> Either GenerateError Cardinality
    spread t rb x =
      case tupleCount (permittedAlong rb) (\y -> if y == x then One else Many)
                      (x : filter (/= x) uniqueSlots) of
        Left  comp -> Left (CyclicRoles t (mapMaybe assetOfSlot comp))
        Right c    -> Right c
