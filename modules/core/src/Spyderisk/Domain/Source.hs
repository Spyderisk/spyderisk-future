{-# LANGUAGE Safe #-}
{-# LANGUAGE NoGeneralizedNewtypeDeriving #-}

-- | __A domain model as data__: the types a domain names, the relations
-- between them, its annotations and its generation rules, stated as plain
-- tables, and the two moves between those tables and a
-- 'Spyderisk.Model.Domain.DomainModel'.
--
-- @
--   toDomainModel    DomainSource -> DomainModel     build the typed graphs and rules
--   fromDomainModel  DomainModel  -> DomainSource    read the tables back off
--   renderStructural StructuralSource -> String      a Haskell module that states them
--   renderCausal     CausalSource -> String          likewise
-- @
--
-- those three being in "Spyderisk.Domain.Build". This module is only the
-- tables. A 'DomainSource' holds names and nothing else: no function, no
-- graph. That is what lets it be written in a file and read back, and what a
-- domain modeler edits; a module that states one imports this module and
-- nothing more, which is why it imports nothing itself and its field names
-- are free to be short.
--
-- == The grammar
--
-- A 'DomainSource' is a name and two parts, 'StructuralSource' and
-- 'CausalSource', matching the two halves of a
-- 'Spyderisk.Model.Domain.DomainModel'. The structural part states the asset
-- types and the relations between them; the causal part states everything
-- else, and is stated over the structural part. Which part a table is in
-- decides which core schema it is checked against, so a causal kind in the
-- structural part is refused by the typing and not by a separate rule.
--
-- Everything a domain model is made of, and no more, is one of these:
--
-- [structuralNodes, causalNodes] a name and the core kind it stands for
--   (@AssetTypeNode@, @AssetRelationTypeNode@ in the structural part;
--   @ThreatNode@, @AssetBehaviourNode@, … in the causal one)
-- [structuralEdges, causalEdges] a name, source, target, and the core kind of
--   the relation (@AssetRelationSrcEdge@ in the structural part;
--   @CausedByEdge@, @InducesEdge@, … in the causal one)
-- [connectors] the edges that join the parts, in the causal part: a name,
--   source, target and kind (@HasPropertyEdge@ from an asset type to a
--   property, @InvolvesEdge@ from a threat or control strategy to an asset
--   type). Their ends may be named in either part.
-- [structuralIsa, structuralEdgeIsa] subtyping of nodes, and of edges, as
--   (sub, super) pairs. Only the structural part has any.
-- [arities] the arity of each asset relation type
-- [roles] the uniqueness of each role, named by its @involves@ edge
-- [structuralRules, causalRules] a pattern pair @lhs ↪ rhs@, pairs of nodes that must not match
--   the same host node, __folds__ (a pattern extending the rhs, applied once
--   per instance), and __conditions__ (a pattern extending the lhs that must,
--   or must not, be there)
--
-- Every embedding is the identity on names: a rule's rhs contains its lhs's
-- nodes and edges under the same names, a fold's lhs contains the rule's rhs,
-- and a condition's graph contains the lhs. That is how every rule of the
-- bundled domain is written, so it is the grammar;
-- 'Spyderisk.Domain.Build.fromDomainModel' refuses a rule that is not.
--
-- == Laws
--
-- [R1 the tables round trip]
--   @fmap fromDomainModel (toDomainModel s) = Right (Right s')@ with @s'@ the
--   normal form of @s@, and @s' = s@ for any @s@ that is one.
--   Checked in "Test.Spyderisk.DomainBuildSpec".
-- [R2 the model is the same model]
--   a domain read back generates the same structural and causal models as the
--   one it was printed from, on the same tangible model.
--   Checked in "Test.Spyderisk.DomainBuildSpec".
module Spyderisk.Domain.Source
  ( DomainSource(..)
  , StructuralSource(..)
  , CausalSource(..)
  , emptyCausal
  , RuleSource(..)
  , Pattern(..)
  , FoldSource(..)
  , CondSource(..)
  ) where

-- ---------------------------------------------------------------------------
-- The tables

-- | A domain model, as tables: a name and its two parts.
data DomainSource = DomainSource
  { name       :: String
  , structural :: StructuralSource
  , causal     :: CausalSource
  } deriving (Eq, Show, Read)

-- | The structural part: the asset types and the relations between them.
-- Readable, and checkable, without the causal part.
data StructuralSource = StructuralSource
  { structuralNodes   :: [(String, String)]
    -- ^ (name, core kind): @AssetTypeNode@ or @AssetRelationTypeNode@
  , structuralEdges   :: [(String, String, String, String)]
    -- ^ (name, source, target, core kind): the ends of an asset relation type
  , structuralIsa     :: [(String, String)]
    -- ^ (sub, super), between nodes
  , structuralEdgeIsa :: [(String, String)]
    -- ^ (sub, super), between edges
  , arities           :: [(String, String)]
    -- ^ (relation type, arity): one of @OneToOne@, @OneToMany@, @ManyToOne@, @AnyAny@
  , structuralRules   :: [RuleSource]
  } deriving (Eq, Show, Read)

-- | The causal part: what can happen to the assets, stated over the structural
-- part.
data CausalSource = CausalSource
  { causalNodes :: [(String, String)]
    -- ^ (name, core kind): any kind but the two structural ones
  , causalEdges :: [(String, String, String, String)]
    -- ^ (name, source, target, core kind), between causal nodes
  , connectors  :: [(String, String, String, String)]
    -- ^ (name, source, target, core kind): @HasPropertyEdge@ and @InvolvesEdge@,
    -- which join a structural node to a causal one
  , roles       :: [(String, String)]
    -- ^ (@involves@ edge, uniqueness): @UniqueRole@, @NonUniqueRole@ or @ProhibitedRole@;
    -- a role not listed is unique
  , causalRules :: [RuleSource]
  } deriving (Eq, Show, Read)

-- | A causal part that states nothing. A domain with this causal part has the
-- structural part's structural stage and no other; it is what the structural
-- stage is given when only the structural part is at hand.
emptyCausal :: CausalSource
emptyCausal = CausalSource [] [] [] [] []

-- | A rule.
data RuleSource = RuleSource
  { ruleName   :: String
  , lhs        :: Pattern
  , rhs        :: Pattern
  , distinct   :: [(String, String)]
    -- ^ pairs of lhs nodes that must not match the same host node
  , folds      :: [FoldSource]
  , conditions :: [CondSource]
  } deriving (Eq, Show, Read)

-- | A graph pattern: nodes as (name, type), edges as (name, source, target, type).
data Pattern = Pattern [(String, String)] [(String, String, String, String)]
  deriving (Eq, Show, Read)

-- | A fold: applied once per instance filling a non-unique role. Its lhs
-- extends the rule's rhs, and its rhs extends its own lhs.
data FoldSource = FoldSource
  { foldLhs      :: Pattern
  , foldRhs      :: Pattern
  , foldDistinct :: [(String, String)]
  } deriving (Eq, Show, Read)

-- | An application condition: a pattern extending the rule's lhs, which must
-- (@"Require"@) or must not (@"Forbid"@) extend the match.
data CondSource = CondSource
  { condSign  :: String
  , condGraph :: Pattern
  } deriving (Eq, Show, Read)
