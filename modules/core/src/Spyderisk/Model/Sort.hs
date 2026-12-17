{-# LANGUAGE DataKinds #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE StandaloneDeriving #-}

-- | __Which graph an identifier names an element of.__
--
-- "Math.TypedGraph" fixes one 'NodeId' type and one 'EdgeId' type, and every
-- graph in the codebase draws its identifiers from them.  Four graphs are in
-- play at once and their identifiers are never interchangeable, so a signature
-- written in the raw types says nothing about which of the four it means:
--
-- @
--   Core      the fixed schema                "Spyderisk.Model.Core"
--   Domain    the modeller's vocabulary       "Spyderisk.Model.Domain"
--   System    a user's model                  "Spyderisk.Model.System"
--   Pattern   a rule's left- or right-hand side
-- @
--
-- 'Nid' and 'Eid' are those identifiers indexed by 'Sort', so that a map's key
-- type states which graph its keys came from and a mismatch is a type error
-- rather than a comment.
--
-- == Sorts, not levels
--
-- Three of the four are levels — each is typed over the one above it, and a
-- typing morphism carries an identifier from one to the next.  @Pattern@ is
-- not: a rule's pattern is typed over the domain graph exactly as a system
-- model is, so it sits __beside__ @System@.  What carries a pattern identifier
-- to a system one is a comatch ('Math.TypedGraph.Rewrite.Comatch') and not a
-- typing morphism.  In 'Spyderisk.Model.Generate.boundRelations' the arity
-- needed is the /host/ relation's, not the pattern's.
--
-- == Nominal by convention
--
-- The index is a phantom, so @coerce@ can retag an identifier and the
-- constructors can assert any sort.  The raw types are what "Math.TypedGraph"
-- works in, and the tag is introduced in exactly two kinds of place —
--
-- * a __literal__, where the sort is evident ('Spyderisk.Model.Core' names
--   nodes of the core schema and nothing else);
-- * a __typing morphism or comatch accessor__, which is the only thing that
--   legitimately carries an identifier from one graph to another.
--
-- Everywhere else the tag propagates and is never asserted, so a wrong sort has
-- one of a handful of reviewable places to come from.
module Spyderisk.Model.Sort
  ( -- * The four identifier sorts
    Sort(..)
    -- * Sorted identifiers
  , Nid(..)
  , Eid(..)
    -- * Boundary helpers
  , nidSet
  ) where

import Data.Set (Set)
import qualified Data.Set as Set

import Math.TypedGraph (NodeId, EdgeId)

-- | The graph an identifier belongs to.  Used only as a @DataKinds@ index on
-- 'Nid' and 'Eid'; it has no values worth constructing.
data Sort
  = Core      -- ^ the fixed schema of "Spyderisk.Model.Core"
  | Domain    -- ^ the vocabulary of "Spyderisk.Model.Domain"
  | System    -- ^ a model of "Spyderisk.Model.System"
  | Pattern   -- ^ the left- or right-hand side of a rule
  deriving (Eq, Ord, Show)

-- | A node identifier, tagged with the graph it names a node of.
--
-- Applying the constructor asserts a sort; see the module header for where
-- that is legitimate.
newtype Nid (s :: Sort) = Nid { unNid :: NodeId }
  deriving (Eq, Ord)

-- | An edge identifier, on the same footing as 'Nid'.
newtype Eid (s :: Sort) = Eid { unEid :: EdgeId }
  deriving (Eq, Ord)

-- | Shows as the underlying 'NodeId', so that tagging a signature does not
-- change any rendered output.
instance Show (Nid s) where
  showsPrec d = showsPrec d . unNid

-- | Shows as the underlying 'EdgeId'.  See the 'Nid' instance.
instance Show (Eid s) where
  showsPrec d = showsPrec d . unEid

-- ---------------------------------------------------------------------------
-- Boundary helpers
--
-- 'Set' is nominal in the parameter that carries the 'Ord' constraint, so
-- @coerce@ cannot retag it wholesale.  The derived 'Ord' compares the wrapped
-- identifier, so tagging is monotonic and 'Set.mapMonotonic' applies:
-- \(O(n)\), and no comparison is performed.

-- | Tag every element of a set.  \(O(n)\).
nidSet :: Set NodeId -> Set (Nid s)
nidSet = Set.mapMonotonic Nid
