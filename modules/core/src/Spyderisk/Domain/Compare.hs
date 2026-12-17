-- | __Two statements of one domain, compared.__
--
-- A domain is stated in two formats: Turtle (one file, or one for each of its structural and causal parts) and a
-- 'Spyderisk.Domain.Source.DomainSource'. They do not state the same things.
-- The Turtle names each type, its subtyping and the relations between types —
-- each relation once — and says nothing about the roles of a rule. The tables
-- also hold the @involves@ arrows that name those roles, and one arrow per role
-- where a threat has two roles of one type. So the comparison is of what both
-- state: 'DomainTables', which are the types with their core kinds, the
-- covering pairs of the subtyping, and the /set/ of (core kind, source,
-- target) of the relations other than @involves@.
--
-- == The check
--
-- 'compareDomains' asks three things of two sets of tables:
--
-- 1. the two are __isomorphic as typed graphs__ ("Math.Isomorphism"): a
--    bijection of types that preserves each core kind, each subtyping pair
--    and each relation;
-- 2. the types and relations are the __same by name__, since the types of a
--    domain are its vocabulary and a model names them;
-- 3. what the tables state and the Turtle cannot is __reported__: the
--    @involves@ arrows, and arrows that coincide once their roles are ignored.
--
-- (1) and (2) are separate because (1) alone would accept a domain in which
-- two types of the same kind and the same shape had traded names.
--
-- Checked in "Test.Turtle.DomainSpec".
module Spyderisk.Domain.Compare
  ( DomainTables(..)
  , tablesOfSource
  , DomainReport(..)
  , compareDomains
  , renderReport
  ) where

import Data.List (nub, sort, (\\))
import qualified Data.Map.Strict as Map

import Math.Isomorphism
import Spyderisk.Domain.Source (DomainSource)
import qualified Spyderisk.Domain.Source as S

-- | What both formats state.
data DomainTables = DomainTables
  { dtNodes :: [(String, String)]
    -- ^ (type, core kind)
  , dtIsa   :: [(String, String)]
    -- ^ (sub, super), the covering pairs
  , dtEdges :: [(String, String, String)]
    -- ^ (core kind, source type, target type), as a set
  } deriving (Eq, Show)

-- | The tables of a 'DomainSource' reduced to what the Turtle states, and the
-- notes on what that left out.
tablesOfSource :: DomainSource -> (DomainTables, [String])
tablesOfSource d = (DomainTables (sort nodes) (sort (S.structuralIsa sp)) (nub (sort sigs)), notes)
  where
    sp = S.structural d
    cp = S.causal d
    nodes = S.structuralNodes sp ++ S.causalNodes cp
    edges = S.structuralEdges sp ++ S.causalEdges cp ++ S.connectors cp
    stated = [ (k, s, t) | (_, s, t, k) <- edges, k /= "InvolvesEdge" ]
    sigs   = stated
    involves = length [ () | (_, _, _, "InvolvesEdge") <- edges ]
    multi = [ (sig, n) | (sig, n) <- Map.toList (Map.fromListWith (+) [ (x, 1 :: Int) | x <- stated ]), n > 1 ]
    notes = [ show involves ++ " involves arrows name the roles of the rules; the Turtle does not state roles"
            | involves > 0 ]
         ++ [ show n ++ " arrows of kind " ++ k ++ " from " ++ s ++ " to " ++ t
              ++ " (one per role); the Turtle states one"
            | ((k, s, t), n) <- multi ]

-- | The outcome of comparing two sets of tables.
data DomainReport = DomainReport
  { drIsomorphic :: Bool
    -- ^ as typed graphs, ignoring names
  , drOnlyLeft   :: [String]
    -- ^ what the left states and the right does not, by name
  , drOnlyRight  :: [String]
  } deriving (Eq, Show)

-- | Compare two sets of tables: by isomorphism and by name.
compareDomains :: DomainTables -> DomainTables -> DomainReport
compareDomains l r = DomainReport
  { drIsomorphic = iso
  , drOnlyLeft   = diff l r
  , drOnlyRight  = diff r l }
  where
    iso = case isomorphism (graphOf l) (graphOf r) of Isomorphic _ -> True; _ -> False
    diff x y = concat
      [ [ "type " ++ n ++ " :: " ++ k | (n, k) <- dtNodes x \\ dtNodes y ]
      , [ "subtyping " ++ a ++ " < " ++ b | (a, b) <- dtIsa x \\ dtIsa y ]
      , [ k ++ " " ++ s ++ " -> " ++ t | (k, s, t) <- dtEdges x \\ dtEdges y ] ]

graphOf :: DomainTables -> LGraph String String
graphOf t = LGraph
  { lgNodes = Map.fromList (dtNodes t)
  , lgEdges = [ (s, g, k) | (k, s, g) <- dtEdges t ] ++ [ (a, b, "isa") | (a, b) <- dtIsa t ] }

-- | A report as lines of text; empty exactly when the two agree.
renderReport :: String -> String -> DomainReport -> [String]
renderReport ln rn r =
  [ "the two are not isomorphic as typed graphs" | not (drIsomorphic r) ]
  ++ [ "only in " ++ ln ++ ": " ++ x | x <- drOnlyLeft r ]
  ++ [ "only in " ++ rn ++ ": " ++ x | x <- drOnlyRight r ]

