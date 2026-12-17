{-# LANGUAGE PatternSynonyms #-}

-- | __The populations and arities of the tangible model__, in a file of their
-- own.
--
-- A tangible model says which assets there are and how they are related.  It
-- says how many instances an asset class stands for only as a bit, and how a
-- relation is wired only through its domain type.  A modeller who knows more
-- states it here:
--
-- @
--   spyderisk-populations 1
--   about      the street of three offices
--
--   population Office 3
--   population Street 1
--
--   arity      Street-Office-to-Office ManyToOne
-- @
--
-- A name is a class's local name, as in a priors file.  A class that is not
-- named reads as its own cardinality in the tangible model: a Singleton is 1,
-- and a NonSingleton must be named, since inventing a count is what a
-- calculation must not do.  A relation that is not named takes the arity its
-- domain type declares.  From this file and the model, "Spyderisk.Turtle.Annotate"
-- derives a population for every class the rules create and an arity for every
-- edge, and writes them as "Spyderisk.Turtle.Annotations".
--
-- Checked in "Test.Turtle.AnnotateSpec".
module Spyderisk.Turtle.Populations
  ( Populations(..)
  , noPopulations
  , readPopulations
  , populationsKeyword
  ) where

import Data.Either (partitionEithers)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Text.Read (readMaybe)

import Spyderisk.Exchange.Syntax
import Spyderisk.Turtle.Annotations (arityOfName)
import Spyderisk.Vocab.Cardinality (Arity)

-- | What the file states, by local name.
data Populations = Populations
  { poPopulations :: Map String Int
  , poArities     :: Map String Arity
  } deriving (Eq, Show)

-- | A file that states nothing: every class is read as its own cardinality.
noPopulations :: Populations
noPopulations = Populations Map.empty Map.empty

-- | The keyword the first line of a populations file begins with.
populationsKeyword :: String
populationsKeyword = "spyderisk-populations"

keywords :: [String]
keywords = [populationsKeyword, "about", "population", "arity"]

-- | Read a file.  Refuses a population below 1, an unknown arity, and a name
-- stated twice.
readPopulations :: String -> Either [Defect] Populations
readPopulations src = do
  doc <- lexDocument src
  case checkKeywords keywords doc of
    []  -> pure ()
    bad -> Left bad
  case doc of
    (d : _) | dirKeyword d == populationsKeyword, dirFields d == ["1"] -> pure ()
    (d : _) -> Left [ defect d ("the first line must be " ++ populationsKeyword ++ " 1") ]
    []      -> Left [ Defect 0 "" ("an empty file: the first line must be " ++ populationsKeyword ++ " 1") ]
  let (e1, ps) = partitionEithers [ readPop d   | d <- doc, dirKeyword d == "population" ]
      (e2, as) = partitionEithers [ readArity d | d <- doc, dirKeyword d == "arity" ]
  if null (e1 ++ e2) then pure () else Left (e1 ++ e2)
  case dups (map fst ps) ++ dups (map fst as) of
    [] -> pure ()
    xs -> Left [ Defect 0 "" ("a name is stated twice: " ++ n) | n <- xs ]
  pure (Populations (Map.fromList ps) (Map.fromList as))
  where
    readPop d = do
      fs <- exactly 2 d
      case fs of
        [n, k] -> case readMaybe k of
          Just v | v >= (1 :: Int) -> Right (n, v)
          _ -> Left (defect d "a population is a whole number of at least 1")
        _ -> Left (defect d "unreachable")
    readArity d = do
      fs <- exactly 2 d
      case fs of
        [n, a] -> case arityOfName a of
          Just v  -> Right (n, v)
          Nothing -> Left (defect d "an arity is OneToOne, OneToMany, ManyToOne or AnyAny")
        _ -> Left (defect d "unreachable")
    dups xs = [ x | (x, c) <- Map.toList (Map.fromListWith (+) [ (x, 1 :: Int) | x <- xs ]), c > 1 ]
