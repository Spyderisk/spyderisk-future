{-# LANGUAGE PatternSynonyms #-}

-- | __The populations and arities of a causal model, in a file of their own.__
--
-- A causal model is generated, and a Turtle causal model has no word for how
-- many instances a class stands for or how an edge is wired, beyond one
-- Singleton\/NonSingleton bit.  Those are annotations on the model, not part of
-- it, and they reach the calculator in a document of their own, next to the
-- priors:
--
-- @
--   spyderisk-annotations 1
--   about      derived from tangible_model.ttl and populations.txt
--
--   scale      population count
--
--   population Office-Fire 3
--   population S.F.S.1-Office 3
--
--   arity      causedBy__S.F.S.1-Office__Office-Fire OneToOne
-- @
--
-- Every name is the one the reader gives the class or the edge it reads from the
-- causal model the file is written for, so a file is for one causal model.
-- "Spyderisk.Turtle.Annotate" writes it; "Spyderisk.Turtle.Input" reads it.
--
-- == The scale is stated, and checked
--
-- Populations are counts.  A caller that runs the model at another population
-- scale applies a named conversion to the counts it reads
-- ('Spyderisk.Likelihood.Impl.Value.Ordinal.opopOf' for the ordinal scale); a
-- reader never converts on its way past.
--
-- Checked in "Test.Turtle.AnnotateSpec".
module Spyderisk.Turtle.Annotations
  ( Annotations(..)
  , noAnnotations
  , writeAnnotations
  , readAnnotations
  , annotationsKeyword
  , annotationsVersion
  , arityName
  , arityOfName
  ) where

import Data.Either (partitionEithers)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Text.Read (readMaybe)

import Spyderisk.Exchange.Syntax
import Spyderisk.Vocab.Cardinality (Arity, pattern AnyAny, pattern ManyToOne, pattern OneToMany, pattern OneToOne)

-- | What a file states.
data Annotations = Annotations
  { anPopulations :: Map String Int
    -- ^ By class name; a count of instances, at least 1.
  , anArities     :: Map String Arity
    -- ^ By edge name.
  } deriving (Eq, Show)

-- | A file that states nothing.
noAnnotations :: Annotations
noAnnotations = Annotations Map.empty Map.empty

-- | The keyword the first line of an annotations file begins with.
annotationsKeyword :: String
annotationsKeyword = "spyderisk-annotations"

-- | The only version this module reads or writes.
annotationsVersion :: Int
annotationsVersion = 1

annotationsKeywords :: [String]
annotationsKeywords = [annotationsKeyword, "about", "scale", "population", "arity"]

-- | An arity's name, as the file writes it.
arityName :: Arity -> String
arityName = show

-- | An arity from its name; 'Nothing' for anything but the four.
arityOfName :: String -> Maybe Arity
arityOfName "OneToOne"  = Just OneToOne
arityOfName "OneToMany" = Just OneToMany
arityOfName "ManyToOne" = Just ManyToOne
arityOfName "AnyAny"    = Just AnyAny
arityOfName _           = Nothing

-- | The sections of a file.  \(O(n \log n)\) for \(n\) statements.
writeAnnotations :: Maybe String -> Annotations -> [Section]
writeAnnotations about an =
  [ Section [ "generated; see Spyderisk.Turtle.Annotations for the grammar" ]
      ( Directive annotationsKeyword [show annotationsVersion] 0
      : [ Directive "about" (words a) 0 | Just a <- [about] ] )
  , section "the scale the populations are stated on"
      [ Directive "scale" ["population", "count"] 0 ]
  , section "how many instances each class stands for"
      [ Directive "population" [n, show k] 0 | (n, k) <- Map.toList (anPopulations an) ]
  , section "how each edge is wired"
      [ Directive "arity" [e, arityName a] 0 | (e, a) <- Map.toList (anArities an) ]
  ]

-- | Read a file.  Refuses a population scale other than @count@, a population
-- below 1, an unknown arity, and a name stated twice.
readAnnotations :: String -> Either [Defect] (Maybe String, Annotations)
readAnnotations src = do
  doc <- lexDocument src
  case checkKeywords annotationsKeywords doc of
    []  -> pure ()
    bad -> Left bad
  _ <- header doc
  let scales = [ d | d <- doc, dirKeyword d == "scale" ]
  case [ defect d "the only population scale this reader knows is count"
       | d <- scales, dirFields d /= ["population", "count"] ] of
    []  -> pure ()
    bad -> Left bad
  let pops    = [ readPop d    | d <- doc, dirKeyword d == "population" ]
      arities = [ readArity d  | d <- doc, dirKeyword d == "arity" ]
      (e1, ps) = partitionEithers pops
      (e2, as) = partitionEithers arities
  if null (e1 ++ e2) then pure () else Left (e1 ++ e2)
  case (dups (map fst ps), dups (map fst as)) of
    ([], []) -> pure ()
    (xs, ys) -> Left [ Defect 0 "" ("a name is stated twice: " ++ n) | n <- xs ++ ys ]
  pure ( firstOf "about" doc
       , Annotations (Map.fromList ps) (Map.fromList as) )
  where
    header [] = Left [ Defect 0 "" ("an empty file: the first line must be "
                                      ++ annotationsKeyword ++ " " ++ show annotationsVersion) ]
    header (d : _)
      | dirKeyword d /= annotationsKeyword =
          Left [ defect d ("the first line must be " ++ annotationsKeyword) ]
      | dirFields d /= [show annotationsVersion] =
          Left [ defect d ("this reader knows version " ++ show annotationsVersion) ]
      | otherwise = Right ()
    firstOf k doc = case [ unwords (dirFields d) | d <- doc, dirKeyword d == k ] of
      (x : _) -> Just x
      []      -> Nothing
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
        [e, a] -> case arityOfName a of
          Just v  -> Right (e, v)
          Nothing -> Left (defect d "an arity is OneToOne, OneToMany, ManyToOne or AnyAny")
        _ -> Left (defect d "unreachable")
    dups xs = [ x | (x, c) <- Map.toList (Map.fromListWith (+) [ (x, 1 :: Int) | x <- xs ]), c > 1 ]
