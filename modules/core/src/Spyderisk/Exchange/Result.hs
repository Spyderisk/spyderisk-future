{-# LANGUAGE DataKinds #-}

-- | __The answers, in a file.__  The other direction of the boundary: a caller
-- outside this library hands the calculator a model (a generated causal model
-- in Turtle) and priors ("Spyderisk.Exchange.Priors"), and gets this back.
--
-- @
--   spyderisk-result 1
--   about      the office case study            the input's about line, echoed
--   scale      likelihood ordinal5               how to read the values below
--   solver     junction-tree                    what ran -- not in the input, by design
--   status     converged
--   width      7
--
--   warning    dropped-causes  LockedDoor-World  FireEscape-World
--   warning    approximated    PopulationBlind
--   warning    width-exceeded  4 7
--
--   value      Office-World-Accessible  LHigh
--   value      LossOfAccess-World       LMedium
-- @
--
-- The same grammar as the priors file ("Spyderisk.Exchange.Syntax"), so a
-- reader already written for one reads the other.
--
-- == Why the solver is here and not in the input
--
-- Which carrier and which algorithm ran is a statement about the
-- /calculation/, so it is chosen at the call and appears in no input file —
-- the same file is meant to be run through several.  A result is a record of
-- one run, so it is exactly where that belongs, and a result with no @solver@
-- line would be an answer nobody could reproduce.
--
-- == Classes, not network nodes
--
-- 'Spyderisk.Infer.Result' is keyed by the /lifted network's/ node
-- identifiers, which are positions in a graph this library built and no
-- caller has seen. 'writeResult' takes the map back to causal-model classes
-- that 'Spyderisk.Infer.Solver.Translate.toNetwork' returns, and writes those
-- names.
--
-- __Synthetic OR nodes are not written.__ They are in the network and in no
-- model: the lift inserts one wherever a threat is caused by a
-- trustworthiness attribute with a dual behaviour, and they have no name a
-- caller could act on. So a result file names fewer classes than the network
-- has nodes, and fewer than the model declares — the model's classes that no
-- causal edge touches never reach the network at all.
--
-- == The spellings are chosen, not derived
--
-- @converged@, @dropped-causes@, @population-blind@ and the rest are written
-- out here rather than taken from a 'Show' instance. A wire format whose
-- grammar is a derived instance changes when a constructor is renamed, and
-- the renaming looks like a refactor. 'readResult' and 'readWarning' are the
-- inverses, and @exchange\/X6-a-result-round-trips@ checks that they stay
-- inverse.
--
-- Checked in "Test.Spyderisk.ExchangeSpec".
module Spyderisk.Exchange.Result
  ( -- * A result, as an exchange file carries it
    ResultFile(..)
  , RunRecord(..)
  , noRecord
    -- * Writing and reading
  , writeResult
  , readResult
    -- * The format's own constants
  , resultKeyword
  , resultVersion
  , resultKeywords
    -- * The spellings
  , showStatus
  , showWarning
  , readWarning
  ) where

import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.List (sortOn)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)

import qualified Math.Graph as G
import Math.TypedGraph (NodeId(..))
import Spyderisk.Infer (Result(..), Status(..), Warning(..))
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics
       (Approximation(..))
import Spyderisk.Model.Sort (Nid(..), Sort(..))
import Spyderisk.Exchange.Scale
import Spyderisk.Exchange.Syntax

-- ---------------------------------------------------------------------------
-- The document

-- | __What ran.__  Everything a result records that the input did not say,
-- which is exactly the part a caller chose when calling.
data RunRecord = RunRecord
  { rrAbout   :: Maybe String
    -- ^ The input file's @about@ line, echoed, so a result can be matched to
    -- the model it answers.
  , rrSolver  :: String
    -- ^ The algorithm, as its caller names it.  Free text: a carrier is
    -- named @Tab P@ and not @Tab-P@, so these two fields are read back with
    -- 'unwords' the way @about@ is, rather than being held to the identifier
    -- rule the model's names obey.
  , rrCarrier :: String
    -- ^ The carrier it ran at.  Free text; see 'rrSolver'.
  } deriving (Eq, Show)

-- | A run that records nothing about itself.  For a caller with no names to
-- give; the two fields are then written as @-@.
noRecord :: RunRecord
noRecord = RunRecord Nothing "-" "-"

-- | __What a result file denotes.__
data ResultFile o = ResultFile
  { rfRecord   :: RunRecord
  , rfStatus   :: Status
  , rfWidth    :: Maybe Int
  , rfWarnings :: [Warning]
  , rfValues   :: Map (Nid 'System) o
    -- ^ One per /named/ class the network answered; see the module header on
    -- why that is fewer than the model declares.
  } deriving (Eq, Show)

-- | The keyword the first line of a result file must begin with.
resultKeyword :: String
resultKeyword = "spyderisk-result"

-- | The only version this module reads or writes.
resultVersion :: Int
resultVersion = 1

-- | __Every keyword a result file may use.__  As with the input format, the
-- check that a file uses no other is made once, over the whole document.
resultKeywords :: [String]
resultKeywords =
  [ resultKeyword, "about", "scale", "solver", "carrier", "status", "width"
  , "warning", "value" ]

-- ---------------------------------------------------------------------------
-- The spellings

-- | A status, as one or two fields.
showStatus :: Status -> [String]
showStatus Converged           = ["converged"]
showStatus (BudgetExhausted n) = ["budget-exhausted", show n]

-- | A warning, as its fields.
--
-- The class list of 'DroppedCauses' is written by name where a name is known,
-- and skipped where it is not: a dropped cause that is a synthetic node cannot
-- happen — the lift gives synthetic nodes no incoming model edge — so nothing
-- is lost in practice, and inventing a spelling for a node the caller cannot
-- see would be worse than omitting it.
showWarning :: (G.NodeId -> Maybe String) -> Warning -> [String]
showWarning nameOf (DroppedCauses cs) =
  "dropped-causes" : [ n | c <- cs, Just n <- [nameOf c] ]
showWarning _ (Approximated a)    = ["approximated", showApprox a]
showWarning _ (WidthExceeded a b) = ["width-exceeded", show a, show b]

showApprox :: Approximation -> String
showApprox FullFrame          = "full-frame"
showApprox FixedFrame         = "fixed-frame"
showApprox PopulationBlind    = "population-blind"
showApprox (Retracts Nothing) = "retracts"
showApprox (Retracts (Just e)) = "retracts=" ++ show e

-- | The inverse of 'showWarning', as far as one exists.
--
-- 'DroppedCauses' comes back with an __empty__ class list: the names it
-- carries are causal-model classes and its type holds network nodes, and this
-- module is not the place to invent a network. A reader wanting the names
-- reads the directive's fields. Everything else round-trips exactly.
readWarning :: [String] -> Maybe Warning
readWarning ("dropped-causes" : _)      = Just (DroppedCauses [])
readWarning ["approximated", a]         = Approximated <$> readApprox a
readWarning ["width-exceeded", a, b]    =
  case (reads a, reads b) of
    ([(x, "")], [(y, "")]) -> Just (WidthExceeded x y)
    _                      -> Nothing
readWarning _                           = Nothing

readApprox :: String -> Maybe Approximation
readApprox "full-frame"       = Just FullFrame
readApprox "fixed-frame"      = Just FixedFrame
readApprox "population-blind" = Just PopulationBlind
readApprox "retracts"         = Just (Retracts Nothing)
readApprox s
  | ("retracts=", e) <- splitAt 9 s
  , [(d, "")] <- reads e = Just (Retracts (Just d))
  | otherwise            = Nothing

-- ---------------------------------------------------------------------------
-- Writing

-- | __A run's answers, as the sections of a file.__
--
-- The map back to causal-model classes is the second component of
-- 'Spyderisk.Infer.Solver.Translate.toNetwork'; a network node absent from it
-- is synthetic and is not written.
--
-- Values come out in class-name order, so two results of the same model are
-- comparable line by line whatever order the solver answered in.
--
-- \(O(n \log n)\) for \(n\) classes.
writeResult
  :: Scale o
  -> IntMap (Nid 'System)   -- ^ network node to causal-model class
  -> RunRecord
  -> Result o
  -> [Section]
writeResult so back rr r =
  [ Section [ "generated; see Spyderisk.Exchange.Result for the grammar" ]
      ( [ Directive resultKeyword [show resultVersion] 0 ]
     ++ [ Directive "about" (words a) 0 | Just a <- [rrAbout rr] ]
     ++ [ Directive "scale"   ["likelihood", scaleName so] 0
        , Directive "solver"  (words (rrSolver rr)) 0
        , Directive "carrier" (words (rrCarrier rr)) 0
        , Directive "status"  (showStatus (resStatus r)) 0
        , Directive "width"   [maybe "-" show (resWidth r)] 0
        ] )
  , section "what the run noticed that the caller did not ask"
      [ Directive "warning" (showWarning nameOf w) 0 | w <- resWarnings r ]
  , section "one line per class the network answered"
      [ Directive "value" [n, scaleShow so v] 0
      | (n, v) <- sortOn fst named ]
  ]
  where
    nameOf (G.NodeId i) = case IntMap.lookup i back of
      Just (Nid (NodeId n)) -> Just n
      Nothing               -> Nothing

    named = [ (n, v) | (c, v) <- Map.toList (resValues r), Just n <- [nameOf c] ]

-- ---------------------------------------------------------------------------
-- Reading

-- | __A result file, read at a scale.__
--
-- For a caller comparing two runs, and for the specification suite, which
-- compares a run against a committed file rather than against a number in a
-- test.
readResult :: Scale o -> String -> Either [Defect] (ResultFile o)
readResult so src = do
  doc <- lexDocument src
  case checkKeywords resultKeywords doc of
    []  -> pure ()
    bad -> Left bad
  _ <- header doc
  st <- one "status" doc >>= status
  w  <- one "width" doc >>= width
  vs <- traverse value [ d | d <- doc, dirKeyword d == "value" ]
  ws <- traverse warning [ d | d <- doc, dirKeyword d == "warning" ]
  pure ResultFile
    { rfRecord = RunRecord
        { rrAbout   = firstOf "about" doc
        , rrSolver  = maybe "-" id (firstOf "solver" doc)
        , rrCarrier = maybe "-" id (firstOf "carrier" doc)
        }
    , rfStatus   = st
    , rfWidth    = w
    , rfWarnings = ws
    , rfValues   = Map.fromList vs
    }
  where
    header [] = Left [ Defect 0 "" ("an empty file: the first line must be "
                                      ++ resultKeyword ++ " " ++ show resultVersion) ]
    header (d : _)
      | dirKeyword d /= resultKeyword =
          Left [ defect d ("the first line must be " ++ resultKeyword) ]
      | dirFields d /= [show resultVersion] =
          Left [ defect d ("this reader knows version " ++ show resultVersion) ]
      | otherwise = Right ()

    firstOf k doc' = case [ unwords (dirFields d) | d <- doc', dirKeyword d == k ] of
      (x : _) -> Just x
      []      -> Nothing

    one k doc' = case [ d | d <- doc', dirKeyword d == k ] of
      [d] -> Right d
      []  -> Left [ Defect 0 "" ("a result file must state " ++ k) ]
      ds  -> Left [ defect d ("a second " ++ k) | d <- drop 1 ds ]

    status d = case dirFields d of
      ["converged"]            -> Right Converged
      ["budget-exhausted", n]
        | [(i, "")] <- reads n -> Right (BudgetExhausted i)
      _ -> Left [ defect d "status is converged, or budget-exhausted <n>" ]

    width d = case dirFields d of
      ["-"]                  -> Right Nothing
      [n] | [(i, "")] <- reads n -> Right (Just i)
      _ -> Left [ defect d "width is a number, or - where the algorithm builds no tree" ]

    value d = case dirFields d of
      [n, lit] -> case scaleRead so lit of
        Just v  -> Right (Nid (NodeId n) :: Nid 'System, v)
        Nothing -> Left [ defect d (show lit ++ " is not a value on the "
                                      ++ scaleName so ++ " scale") ]
      _ -> Left [ defect d "value takes a class and a value" ]

    warning d = case readWarning (dirFields d) of
      Just w  -> Right w
      Nothing -> Left [ defect d "not a warning this reader knows" ]
