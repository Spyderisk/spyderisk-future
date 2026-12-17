{-# LANGUAGE DataKinds #-}

-- | __Priors, in a file of their own.__  One of the two files that cross the
-- boundary, alongside "Spyderisk.Exchange.Result" (the answers): nothing about
-- a causal model at all, just the three statements
-- "Spyderisk.Exchange.Values" makes about exogenous likelihoods.
--
-- @
--   spyderisk-priors 1
--   about      the live risk register snapshot, 2026-10-06
--
--   scale      likelihood ordinal5
--
--   prior      default LMedium
--   prior      type    PolicedInside LHigh
--   prior      class   Office-World-PolicedInsideClass LVeryHigh
-- @
--
-- == Why a file of its own
--
-- A causal model is generated, and carries no likelihood. The likelihoods are
-- a modeller's to state, change on a different schedule from the model, and
-- may come from somewhere else entirely — a live feed, say — so they reach the
-- calculator as a document of their own, read alongside the model.
--
-- The header keyword is its own (@spyderisk-priors@, not
-- @spyderisk-result@), so that handing this reader a result file, or the
-- result reader a priors file, is an immediate, named refusal rather than
-- something that parses into an empty priors set.
--
-- == The merge is additive, one layer at a time
--
-- A population's correlation is also stated by the model (its
-- @population_correlation@), and a priors file may name more correlated
-- classes; 'mergePriorStatements' joins the priors file's statements with
-- what the other source already says, a layer at a time: where both state
-- something at the /same/ layer (both a @prior type@ for the same type, say)
-- the priors file wins; where the priors file is silent at a layer the other
-- used, that statement still applies. After it,
-- 'Spyderisk.Exchange.Values.resolvePriors'\'s @class > type > default@
-- precedence runs exactly as it does for one source — which source a
-- statement came from never decides a tie; only that precedence does.
--
-- Checked in "Test.Spyderisk.ExchangeSpec".
module Spyderisk.Exchange.Priors
  ( -- * A priors file's own statements
    PriorStatements(..)
  , noPriorStatements
    -- * Writing and reading
  , writePriorsFile
  , readPriorsFile
    -- * Combining with what the model already says
  , mergePriorStatements
    -- * The format's own constants
  , priorsKeyword
  , priorsVersion
  , priorsKeywords
  ) where

import Data.Either (partitionEithers)
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import qualified Data.Set as Set
import Data.Set (Set)

import Math.TypedGraph (NodeId(..))
import Spyderisk.Model.Sort (Nid(..), Sort(..))
import Spyderisk.Exchange.Scale
import Spyderisk.Exchange.Syntax
import Spyderisk.Exchange.Values (Values(..))

-- ---------------------------------------------------------------------------
-- The document

-- | __What a priors file states.__  The same statements
-- "Spyderisk.Exchange.Values"'s 'Values' makes about exogenous likelihoods —
-- the three prior layers and which classes are correlated — and nothing
-- else: no population, because a priors file names no class to attach one to
-- as anything other than a name it does not otherwise define.
data PriorStatements i = PriorStatements
  { psDefault    :: Maybe i
    -- ^ What an exogenous class matched by no other line reads.
  , psByType     :: Map (Nid 'Domain) i
  , psByClass    :: Map (Nid 'System) i
  , psCorrelated :: Set (Nid 'System)
    -- ^ Every class this file states is
    -- 'Spyderisk.Likelihood.Input.Correlation.Correlated'. See
    -- 'Spyderisk.Exchange.Values.valCorrelated'.
  } deriving (Eq, Show)

-- | A priors file that states nothing.
noPriorStatements :: PriorStatements i
noPriorStatements = PriorStatements Nothing Map.empty Map.empty Set.empty

-- | The keyword the first line of a priors file must begin with.
priorsKeyword :: String
priorsKeyword = "spyderisk-priors"

-- | The only version this module reads or writes.
priorsVersion :: Int
priorsVersion = 1

-- | __Every keyword a priors file may use.__  As with the other two formats,
-- checked once over the whole document by 'checkKeywords'.
priorsKeywords :: [String]
priorsKeywords = [priorsKeyword, "about", "scale", "prior", "correlated"]

-- ---------------------------------------------------------------------------
-- Writing

-- | __A priors file's statements, as the sections of a file.__
--
-- \(O(n \log n)\) for \(n\) statements.
writePriorsFile :: Scale i -> Maybe String -> PriorStatements i -> [Section]
writePriorsFile si about ps =
  [ Section [ "generated; see Spyderisk.Exchange.Priors for the grammar" ]
      ( Directive priorsKeyword [show priorsVersion] 0
      : [ Directive "about" (words a) 0 | Just a <- [about] ] )
  , section "the scale the priors below are stated on"
      [ Directive "scale" ["likelihood", scaleName si] 0 ]
  , section "exogenous priors; class beats type beats default"
      ( [ Directive "prior" ["default", scaleShow si v] 0
        | Just v <- [psDefault ps] ]
     ++ [ Directive "prior" ["type", n, scaleShow si v] 0
        | (Nid (NodeId n), v) <- Map.toList (psByType ps) ]
     ++ [ Directive "prior" ["class", n, scaleShow si v] 0
        | (Nid (NodeId n), v) <- Map.toList (psByClass ps) ] )
  , section "correlated; a class with no line here is read as independent"
      [ Directive "correlated" [n] 0
      | Nid (NodeId n) <- Set.toList (psCorrelated ps) ]
  ]

-- ---------------------------------------------------------------------------
-- Reading

-- | __A priors file, read at a given likelihood scale.__
--
-- Refuses a file at the wrong scale, exactly as "Spyderisk.Exchange.Values"
-- does for the combined format, and for the same reason: never silently
-- convert.
--
-- \(O(n \log n)\) for \(n\) directives.
readPriorsFile :: Scale i -> String -> Either [Defect] (Maybe String, PriorStatements i)
readPriorsFile si src = do
  doc <- lexDocument src
  case checkKeywords priorsKeywords doc of
    []  -> pure ()
    bad -> Left bad
  _ <- header doc
  let priorDirs = [ d | d <- doc, dirKeyword d == "prior" ]
      declared  = [ v | d <- doc, dirKeyword d == "scale"
                      , ["likelihood", v] <- [dirFields d] ]
  () <- case declared of
    (d : _) -> either (Left . pure . Defect 0 "") (const (Right ())) (sameScale si d)
    []      -> if null priorDirs
               then Right ()
               else Left [ Defect 0 "" "a prior is stated but the file \
                                       \declares no likelihood scale to \
                                       \read it at" ]
  let correlatedDirs = [ d | d <- doc, dirKeyword d == "correlated" ]
      (errs, stmts) = partitionPriors priorDirs
      (cerrs, corrs) = partitionEithers (map readCorrelated correlatedDirs)
  if not (null (errs ++ cerrs)) then Left (errs ++ cerrs) else pure ()
  let dupDefaults =
        [ defect d "a second prior default"
        | (_ : ds) <- [[ x | x <- priorDirs, take 1 (dirFields x) == ["default"] ]]
        , d <- ds ]
  if not (null dupDefaults) then Left dupDefaults else pure ()
  pure
    ( firstOf "about" doc
    , PriorStatements
        { psDefault    = case [ v | PDefault v <- stmts ] of
            (v : _) -> Just v
            []      -> Nothing
        , psByType     = Map.fromList [ (Nid (NodeId n), v) | PType  n v <- stmts ]
        , psByClass    = Map.fromList [ (Nid (NodeId n), v) | PClass n v <- stmts ]
        , psCorrelated = Set.fromList corrs
        }
    )
  where
    readCorrelated d = do
      fs <- exactly 1 d
      case fs of
        [n] -> Right (Nid (NodeId n) :: Nid 'System)
        _   -> Left (defect d "unreachable")
    header [] = Left [ Defect 0 "" ("an empty file: the first line must be "
                                      ++ priorsKeyword ++ " " ++ show priorsVersion) ]
    header (d : _)
      | dirKeyword d /= priorsKeyword =
          Left [ defect d ("the first line must be " ++ priorsKeyword) ]
      | dirFields d /= [show priorsVersion] =
          Left [ defect d ("this reader knows version " ++ show priorsVersion) ]
      | otherwise = Right ()

    firstOf k doc' = case [ unwords (dirFields d) | d <- doc', dirKeyword d == k ] of
      (x : _) -> Just x
      []      -> Nothing

    readPrior d = case dirFields d of
      ["default", lit] -> PDefault <$> lit' d lit
      ["type",  n, lit] -> PType  n <$> lit' d lit
      ["class", n, lit] -> PClass n <$> lit' d lit
      _ -> Left (defect d "prior takes: default <value>, type <type> <value>, \
                          \or class <class> <value>")

    lit' d lit = case scaleRead si lit of
      Just v  -> Right v
      Nothing -> Left (defect d (show lit ++ " is not a value on the "
                                    ++ scaleName si ++ " scale"))

    partitionPriors ds = (lefts, rights)
      where
        results = map readPrior ds
        lefts   = [ e | Left e  <- results ]
        rights  = [ v | Right v <- results ]

-- One prior statement, before it is filed by kind.
data PriorStmt i = PDefault i | PType String i | PClass String i

-- ---------------------------------------------------------------------------
-- Combining with a causal-model file's own priors

-- | __Override a model file's own priors with a priors file's, one layer at
-- a time.__
--
-- @'Map.union'@ with the priors file's map on the left: a statement the
-- priors file makes at a given layer (default, a type, a class) replaces the
-- model file's statement at that /same/ layer; a layer the priors file is
-- silent about keeps whatever the model file said. The usual @class > type >
-- default@ precedence ('Spyderisk.Exchange.Values.resolvePriors') then runs
-- on the result exactly as it does for one file, so which file a statement
-- came from is never itself what decides a tie.
--
-- 'valCorrelated' is unioned the same way — a priors file's @correlated@
-- statements add to, rather than replace, the model file's own, since there
-- is only one layer to this annotation and nothing for it to override
-- within a single class.
--
-- The 'Values.valPopulations' field is untouched — a priors file carries no
-- population, and this never claims to.
--
-- \(O(n \log n)\) for \(n\) statements, from the three 'Map.union's\/'Set.union's.
mergePriorStatements :: PriorStatements i -> Values i p -> Values i p
mergePriorStatements ps vs = vs
  { valPriorDefault = case psDefault ps of
      Just v  -> Just v
      Nothing -> valPriorDefault vs
  , valPriorByType  = psByType  ps `Map.union` valPriorByType  vs
  , valPriorByClass = psByClass ps `Map.union` valPriorByClass vs
  , valCorrelated   = psCorrelated ps `Set.union` valCorrelated vs
  }
