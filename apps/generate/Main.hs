{-# LANGUAGE DataKinds #-}

-- | __The Haskell generation engine.__
--
-- @
--   spyderisk-generate domain     S.hs C.hs                         load the two parts, build, report
--   spyderisk-generate structural S.hs TANGIBLE.ttl OUT.ttl         tangible -> structural
--   spyderisk-generate causal     S.hs C.hs STRUCTURAL.ttl OUT.ttl  structural -> causal
--   spyderisk-generate annotate   S.hs C.hs STRUCTURAL.ttl POPULATIONS.txt CAUSAL.ttl OUT.txt DOMAIN.ttl...
--                                                         the causal model's populations and arities
-- @
--
-- @S.hs@ is the domain's structural part and @C.hs@ its causal part. The
-- structural step is given the structural part only: it builds the domain with
-- a causal part that states nothing, and reads no other file. The causal step
-- reads both.
--
-- The domain is read from its files at run time ("Spyderisk.Domain.Load"); the
-- models are read and written as Turtle in the shape the SPARQL pipeline
-- uses ("Spyderisk.Turtle.Model", "Spyderisk.Turtle.Write").
--
-- The structural step writes the tangible file's own triples and what the
-- domain's structural rules derived. The causal step writes the causal graph
-- alone. A population is carried through as a class's cardinality, derived
-- from the recipes generation recorded, at the coarsest scale.
--
-- The annotate step is independent of the engine that wrote @CAUSAL.ttl@: it
-- derives a population for each class and an arity for each edge from the
-- structural model and the populations the modeller stated
-- ("Spyderisk.Turtle.Annotate"), and writes them under the names that file uses
-- ("Spyderisk.Turtle.Annotations"). @DOMAIN.ttl...@ are the domain model's
-- Turtle files.
module Main (main) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import System.Environment (getArgs)
import System.Exit (exitFailure)
import System.IO (hPutStrLn, stderr)

import Math.TypedGraph (qArrows, qObjects, tgBase)
import Spyderisk.Domain.Build (toDomainModel)
import Spyderisk.Domain.Load (loadCausalSource, loadStructuralSource)
import qualified Spyderisk.Domain.Source as S
import Spyderisk.Model.Domain (DomainModel, domainGraph)
import Spyderisk.Exchange.Syntax (renderDefects, renderDocument)
import Spyderisk.Turtle.Annotate (annotate)
import Spyderisk.Turtle.Annotations (writeAnnotations)
import Spyderisk.Turtle.Engine (causalStep, structuralStep)
import Spyderisk.Turtle.Graph
import Spyderisk.Turtle.Populations (readPopulations)

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["domain", s, c] -> domainCmd s c
    ["structural", s, i, o] -> step structuralStep (loadStructural s) i o
    ["causal", s, c, i, o] -> step causalStep (loadBoth s c) i o
    ("annotate" : s : c : st : po : ca : o : dg@(_ : _)) -> annotateCmd s c st po ca o dg
    _ -> die' "usage: spyderisk-generate (domain S.hs C.hs | structural S.hs IN.ttl OUT.ttl | causal S.hs C.hs IN.ttl OUT.ttl | annotate S.hs C.hs STRUCTURAL.ttl POPULATIONS.txt CAUSAL.ttl OUT.txt DOMAIN.ttl...)"

die' :: String -> IO a
die' msg = hPutStrLn stderr ("spyderisk-generate: " ++ msg) >> exitFailure

-- | The domain as the structural step has it: the structural part, and a
-- causal part that states nothing.
loadStructural :: FilePath -> IO DomainModel
loadStructural s = do
  sp <- loadStructuralSource s >>= either die' pure
  build (S.DomainSource "domain" sp S.emptyCausal)

loadBoth :: FilePath -> FilePath -> IO DomainModel
loadBoth s c = do
  sp <- loadStructuralSource s >>= either die' pure
  cp <- loadCausalSource c >>= either die' pure
  build (S.DomainSource "domain" sp cp)

build :: S.DomainSource -> IO DomainModel
build = either (die' . unlines) pure . toDomainModel

domainCmd :: FilePath -> FilePath -> IO ()
domainCmd s c = do
  dm  <- loadBoth s c
  sp  <- loadStructuralSource s >>= either die' pure
  cp  <- loadCausalSource c >>= either die' pure
  putStrLn $ show (length (S.structuralNodes sp) + length (S.causalNodes cp)) ++ " nodes, "
    ++ show (length (S.structuralEdges sp) + length (S.causalEdges cp) + length (S.connectors cp)) ++ " edges, "
    ++ show (length (S.causalRules cp)) ++ " causal rules, "
    ++ show (length (S.structuralRules sp)) ++ " structural rules"
  putStrLn $ "domain graph: " ++ show (Set.size (qObjects (tgBase (domainGraph dm)))) ++ " nodes, "
    ++ show (Map.size (qArrows (tgBase (domainGraph dm)))) ++ " edges"

step :: (DomainModel -> Graph -> Either String String) -> IO DomainModel -> FilePath -> FilePath -> IO ()
step f load i o = do
  dm  <- load
  g   <- readTurtleFile i >>= either die' pure
  out <- either die' pure (f dm g)
  writeFile o out

annotateCmd :: FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> FilePath -> [FilePath] -> IO ()
annotateCmd s c st po ca o dg = do
  dm <- loadBoth s c
  structural <- readTurtleFile st >>= either die' pure
  causalG    <- readTurtleFile ca >>= either die' pure
  domainG    <- readTurtleFiles dg >>= either die' pure
  stated     <- readFile po >>= either (die' . ((po ++ ": ") ++) . renderDefects) pure . readPopulations
  (an, notes) <- either (die' . renderDefects) pure (annotate dm domainG structural stated causalG)
  mapM_ (hPutStrLn stderr . ("note: " ++)) notes
  out <- either (die' . renderDefects) pure
           (renderDocument (writeAnnotations (Just "derived from the structural model and populations.txt") an))
  writeFile o out
