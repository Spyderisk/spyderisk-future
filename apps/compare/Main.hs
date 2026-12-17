-- | __Compare two statements of the same thing.__
--
-- @
--   spyderisk-compare domain S.ttl C.ttl S.hs C.hs
--   spyderisk-compare structural --domain S.hs A.ttl B.ttl
--   spyderisk-compare causal     --domain S.ttl --domain C.ttl A.ttl B.ttl
--
-- @S@ and @C@ are the structural and the causal part of a domain model, each
-- in Turtle (@.ttl@) and as Haskell tables (@.hs@).
-- @
--
-- Exit status 0 when they agree, 1 when they differ, 2 on a usage error or a
-- file that cannot be read.
module Main (main) where

import System.Environment (getArgs)
import System.Exit (ExitCode(..), exitWith)
import System.IO (hPutStrLn, stderr)

import Math.Isomorphism (Verdict(..))
import Spyderisk.Domain.Build (toDomainModel)
import Spyderisk.Domain.Compare
import Spyderisk.Domain.Load (loadDomainSource, loadStructuralSource)
import Spyderisk.Domain.Source (emptyCausal)
import qualified Spyderisk.Domain.Source as S
import Spyderisk.Exchange.Syntax (renderDefects)
import Spyderisk.Turtle.Compare
import Spyderisk.Turtle.Domain (readDomainTables)
import Spyderisk.Turtle.Graph (Graph, readTurtleFile, readTurtleFiles)

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["domain", st, ct, sh, ch] -> domainCmd [st, ct] sh ch
    ["structural", "--domain", d, a, b] -> structuralCmd d a b
    ["causal", "--domain", d1, "--domain", d2, a, b] -> causalCmd [d1, d2] a b
    _ -> usage

usage :: IO a
usage = do
  hPutStrLn stderr "usage: spyderisk-compare domain S.ttl C.ttl S.hs C.hs"
  hPutStrLn stderr "       spyderisk-compare structural --domain S.hs A.ttl B.ttl"
  hPutStrLn stderr "       spyderisk-compare causal --domain S.ttl --domain C.ttl A.ttl B.ttl"
  exitWith (ExitFailure 2)

bad :: String -> IO a
bad msg = hPutStrLn stderr ("spyderisk-compare: " ++ msg) >> exitWith (ExitFailure 2)

turtle :: FilePath -> IO Graph
turtle f = readTurtleFile f >>= either bad pure

domainCmd :: [FilePath] -> FilePath -> FilePath -> IO ()
domainCmd ttls sh ch = do
  g <- readTurtleFiles ttls >>= either bad pure
  src <- loadDomainSource "domain" sh ch >>= either bad pure
  left <- either (bad . renderDefects) pure (readDomainTables g)
  let (right, notes) = tablesOfSource src
      r = compareDomains left right
      ls = renderReport (unwords ttls) (unwords [sh, ch]) r
  mapM_ putStrLn ls
  mapM_ (putStrLn . ("note: " ++)) notes
  if null ls then putStrLn "the two statements agree" >> exitWith ExitSuccess
             else exitWith (ExitFailure 1)

structuralCmd :: FilePath -> FilePath -> FilePath -> IO ()
structuralCmd d a b = do
  sp <- loadStructuralSource d >>= either bad pure
  dm <- either (bad . unlines) pure (toDomainModel (S.DomainSource "domain" sp emptyCausal))
  ga <- turtle a
  gb <- turtle b
  verdict dm ga gb
  where
    verdict dm ga gb = case compareStructural dm ga gb of
      Left e  -> bad (renderDefects e)
      Right v -> report a b v

causalCmd :: [FilePath] -> FilePath -> FilePath -> IO ()
causalCmd ds a b = do
  gd <- readTurtleFiles ds >>= either bad pure
  ga <- turtle a
  gb <- turtle b
  case compareCausal gd ga gb of
    Left e  -> bad (renderDefects e)
    Right v -> report a b v

report :: FilePath -> FilePath -> Verdict -> IO ()
report a b v = do
  mapM_ putStrLn (describe a b v)
  exitWith (case v of Isomorphic _ -> ExitSuccess; _ -> ExitFailure 1)
