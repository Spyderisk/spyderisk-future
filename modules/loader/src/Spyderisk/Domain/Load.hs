{-# LANGUAGE TemplateHaskell #-}

-- | __Reading a domain file__: a Haskell module that states one part of a
-- domain model, compiled and evaluated at run time by the GHC the program was
-- built with.
--
-- A domain is two files, one for each part. The module is named @Domain@,
-- imports "Spyderisk.Domain.Source" and nothing else, and defines
-- @structuralTables :: StructuralSource@ or @causalTables :: CausalSource@ — exactly what
-- 'Spyderisk.Domain.Build.renderStructural' and
-- 'Spyderisk.Domain.Build.renderCausal' write. A part is loaded without the
-- other, so the structural part can be read, and its stage run, with the
-- causal file absent.
--
-- == Nothing is shared with the interpreter
--
-- "Spyderisk.Domain.Source" imports nothing, so the loader carries its text
-- inside the program and hands it to the interpreter as one of the modules to
-- load beside the file. The interpreter therefore needs no package database,
-- and a program that loads a domain runs from anywhere. What comes back is
-- the value's @show@, read again with the compiled-in type: no type is shared
-- between the two worlds, and the one thing that crosses is text.
--
-- == What loading a file means
--
-- A domain file is /code/. Loading it compiles it and evaluates one value, and
-- a module can do more than state tables, so a domain folder is trusted the
-- way a build script is. The interpreter is run with Safe Haskell, which
-- refuses the two ways a module has of running something at load time —
-- Template Haskell, and the unsafe escapes ('System.IO.Unsafe', say).
-- A file can still loop or exhaust memory.
--
-- A file is expected to be in the subset "Spyderisk.Domain.Source" defines,
-- which a parser could replace this loader for without a change to any file.
module Spyderisk.Domain.Load
  ( loadDomainSource
  , loadStructuralSource
  , loadCausalSource
  ) where

import Control.Exception (SomeException, try)
import Control.Monad (unless)
import Data.Char (ord)
import Data.List (foldl')
import Language.Haskell.Interpreter
import Language.Haskell.TH (runIO, stringE)
import Language.Haskell.TH.Syntax (addDependentFile)
import System.Directory (createDirectoryIfMissing, doesFileExist, getTemporaryDirectory)
import System.FilePath ((</>), takeDirectory)

import Spyderisk.Domain.Source (CausalSource, DomainSource(..), StructuralSource)

-- The text of the module the interpreter is given.
sourceText :: String
sourceText = $(do addDependentFile "modules/core/src/Spyderisk/Domain/Source.hs"
                  runIO (readFile "modules/core/src/Spyderisk/Domain/Source.hs") >>= stringE)

-- | A domain from its structural file and its causal file, under a name.
loadDomainSource :: String -> FilePath -> FilePath -> IO (Either String DomainSource)
loadDomainSource nm sFile cFile = do
  s <- loadStructuralSource sFile
  c <- loadCausalSource cFile
  pure (DomainSource nm <$> s <*> c)

-- | Evaluate @structuralTables@ from a structural file.  A compile error is returned
-- with GHC's message, and so is a file whose value does not read back.
loadStructuralSource :: FilePath -> IO (Either String StructuralSource)
loadStructuralSource = loadValue "structuralTables"

-- | Evaluate @causalTables@ from a causal file; see 'loadStructuralSource'.
loadCausalSource :: FilePath -> IO (Either String CausalSource)
loadCausalSource = loadValue "causalTables"

loadValue :: Read a => String -> FilePath -> IO (Either String a)
loadValue binding path = do
  sourceFile <- sourceModuleFile
  r <- runInterpreter $ do
    set [languageExtensions := [Safe]]
    loadModules [sourceFile, path]
    setTopLevelModules ["Domain"]
    interpret ("show " ++ binding) (as :: String)
  pure $ case r of
    Left e  -> Left (message e)
    Right t -> case reads t of
      [(d, rest)] | all (== ' ') rest || null rest -> Right d
      _ -> Left (path ++ ": the value of " ++ binding ++ " could not be read back")
  where
    message (WontCompile es) = unlines (map errMsg es)
    message (UnknownError e) = e
    message (NotAllowed e)   = e
    message (GhcException e) = e

-- The embedded module, written where the interpreter can read it: a fixed
-- name per content, so concurrent callers write the same bytes.
sourceModuleFile :: IO FilePath
sourceModuleFile = do
  tmp <- getTemporaryDirectory
  let h = foldl' (\a c -> (a * 31 + ord c) `mod` 1000000007) (7 :: Int) sourceText
      file = tmp </> ("spyderisk-domain-source-" ++ show h) </> "Spyderisk" </> "Domain" </> "Source.hs"
  there <- doesFileExist file
  unless there $ do
    createDirectoryIfMissing True (takeDirectory file)
    _ <- try (writeFile file sourceText) :: IO (Either SomeException ())
    pure ()
  pure file
