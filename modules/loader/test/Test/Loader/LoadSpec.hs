-- | __Loading a domain file.__
--
-- @
--   L1  the bundled domain file reads as the bundled domain
--   L2  a file that reaches for an unsafe module is refused, not run
--   L3  a file that uses Template Haskell is refused, not run
--   L4  a file that does not compile is reported with the compiler's message
-- @
--
-- L2 and L3 are the claim that a domain file cannot run code at load time;
-- L1 is that the same loader still reads a good one.
module Test.Loader.LoadSpec (tests) where

import Data.List (isInfixOf)

import Spyderisk.Domain.Build (fromDomainModel)
import Spyderisk.Domain.Load (loadDomainSource, loadStructuralSource)
import qualified Spyderisk.Domain.Source as S
import Test.Harness
import Test.Spyderisk.Pipeline (spacesDomainFull)

bundled :: (FilePath, FilePath)
bundled = ( "system_modeler/examples/domains/base_model_1.8/haskell/structural.hs"
          , "system_modeler/examples/domains/base_model_1.8/haskell/causal.hs" )

refused :: FilePath -> String -> IO ()
refused f what = do
  r <- loadStructuralSource ("modules/loader/test/fixtures/domain-evil/" ++ f)
  case r of
    Left msg -> assertBool ("refused, naming " ++ what ++ ": " ++ msg) (what `isInfixOf` msg)
    Right _  -> assertBool "the file was refused" False

tests :: [Test]
tests =
  [ ( "L1 the bundled domain file is the bundled domain", do
        loaded  <- uncurry (loadDomainSource "") bundled
        printed <- either (fail . unlines) pure (fromDomainModel spacesDomainFull)
        case loaded of
          Left e  -> assertBool ("it loads: " ++ e) False
          Right l -> assertEqual "the tables" (printed { S.name = "" }) (l { S.name = "" })
    )
  , ( "L2 a file that imports an unsafe module is refused", refused "unsafe.hs" "System.IO.Unsafe" )
  , ( "L3 a file that uses a Template Haskell splice is refused", refused "splice.hs" "splice" )
  , ( "L4 a file that does not compile is reported", refused "broken.hs" "error" )
  ]
