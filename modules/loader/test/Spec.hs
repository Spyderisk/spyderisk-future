-- | Entry point of the domain-file loader's suite.
module Main (main) where

import Test.Harness (runTests)
import qualified Test.Loader.LoadSpec as LoadSpec

main :: IO ()
main = runTests LoadSpec.tests
