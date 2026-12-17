-- | The case-study demo.
--
-- @
--   spyderisk-demo [--case NAME] [--impl NAME]
-- @
--
-- The case study fixes the model; the implementation fixes what computes the
-- likelihoods on it.  The causal model, the gates and the wiring are the same
-- whichever implementation is chosen --- only the values differ.
module Main where

import System.Environment (getArgs)
import System.Exit (exitFailure)

import Test.Spyderisk.CaseStudy (CaseStudy, bareCase, allCaseStudies)
import Test.Spyderisk.DemoPipeline (Impl, allImpls, runDemoPipeline)

main :: IO ()
main = do
  args <- getArgs
  case parse args (bareCase, defaultImpl) of
    Just (cs, impl) -> runDemoPipeline impl cs
    Nothing         -> usage

defaultImpl :: Impl
defaultImpl = case allImpls of
  ((_, i) : _) -> i
  []           -> error "Main: no implementations registered"

parse :: [String] -> (CaseStudy, Impl) -> Maybe (CaseStudy, Impl)
parse [] acc = Just acc
parse ("--case" : name : rest) (_, impl) =
  lookup name allCaseStudies >>= \cs -> parse rest (cs, impl)
parse ("--impl" : name : rest) (cs, _) =
  lookup name allImpls >>= \impl -> parse rest (cs, impl)
parse _ _ = Nothing

usage :: IO ()
usage = do
  putStrLn "Usage: spyderisk-demo [--case NAME] [--impl NAME]"
  putStrLn ("  cases: " ++ unwords (map fst allCaseStudies))
  putStrLn ("  impls: " ++ unwords (map fst allImpls))
  exitFailure
