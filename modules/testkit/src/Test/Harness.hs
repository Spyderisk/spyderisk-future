-- | A tiny zero-dependency test harness.
--
-- Deliberately avoids hspec\/tasty\/HUnit so the test suite builds offline
-- with only @base@.  A test is an @IO ()@ that throws a 'TestFailure' on a
-- failed expectation; 'runTests' runs a labelled list, prints a report, and
-- exits non-zero if any test failed.
module Test.Harness
  ( -- * Assertions
    assertBool
  , assertEqual
  , assertApprox
  , assertApproxWith
    -- * Running
  , Test
  , runTests
  ) where

import Control.Exception (Exception, throwIO, try, SomeException, evaluate)
import Control.Monad (forM, when)
import System.Exit (exitFailure)

-- | A named test case.
type Test = (String, IO ())

-- | Exception thrown by a failed assertion.
newtype TestFailure = TestFailure String
  deriving Show

instance Exception TestFailure

failWith :: String -> IO a
failWith = throwIO . TestFailure

-- | Assert that a condition holds, with a message used on failure.
assertBool :: String -> Bool -> IO ()
assertBool _   True  = pure ()
assertBool msg False = failWith ("expected True: " ++ msg)

-- | Assert exact equality, showing both sides on failure.
assertEqual :: (Eq a, Show a) => String -> a -> a -> IO ()
assertEqual msg expected actual
  | expected == actual = pure ()
  | otherwise =
      failWith (msg ++ "\n    expected: " ++ show expected
                    ++ "\n    actual:   " ++ show actual)

-- | Assert approximate equality of 'Double's to a 1e-9 absolute tolerance.
assertApprox :: String -> Double -> Double -> IO ()
assertApprox = assertApproxWith 1e-9

-- | Assert approximate equality of 'Double's to a given absolute tolerance.
assertApproxWith :: Double -> String -> Double -> Double -> IO ()
assertApproxWith eps msg expected actual
  | abs (expected - actual) <= eps = pure ()
  | otherwise =
      failWith (msg ++ "\n    expected: " ++ show expected
                    ++ "\n    actual:   " ++ show actual
                    ++ "\n    (tol " ++ show eps ++ ")")

-- | Run a list of named tests; print a per-test report and exit non-zero if
-- any test fails (either via an assertion or an unexpected exception).
runTests :: [Test] -> IO ()
runTests tests = do
  results <- forM tests $ \(name, body) -> do
    outcome <- try (body >>= evaluate) :: IO (Either SomeException ())
    case outcome of
      Right () -> putStrLn ("  ok   " ++ name) >> pure True
      Left e   -> do
        putStrLn ("  FAIL " ++ name)
        putStrLn (indent (show e))
        pure False
  let total  = length results
      passed = length (filter id results)
  putStrLn ""
  putStrLn (show passed ++ " / " ++ show total ++ " tests passed")
  when (passed /= total) exitFailure
  where
    indent = unlines . map ("       " ++) . lines
