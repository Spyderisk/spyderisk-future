-- | Entry point of the Turtle reader's specification suite.
module Main (main) where

import Test.Harness (runTests)
import qualified Test.Turtle.CausalSpec as CausalSpec
import qualified Test.Turtle.BoundarySpec as BoundarySpec
import qualified Test.Turtle.ModelSpec as ModelSpec
import qualified Test.Turtle.DomainSpec as DomainSpec
import qualified Test.Turtle.CompareSpec as CompareSpec
import qualified Test.Turtle.CorpusSpec as CorpusSpec
import qualified Test.Turtle.StructuralSpec as StructuralSpec
import qualified Test.Turtle.AnnotateSpec as AnnotateSpec

main :: IO ()
main = runTests (CausalSpec.tests ++ ModelSpec.tests ++ DomainSpec.tests ++ CompareSpec.tests ++ CorpusSpec.tests ++ StructuralSpec.tests ++ BoundarySpec.tests ++ AnnotateSpec.tests)
