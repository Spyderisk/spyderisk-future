-- | Test entry point: every suite, run by the zero-dependency harness.
module Main (main) where

import Test.Harness (runTests)

import qualified Test.Infer.SemiringSpec  as SemiringSpec
import qualified Test.Infer.ValuationSpec as ValuationSpec
import qualified Test.Infer.LatticeSpec   as LatticeSpec
import qualified Test.Infer.TabularModelSpec  as TabularModelSpec
import qualified Test.Infer.SemiringValuationSpec    as SemiringValuationSpec
import qualified Test.Infer.MultisetSpec  as MultisetSpec
import qualified Test.Infer.ExactWiringSpec as ExactWiringSpec
import qualified Test.Infer.TripleSpec    as TripleSpec
import qualified Test.Infer.TripleFacSpec as TripleFacSpec
import qualified Test.Infer.PerClassSpec as PerClassSpec
import qualified Test.Infer.ConcSpec      as ConcSpec
import qualified Test.Infer.EliminateSpec as EliminateSpec
import qualified Test.Infer.InferSpec     as InferSpec
import qualified Test.Infer.PolicySpec    as PolicySpec
import qualified Test.Infer.ScheduleSpec  as ScheduleSpec
import qualified Test.Infer.LawSpec       as LawSpec
import qualified Test.Infer.PolaritySpec  as PolaritySpec
import qualified Test.Infer.GuardSpec     as GuardSpec
import qualified Test.Infer.EnumerateSpec as EnumerateSpec
import qualified Test.Infer.ApproxSpec    as ApproxSpec
import qualified Test.Infer.FactoredSpec  as FactoredSpec
import qualified Test.Infer.NetworkSpec   as NetworkSpec
import qualified Test.Infer.CondenseSpec  as CondenseSpec
import qualified Test.Infer.BinaryTreeSpec as BinaryTreeSpec
import qualified Test.Infer.HuginSpec     as HuginSpec
import qualified Test.Infer.IdempotentSpec as IdempotentSpec
import qualified Test.Infer.LazySpec      as LazySpec
import qualified Test.Infer.JoinGraphSpec as JoinGraphSpec
import qualified Test.Infer.JoinTreeSpec  as JoinTreeSpec
import qualified Test.Infer.TranslateSpec  as TranslateSpec
import qualified Test.Infer.UnrollSpec     as UnrollSpec
import qualified Test.Infer.ArchitectureSpec as ArchitectureSpec
import qualified Test.Infer.GoldenSpec     as GoldenSpec
import qualified Test.Infer.LevelFrameSpec as LevelFrameSpec
import qualified Test.Infer.FaithfulSpec   as FaithfulSpec
import qualified Test.Infer.WiringSpec     as WiringSpec
import qualified Test.Infer.PopulationSpec as PopulationSpec
import qualified Test.Infer.PairwiseSpec  as PairwiseSpec
import qualified Test.Infer.GaussianSpec  as GaussianSpec
import qualified Test.Infer.CopulaSpec    as CopulaSpec
import qualified Test.Infer.BetaSpec      as BetaSpec
import qualified Test.Infer.SolveSpec     as SolveSpec
import qualified Test.Infer.OrdinalSpec    as OrdinalSpec
import qualified Test.Spyderisk.AmalgamationSpec as AmalgamationSpec
import qualified Test.Spyderisk.GroundingSpec as GroundingSpec
import qualified Test.Spyderisk.ExchangeSpec as ExchangeSpec
import qualified Test.Math.TypedGraphUnionSpec as TypedGraphUnionSpec
import qualified Test.Spyderisk.CoreSpec as CoreSpec
import qualified Test.Spyderisk.ArityConstraintSpec as ArityConstraintSpec
import qualified Test.Spyderisk.StructuralSpec as StructuralSpec
import qualified Test.Spyderisk.GenerateSpec as GenerateSpec
import qualified Test.Spyderisk.DomainBuildSpec as DomainBuildSpec
import qualified Test.Math.IsomorphismSpec as IsomorphismSpec
import qualified Test.Spyderisk.ArrowSubtypingSpec as ArrowSubtypingSpec
import qualified Test.Infer.PopClassSpec as PopClassSpec
import qualified Test.Infer.InvarianceSpec as InvarianceSpec
import qualified Test.Infer.ArityInvarianceSpec as ArityInvarianceSpec
import qualified Test.Spyderisk.GroundExpandSpec as GroundExpandSpec

main :: IO ()
main = runTests $ concat
  [ [ ("harness/sanity", pure ()) ]
    -- the value layer
  , SemiringSpec.tests
    -- the interface, per carrier
  , ValuationSpec.tests
  , LatticeSpec.tests
  , TabularModelSpec.tests
  , SemiringValuationSpec.tests
  , MultisetSpec.tests
  , ExactWiringSpec.tests
  , TripleSpec.tests
  , TripleFacSpec.tests
  , PerClassSpec.tests
  , ConcSpec.tests
  , EliminateSpec.tests
  , InferSpec.tests
  , PolicySpec.tests
  , ScheduleSpec.tests
  , LawSpec.tests
  , PolaritySpec.tests
  , GuardSpec.tests
  , EnumerateSpec.tests
  , ApproxSpec.tests
  , FactoredSpec.tests
    -- the three separable parts
  , NetworkSpec.tests
  , CondenseSpec.tests
  , HuginSpec.tests
  , IdempotentSpec.tests
  , LazySpec.tests
  , BinaryTreeSpec.tests
  , JoinGraphSpec.tests
  , JoinTreeSpec.tests
    -- end to end
  , FaithfulSpec.tests
  , LevelFrameSpec.tests
  , GoldenSpec.tests
  , WiringSpec.tests
  , UnrollSpec.tests
  , ArchitectureSpec.tests
    -- populations, as an abstract quantity
  , PopClassSpec.tests
    -- the generation layer
  , AmalgamationSpec.tests
  , GroundingSpec.tests
  , ExchangeSpec.tests
  , TypedGraphUnionSpec.tests
  , CoreSpec.tests
  , ArityConstraintSpec.tests
  , StructuralSpec.tests
  , ArrowSubtypingSpec.tests
  , GenerateSpec.tests
  , DomainBuildSpec.tests
  , IsomorphismSpec.tests
    -- ground vs condensed, per carrier
  , InvarianceSpec.tests
  , ArityInvarianceSpec.tests
  , GroundExpandSpec.tests
    -- the input boundary
  , TranslateSpec.tests
  , PopulationSpec.tests
  , PairwiseSpec.tests
    -- the copula carrier, and the numerics underneath it
  , GaussianSpec.tests
  , CopulaSpec.tests
  , BetaSpec.tests
  , SolveSpec.tests
  , OrdinalSpec.tests
  ]
