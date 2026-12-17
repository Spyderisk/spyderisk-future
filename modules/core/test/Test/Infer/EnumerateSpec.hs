{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | __Three exact solvers, and what having a third one buys.__
--
-- @
--   junction tree   builds a tree, passes messages    ValuationAlgebra
--   elimination     folds down an order               ValuationAlgebra
--   enumeration     reads the model's rows            TabularModel only
-- @
--
-- The first two share the valuation algebra, so a defect /in the algebra/
-- would be invisible to a comparison between them — they would agree, wrongly.
-- "Spyderisk.Infer.Solver.Enumerate" does not use it at all: it multiplies the
-- model's own rows over every assignment.  So this module closes the one gap a
-- two-solver comparison leaves open.
--
-- It is also the standing evidence that the __search-and-compilation family__
-- is reachable from these interfaces without a carrier.
module Test.Infer.EnumerateSpec (tests) where

import qualified Data.Map.Strict as Map

import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Infer.Solver.Enumerate (enumerateAll)
import Spyderisk.Infer.Solver.Network
import Spyderisk.Likelihood.Impl.Value.SemiProb (P)
import Spyderisk.Infer
import Test.Harness
import Test.Infer.Models

-- | The acyclic models the suite already uses.  Small, because enumeration is
-- exponential in the class count by construction.
shapes :: [(String, Prob)]
shapes =
  [ ("chain",    snd (chain 0.3))
  , ("diamond",  snd (diamond 0.3))
  , ("collider", snd (collider 0.3 0.6))
  ]

-- | Enumeration against the carrier-based solvers.
--
-- Checks: that the row-level solver agrees with the junction tree on every
-- class of every model, at several priors; and that it needs no carrier —
-- which is a fact about the signature, restated here as a comment because the
-- type checker is the only thing that can assert it.
tests :: [Test]
tests =
  [ ("enumerate/AGREES-WITH-THE-CARRIER-BASED-SOLVERS", do
      -- The assertion the module exists for.  enumerateAll's signature
      -- mentions no carrier; a carrier-based solver's is entirely about one.  They compute
      -- the same numbers.
      sequence_
        [ assertApproxWith 1e-9 (nm ++ " at " ++ show c) want got
        | (nm, g) <- shapes
        , let byCarrier = (resValues . runSolverOn (junctionTree @(Tab P))) g
        , let byRows    = enumerateAll @P g
        , c <- allClasses g
        , let want = byCarrier Map.! c
        , let got  = byRows Map.! c ])

  , ("enumerate/at-several-priors", do
      -- The same, swept, so an agreement that happened to hold at one prior
      -- cannot pass for the general claim.
      sequence_
        [ assertApproxWith 1e-9 (show p ++ " at " ++ show c) want got
        | p <- [0.0, 0.25, 0.5, 0.75, 1.0]
        , (_, g) <- [ ("chain", snd (chain p)), ("diamond", snd (diamond p)) ]
        , let byCarrier = (resValues . runSolverOn (junctionTree @(Tab P))) g
        , let byRows    = enumerateAll @P g
        , c <- allClasses g
        , let want = byCarrier Map.! c
        , let got  = byRows Map.! c ])

  , ("enumerate/the-diamond-is-where-a-third-opinion-matters", do
      -- The shape that needs a joint.  A carrier that dropped the correlation
      -- would report 0.09 for the sink where the truth is 0.3, and both
      -- valuation-algebra solvers would agree on the wrong number if the
      -- algebra were at fault.  Enumeration cannot make that mistake: it never
      -- separates the two paths in the first place.
      let (ns, g) = diamond 0.3
          sink    = last ns
      assertApproxWith 1e-9 "the sink" 0.3 (enumerateAll @P g Map.! sink))
  ]
