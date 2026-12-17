{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-incomplete-uni-patterns #-}

-- | Absorption, and the architecture it buys — HUGIN's mirror.
--
-- @
--   claim                                      status     where
--   <.> is idempotent off P                    theorem    exact
--   a <.> (a <+> b) = a, absorption            theorem    exact
--   combine f f = f (I1)                       theorem    exact
--   combine f (marginalise x f) = f (I2)       theorem    exact
--   idempotent arch = Shenoy-Shafer            THEOREM    exact, six shapes
--   propagation leaves the tree consistent     theorem    the naming property
--   the two markers partition the carriers     COMPILE    stated, not run
-- @
--
-- __The fifth row is the point__, and the seventh is what it is for.
-- 'Spyderisk.Infer.hugin' runs over @Tab P@ and no ordinal carrier;
-- 'Spyderisk.Infer.idempotentArch' runs over every ordinal carrier and not
-- @Tab P@.  Neither is a restriction anyone chose: division and absorption are
-- opposite statements about a repeated factor, so a carrier can have one or the
-- other, and between them the two architectures leave no carrier without an
-- in-place propagation.
--
-- __The last row cannot be a test.__  That @idempotentArch \@(Tab P)@ does not
-- compile is a statement about which instances exist; what is checked instead
-- is the counterexample underneath it — @0.5 × (0.5 + 0.2) ≠ 0.5@, below — and
-- the positive laws.
module Test.Infer.IdempotentSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.LocalComputation.Algorithm.Idempotent
import Math.LocalComputation.Algorithm.JunctionTree
       (Bag(..), JoinTree(..), buildJoinTreeWith)
import Math.LocalComputation.Policy
import Math.Semiring
import Math.ValuationAlgebra
import Spyderisk.Infer
import Spyderisk.Likelihood.API
import Spyderisk.Likelihood.Impl.Carrier.Table (Tab)
import Spyderisk.Likelihood.Impl.Value.SemiOrdinal (Poss(..))
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Infer.Solver.Network
import Spyderisk.Infer.Solver.Solve (factorsOfNetwork)
import Spyderisk.Likelihood.API.Gate (mapGatePop)
import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik(..), Opop(..))
import Test.Harness
import Test.Infer.Models

-- | Re-type a probability model onto the ordinal scale at a fixed prior, so
-- that the shapes the other architectures are checked on can be checked here
-- too.  The idempotent architecture refuses @Tab P@, which is the whole point,
-- so this is the only way to run it on the same models.
asOrdinal :: Olik -> Prob -> Network Olik Opop
asOrdinal prior net = mkNetwork (netTopology net)
  [ (c, case specOf net c of
          Input _ _ -> Input PSingleton prior
          Gated g   -> Gated (mapGatePop (const PSingleton) g))
  | c <- allClasses net ]

shapes :: [(String, Network Olik Opop)]
shapes =
  [ (nm, asOrdinal LMedium net)
  | (nm, net) <-
      [ ("chain",         snd (chain 0.3))
      , ("diamond",       snd (diamond 0.3))
      , ("collider",      snd (collider 0.3 0.6))
      , ("nestedDiamond", snd (nestedDiamond 0.3))
      , ("anyOf",         snd (anyOf 3 0.4))
      , ("allOfShared",   snd (allOfShared 3 0.4))
      ] ]

bySS, byIdem :: Network Olik Opop -> Map.Map ClassId Olik
bySS   = resValues . runSolverOn (junctionTree   @(Tab Poss))
byIdem = resValues . runSolverOn (idempotentArch @(Tab Poss))

factorsOfL :: Network Olik Opop -> [Tab Poss]
factorsOfL = Map.elems . factorsOfNetwork

tests :: [Test]
tests =
  [ ("idempotent/THE-PRODUCT-IS-IDEMPOTENT-AND-ABSORBS", do
      -- The scalar laws, and the whole content of 'Absorptive'.
      sequence_
        [ do assertEqual ("a <.> a = a at " ++ show a) a (a <.> a)
             sequence_ [ assertEqual ("absorption at " ++ show (a, b))
                                     a (a <.> (a <+> b))
                       | b <- levels ]
        | a <- levels ]
      -- And the counterexample that keeps P out, which is what makes the class
      -- boundary a fact about the semirings rather than a choice about them.
      assertBool "P absorbs nothing: 0.5 * (0.5 + 0.2) /= 0.5"
                 (P 0.5 <.> (P 0.5 <+> P 0.2) /= P 0.5))

  , ("idempotent/COMBINE-ABSORBS-A-MARGINAL-OF-ITSELF", do
      -- I1 and I2 at the valuation level.  I2 is the one the architecture
      -- uses: it says a clique already contains anything it sent up, so
      -- sending it back down changes nothing and no division is needed.
      let fs       = factorsOfL (asOrdinal LMedium (snd (diamond 0.3)))
          check nm f = do
            assertEqual (nm ++ ": I1, f (x) f = f") f (combine f f)
            sequence_
              [ assertEqual (nm ++ ": I2 onto " ++ show x) f
                            (combine f (marginalise x f))
              | x <- subDomains (vDomain f) ]
      sequence_ [ check ("factor " ++ show n) f | (n, f) <- zip [0 :: Int ..] fs ])

  , ("idempotent/IDEMPOTENT-AND-SHENOY-SHAFER-AGREE", do
      -- THE POINT.  Two architectures, two storage schemes, one answer --- and
      -- over the carriers HUGIN cannot touch.  Asserted as equality, the
      -- ordinal scale being discrete.
      sequence_
        [ assertEqual nm (bySS net) (byIdem net) | (nm, net) <- shapes ])

  , ("idempotent/THE-ORDER-DOES-NOT-CHANGE-THE-ANSWER", do
      -- V5 once more, and worth its own check because this architecture roots
      -- the tree: a rooting that leaked into the answer would show here.
      sequence_
        [ assertEqual (nm ++ " under " ++ show op) (bySS net)
            (resValues (runSolverOn
               (idempotentArchWith @(Tab Poss) AsTriangulated (Fixed op)) net))
        | (nm, net) <- shapes, op <- [MinFill, ReverseMinFill] ])

  , ("idempotent/THE-BINARY-TREE-DOES-NOT-CHANGE-IT-EITHER", do
      sequence_
        [ assertEqual nm (bySS net)
            (resValues (runSolverOn
               (idempotentArchWith @(Tab Poss) Binary (Fixed MinFill)) net))
        | (nm, net) <- shapes ])

  , ("idempotent/PROPAGATION-LEAVES-THE-TREE-CONSISTENT", do
      -- The property the in-place architectures are named for, checked here
      -- against the joint exactly as it is for HUGIN: after both passes every
      -- clique potential IS that clique's marginal.  That it holds without a
      -- division is the finding.
      let net   = asOrdinal LMedium (snd (diamond 0.3))
          fs    = factorsOfL net
          wd    = widthDecomp MinFill (map vDomain fs)
          jt    = buildJoinTreeWith wd fs
          pots  = idempotentPotentials jt
          joint = combineAll fs
      assertBool "the tree has bags to check" (not (Map.null (jtBags jt)))
      sequence_
        [ assertEqual ("bag " ++ show n ++ " holds its marginal")
                      (marginalise (vDomain p) joint) p
        | (n, b) <- Map.toList (jtBags jt)
        , Just p <- [Map.lookup n pots]
        , not (null (bagLabel b)) ])

  , ("idempotent/IT-CARRIES-THE-SAME-WIDTH-AND-WARNINGS", do
      sequence_
        [ do assertEqual (nm ++ ": width")
               (resWidth (runSolverOn (junctionTree @(Tab Poss)) net))
               (resWidth (runSolverOn (idempotentArch @(Tab Poss)) net))
             assertEqual (nm ++ ": warnings")
               (resWarnings (runSolverOn (junctionTree @(Tab Poss)) net))
               (resWarnings (runSolverOn (idempotentArch @(Tab Poss)) net))
        | (nm, net) <- shapes ])
  ]
  where
    levels :: [Poss]
    levels = map Poss [minBound .. maxBound]

    -- Every sub-domain, which for these factors is a handful.
    subDomains d = [ domSingleton x | x <- domElems d ] ++ [ d ]
