{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}

-- | __What a gate costs to place, and that placing it cheaply is still
-- placing it.__
--
-- 'Spyderisk.Likelihood.Impl.Carrier.Factored.gateFactor' hands the factored carrier a
-- /deferred/ part — the gate's frame, plus a closed form for its marginal onto
-- any chunk — rather than the gate's table.  That makes two
-- claims that have to be checked separately:
--
--   1. __it is the same valuation__ — the closed form and the dense
--      build-then-narrow route agree, at every width, on every gate shape, and
--      a gate the closed form declines still gets the dense answer; and
--   2. __it costs what it claims__ — the width bounds what is /built/ and not
--      merely what is kept, so a gate whose table cannot fit in memory is
--      still placeable.
--
-- The second is the one the old code failed.  Its test is written so that the
-- previous implementation could not pass it: a 24-parent gate has a
-- \(2^{25}\)-row table, so anything that materialises the table before
-- narrowing does not finish.  Completing __is__ the assertion.
--
-- The obligation on a deferred part is stated at
-- 'Math.LocalComputation.Carrier.Factored.Part' and discharged by
-- @factored\/a-deferred-part-agrees-with-its-dense-table@ below.
module Test.Infer.FactoredSpec (tests) where

import qualified Data.Map.Strict as Map
import Data.List (subsequences)

import Math.Graph (NodeId(..))
import Math.LocalComputation.Frame (assignments, frameVars)
import Math.Semiring (zero)
import Math.ValuationAlgebra

import Spyderisk.Likelihood.Impl.Carrier.Factored
import Spyderisk.Likelihood.Impl.Carrier.Table
import Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics (gateFactor)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Spyderisk.Likelihood.API.Gate

import Test.Harness

-- ---------------------------------------------------------------------------
-- Vocabulary

-- | Classes: index 0 is the child of every gate below, the rest are parents.
klass :: Int -> ClassId
klass = NodeId

-- | An edge at population 1 — the case the closed form covers.
edgeAt :: Polarity -> EdgeSpec Int
edgeAt = EdgeSpec OneToOne 1 Existential

-- | A gate on @n@ parents with the given combinator and polarities, as both
-- carriers see it.  The child is 'klass' @0@ and the parents are @1..n@.
gateFac :: Combinator -> [Polarity] -> Fac P
gateFac c pols = gateFactor (parentsFor pols) (klass 0) (someGate c pols)

gateTab :: Combinator -> [Polarity] -> Tab P
gateTab c pols = gateFactor (parentsFor pols) (klass 0) (someGate c pols)

parentsFor :: [Polarity] -> [ClassId]
parentsFor pols = [ klass i | i <- [1 .. length pols] ]

someGate :: Combinator -> [Polarity] -> Gate Int
someGate c pols = mkGate 1 c (map edgeAt pols)

-- | A gate at a population above 1, which the closed form declines: a class of
-- population 3 has a four-state count frame, so the excluded assignments no
-- longer split two ways.
populatedGate :: Combinator -> Int -> (Fac P, Tab P)
populatedGate c n = (gateFactor ps child g, gateFactor ps child g)
  where
    child = klass 0
    ps    = [ klass i | i <- [1 .. n] ]
    g     = mkGate 3 c (replicate n (EdgeSpec OneToOne 3 Existential Positive))

-- ---------------------------------------------------------------------------
-- Comparing tables

-- | Cell-by-cell agreement.  Approximate rather than exact because the closed
-- form sums a multiplicity by doubling where the dense route adds one term at
-- a time, and floating-point addition does not associate.
sameTab :: String -> Tab P -> Tab P -> IO ()
sameTab msg expected actual = do
  assertEqual (msg ++ ": frame") (tabDom expected) (tabDom actual)
  mapM_ cell (assignments (tabDom expected))
  where
    cell c = assertApproxWith 1e-9 (msg ++ " at " ++ show c)
                                   (at expected c) (at actual c)
    at t c = case Map.findWithDefault zero c (tabVal t) of P d -> d

-- | Both routes to a valuation at a width, expanded and compared.
--
-- @closed@ is what ships: the deferred part narrowed by 'facAt'.  @dense@ is
-- the alternative it avoids: the whole table built, then narrowed.  Nothing about the
-- answer may differ.
agreesAt :: String -> Combinator -> [Polarity] -> Width -> IO ()
agreesAt lbl c pols w =
  sameTab (lbl ++ " at width " ++ show (unWidth w))
          (facExpand (facAt w (facExact (gateTab c pols))))
          (facExpand (facAt w (gateFac c pols)))

-- ---------------------------------------------------------------------------
-- The gate shapes swept

-- | Every combinator against every polarity pattern up to arity 4.  Arity 0 is
-- excluded: a gate with no edges has no parents to marginalise away.
shapes :: [(String, Combinator, [Polarity])]
shapes =
  [ (name c pols, c, pols)
  | c    <- [Disjunctive, Conjunctive]
  , pols <- polSets
  ]
  where
    polSets = concat [ patterns n | n <- [1 .. 4 :: Int] ]
    patterns n = sequence (replicate n [Positive, Negative])
    name c pols = show c ++ " " ++ concatMap short pols
    short Positive = "+"
    short Negative = "-"

-- ---------------------------------------------------------------------------
-- Tests

tests :: [Test]
tests =
  [ ("factored/the-closed-form-and-the-dense-route-agree", closedAgreesDense)
  , ("factored/a-deferred-part-agrees-with-its-dense-table", partObligation)
  , ("factored/a-declined-gate-still-gets-the-dense-answer", fallbackAgrees)
  , ("factored/a-gate-is-not-built-when-it-is-placed", nothingBuiltOnEntry)
  , ("factored/a-width-bounds-what-is-built", widthBoundsWhatIsBuilt)
  , ("factored/the-cost-is-linear-in-the-arity", costIsLinear)
  , ("factored/a-table-too-large-to-build-is-still-marginalised", tooLargeToBuild)
  ]

-- | __Claim 1.__  For every gate shape, at every width from 1 up to one past
-- its own, the deferred route and the dense route are the same valuation.
--
-- Width @arity + 1@ is the un-narrowed case, where 'facAt' returns the part
-- untouched and the comparison is the deferred part against the table itself.
closedAgreesDense :: IO ()
closedAgreesDense = sequence_
  [ agreesAt lbl c pols (Width w)
  | (lbl, c, pols) <- shapes
  , w <- [1 .. length pols + 1]
  ]

-- | __The obligation stated at 'Part'__, taken literally and over /every/
-- sub-domain rather than only the chunks 'splitPart' happens to ask for:
-- @k d@ agrees with @'marginalise' d@ of the table @k@ denotes.
--
-- This is the claim the rest of the module rests on, so it is checked directly
-- rather than inferred from the width sweep.
partObligation :: IO ()
partObligation = sequence_
  [ check lbl p d
  | (lbl, c, pols) <- shapes
  , p              <- facPartList (gateFac c pols)
  , d              <- map domain (subsequences (frameVars (partFrame p)))
  ]
  where
    check lbl p d =
      sameTab (lbl ++ " onto " ++ show d)
              (marginalise d (partTab p))
              (partMarginal p d)

-- | __Claim 1, for the gates the closed form declines.__  A population-3 class
-- has a four-state frame, so 'gateClosedFrame' returns 'Nothing' and the dense
-- route is taken.  The answer must be the same one the carrier always gave.
--
-- Also pins that the decline really happens: a declined gate is /not/
-- deferred, so this test would stop meaning anything if the guard silently
-- started accepting count frames.
fallbackAgrees :: IO ()
fallbackAgrees = sequence_
  [ do let (f, t) = populatedGate c n
       assertBool ("population 3, arity " ++ show n ++ ": declined")
                  (not (facIsDeferred f))
       sameTab ("population 3, arity " ++ show n)
               (facExpand (facAt (Width 2) (facExact t)))
               (facExpand (facAt (Width 2) f))
  | c <- [Disjunctive, Conjunctive]
  , n <- [1 .. 3 :: Int]
  ]

-- | __Claim 2, at entry.__  Placing a gate materialises nothing: the valuation
-- is deferred and has zero cells, however wide the gate is.
--
-- The gate-exactness rule and the cost claim at once — the part is at the
-- gate's own width, so nothing is approximated, and it has been built to the
-- extent of nothing at all.
nothingBuiltOnEntry :: IO ()
nothingBuiltOnEntry = sequence_
  [ do assertBool (lbl ++ ": deferred") (facIsDeferred f)
       assertEqual (lbl ++ ": cells") 0 (facCells f)
  | n <- [1, 4, 12, 24 :: Int]
  , let lbl = "arity " ++ show n
        f   = gateFac Disjunctive (replicate n Positive)
  ]

-- | __Claim 2, after narrowing.__  At width @w@ the parts that exist are the
-- chunks, each of at most \(2^w\) cells — so what is built is bounded by the
-- width and the arity, not by \(2^{n+1}\).
--
-- The 24-parent gate's table has 33\,554\,432 rows; at width 3 this holds 66
-- cells.
widthBoundsWhatIsBuilt :: IO ()
widthBoundsWhatIsBuilt = do
  let f = facAt (Width 3) (gateFac Disjunctive (replicate 24 Positive))
  assertBool "no part is still deferred" (not (facIsDeferred f))
  assertBool ("cells built = " ++ show (facCells f) ++ ", want <= 100")
             (facCells f <= 100)

-- | __Claim 2, as a rate.__  Doubling the arity at a fixed width roughly
-- doubles what is built; it does not square it.  Linear in the arity is the
-- whole of the cost claim.
costIsLinear :: IO ()
costIsLinear = do
  let cells n = facCells (facAt (Width 3) (gateFac Disjunctive (replicate n Positive)))
      small   = cells (12 :: Int)
      large   = cells (24 :: Int)
  assertBool ("12 parents built " ++ show small ++ " cells, 24 built "
                ++ show large ++ "; want under 3x")
             (large < 3 * small)

-- | __Claim 2, and the answer at a scale the dense route cannot reach.__
--
-- A 24-parent disjunctive gate marginalised onto its child alone has a closed
-- form nothing has to enumerate to know: the child is 0 for exactly the one
-- assignment in which every parent is 0, and 1 for the other \(2^{24} - 1\).
-- Checking that value proves the marginal is the right one and not merely
-- cheap — and the dense route would need a 33-million-row table to produce it.
tooLargeToBuild :: IO ()
tooLargeToBuild = do
  let n    = 24 :: Int
      f    = gateFac Disjunctive (replicate n Positive)
      [p]  = facPartList f
      m    = partMarginal p (domain [klass 0])
      at c = case Map.findWithDefault zero c (tabVal m) of P d -> d
  assertEqual "the marginal is on the child alone" [(klass 0, 2)] (tabDom m)
  assertApprox "child does not fire: one assignment" 1 (at [0])
  assertApprox "child fires: all the others"
               (2 ^^ n - 1) (at [1])
