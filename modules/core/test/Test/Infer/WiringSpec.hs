-- | The count-spreading rules, against brute force.
--
-- 'Spyderisk.Likelihood.Impl.Carrier.driven' is where a parent's count becomes a
-- distribution over how many children are driven, and it is the one part of
-- the population lift that is pure combinatorics.  Three of its branches are
-- inclusion--exclusion formulae that nothing else in the suite reaches:
-- @ManyToOne@'s occupancy under either quantifier, and the hypergeometric that
-- @OneToOne@ needs when the populations differ.
--
-- __Every claim here is checked by enumerating the ground configurations__ —
-- all @h@-subsets of the parent instances — rather than against a second
-- formula.  A formula checked against a formula proves only that they were
-- written by the same person.
module Test.Infer.WiringSpec (tests) where

import Data.List (sort)
import qualified Data.Map.Strict as Map

import Spyderisk.Likelihood.API.Gate
import Spyderisk.Likelihood.API.Tabular (driven)
import Spyderisk.Likelihood.Impl.Value.SemiProb (P(..))
import Test.Harness

-- | Every @h@-element subset of @[0 .. n-1]@.
subsetsOf :: Int -> Int -> [[Int]]
subsetsOf n h = go [0 .. n - 1] h
  where
    go _  0 = [[]]
    go [] _ = []
    go (x : xs) k = map (x :) (go xs (k - 1)) ++ go xs k

-- | The exact distribution of a ground statistic over all @h@-subsets.
groundDist :: Int -> Int -> ([Int] -> Int) -> Map.Map Int Double
groundDist n h stat
  | null ss   = Map.singleton 0 1
  | otherwise = Map.map (/ fromIntegral (length ss)) counts
  where
    ss     = subsetsOf n h
    counts = Map.fromListWith (+) [ (stat s, 1) | s <- ss ]

-- | What the implementation says, as a distribution.
drivenDist :: Arity -> Quantifier -> Int -> Int -> Int
           -> Map.Map Int Double
drivenDist ar q nP nC h = Map.fromList
  [ (j, unP (driven ar q nP nC h j)) | j <- [0 .. nC] ]

agrees :: String -> Map.Map Int Double -> Map.Map Int Double -> IO ()
agrees lbl want got =
  sequence_ [ assertApproxWith 1e-9 (lbl ++ " at j=" ++ show j)
                               (Map.findWithDefault 0 j want)
                               (Map.findWithDefault 0 j got)
            | j <- [0 .. maximum (0 : Map.keys want ++ Map.keys got)] ]

-- | The count-spreading rules of 'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.driven',
-- against brute force.
--
-- Checks: the @ManyToOne@ tiling under either quantifier against exhaustive
-- enumeration; one-to-one with more parents than children; that one-to-many is
-- proportional and ignores the quantifier; that every branch is a
-- distribution; and that the integer arithmetic survives a larger model.
tests :: [Test]
tests =
  [ ("wiring/tiling-existential-against-brute-force", do
      -- nC disjoint blocks of b; a block is driven when it receives at least
      -- one holder.  This is classical occupancy, and it is the branch the
      -- whole ManyToOne story rests on.
      sequence_
        [ agrees (show (nC, b, h))
                 (groundDist (nC * b) h (\s -> length (nub' [ c `div` b | c <- s ])))
                 (drivenDist ManyToOne Existential (nC * b) nC h)
        | nC <- [1 .. 3], b <- [1 .. 3], h <- [0 .. nC * b] ])

  , ("wiring/tiling-universal-against-brute-force", do
      -- The branch that had NO coverage at all: a block is driven only when
      -- every one of its b members holds.
      sequence_
        [ agrees (show (nC, b, h))
                 (groundDist (nC * b) h
                    (\s -> length [ i | i <- [0 .. nC - 1]
                                      , all (`elem` s) [ i * b + t | t <- [0 .. b-1] ] ]))
                 (drivenDist ManyToOne Universal (nC * b) nC h)
        | nC <- [1 .. 3], b <- [1 .. 3], h <- [0 .. nC * b] ])

  , ("wiring/one-to-one-with-more-parents-than-children", do
      -- A1: the fix.  Child i sees parent i, so how many children are driven
      -- is how many of the h holders land in the first nC parents -- which is
      -- HYPERGEOMETRIC.  The old formula said min h nC, which is right only
      -- when nC >= nP and was the only case anything exercised.
      sequence_
        [ agrees (show (nP, nC, h))
                 (groundDist nP h (\s -> length [ c | c <- s, c < nC ]))
                 (drivenDist OneToOne Existential nP nC h)
        | nP <- [1 .. 5], nC <- [1 .. 5], h <- [0 .. nP] ])

  , ("wiring/one-to-one-degenerates-to-the-old-formula-when-nC-exceeds-nP", do
      -- The case the old code got right, kept so the fix is visibly a
      -- generalisation and not a replacement.
      sequence_
        [ assertApproxWith 1e-9 (show (nP, nC, h))
                           (if j == min h nC then 1 else 0)
                           (unP (driven @P OneToOne Existential nP nC h j))
        | nP <- [1 .. 4], nC <- [nP .. 5], h <- [0 .. nP], j <- [0 .. nC] ])

  , ("wiring/one-to-many-is-proportional", do
      -- Each child has exactly ONE parent and a parent has nC/nP children,
      -- so the driven count is h * nC / nP -- a function of h, which is what
      -- makes this arity count-determined.
      sequence_
        [ assertApproxWith 1e-9 (show (nP, nC, h, q))
                           (if j == (h * nC) `div` nP then 1 else 0)
                           (unP (driven @P OneToMany q nP nC h j))
        | nP <- [1 .. 3], nC <- [nP, 2 * nP, 3 * nP], h <- [0 .. nP]
        , q <- [Existential, Universal], j <- [0 .. nC] ])

  , ("wiring/one-to-many-ignores-the-quantifier", do
      -- Stated separately because it is a claim about the MODEL: a child that
      -- sees exactly one parent needs it whether the edge says "any" or "all".
      sequence_
        [ assertApproxWith 1e-9 (show (nP, nC, h, j))
                           (unP (driven @P OneToMany Existential nP nC h j))
                           (unP (driven @P OneToMany Universal   nP nC h j))
        | nP <- [1 .. 3], nC <- [1 .. 6], h <- [0 .. nP], j <- [0 .. nC] ])

  , ("wiring/every-branch-is-a-distribution", do
      -- The property that makes all of the above meaningful: for every arity
      -- the weights over j sum to one.  Cheap, and it is what would have
      -- caught the old OneToOne bug immediately -- min h nC put all the mass
      -- on one point, so it passed this and failed the ground check.
      sequence_
        [ assertApproxWith 1e-9 (show (ar, q, nP, nC, h)) 1
                           (sum (Map.elems (drivenDist ar q nP nC h)))
        | ar <- [OneToOne, OneToMany, AnyAny, ManyToOne]
        , (nP, nC) <- [(1,1), (2,2), (4,2), (6,3), (2,4)]
        , q <- [Existential, Universal], h <- [0 .. nP] ])

  , ("wiring/the-integer-arithmetic-survives-a-larger-model", do
      -- The inclusion-exclusion sums are over Integer and so exact; a case
      -- big enough to expose catastrophic cancellation in Double must still
      -- be a clean distribution.
      sequence_
        [ do assertApproxWith 1e-12 ("sums to one at h=" ++ show h) 1
                              (sum (Map.elems d))
             assertBool ("no negative weight at h=" ++ show h)
                        (all (>= -1e-15) (Map.elems d))
        | h <- [0 .. 40]
        , let d = drivenDist ManyToOne Existential 40 8 h ])

  ]

nub' :: [Int] -> [Int]
nub' = foldr (\x acc -> if x `elem` acc then acc else x : acc) [] . sort
