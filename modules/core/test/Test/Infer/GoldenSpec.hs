-- | The population arithmetic, against the __Java Spyderisk's own lookup
-- tables__.
--
-- Everything else in this suite checks us against ourselves or against a
-- ground network we also wrote.  This module checks us against the system we
-- are supposed to reproduce, by transcribing its tables verbatim from
--
-- @
--   system-modeller/src/main/java/uk/ac/soton/itinnovation/security/
--     modelquerier/JenaQuerierDB.java
--       lookupHighestTWLevel   lut5x5x5
--       lookupLowestTWLevel    lut5x5x5
-- @
--
-- == Reading the tables
--
-- The Java system works in __trustworthiness__, we work in __likelihood__, and
-- they run in opposite directions: @likelihood = 4 − trustworthiness@ on a
-- five-point scale.  So
--
-- @
--   Java lookupLowestTWLevel   the LEAST trustworthy member  ↔  our lS
--                              (\"at least one of k fires\")
--   Java lookupHighestTWLevel  the MOST  trustworthy member  ↔  our lN
--                              (\"all of k fire\")
-- @
--
-- The @independent@ flag has no counterpart here: when it is false the Java
-- system returns the average unchanged, i.e. treats the population as
-- perfectly correlated, which the ordinal
-- carriers cannot express because a level is not a count.  Recorded as a known
-- gap rather than tested.
--
-- == The verdict
--
-- One of the two matches exactly and the other does not, which is worth
-- knowing precisely:
--
-- [@lS@ agrees]  @lowestTW(atw, p) = max 0 (atw − p)@, and inverting gives
--                @min 4 (lik + p)@ — our 'lS', on the nose, for all 25 cells.
--
-- [@lN@ diverges] Ours is the saturating shift @min 4 (atw + p)@.  Java's
--                jumps __straight to saturation__: every populated cell is 4
--                except @(atw, p) = (0, 1)@, which is 2.  So they agree
--                exactly when @p = 0@ (no population) or @atw + p ≥ 4@ (ours
--                has saturated too), and differ on the eight cells in between
--                --- @(1,1)@ gives 4 against our 2.
--
--                In likelihood terms Java is the more __optimistic__: a
--                universal edge over any population makes \"all of them fire\"
--                immediately impossible, where ours decays a level at a time.
--
-- Which is right is a __modelling__ question, not a coding one, so the
-- divergence is recorded rather than resolved.  Java's rule reads as \"with
-- more than one member, the best member is essentially maximally
-- trustworthy\", which is a deliberate conservative simplification; ours reads
-- as an order-of-magnitude count on a log scale.
module Test.Infer.GoldenSpec (tests) where

import Spyderisk.Likelihood.Impl.Value.Ordinal
import Test.Harness

-- | @lookupHighestTWLevel@'s @lut5x5x5@, transcribed here __independently of
-- the library's copy__ so that the two can be checked against each other.
transcribedHighestTW :: [[Int]]
transcribedHighestTW =
  [ [ 0, 2, 4, 4, 4 ]
  , [ 1, 4, 4, 4, 4 ]
  , [ 2, 4, 4, 4, 4 ]
  , [ 3, 4, 4, 4, 4 ]
  , [ 4, 4, 4, 4, 4 ]
  ]

-- | @lookupLowestTWLevel@'s @lut5x5x5@, transcribed.
transcribedLowestTW :: [[Int]]
transcribedLowestTW =
  [ [ 0, 0, 0, 0, 0 ]
  , [ 1, 0, 0, 0, 0 ]
  , [ 2, 1, 0, 0, 0 ]
  , [ 3, 2, 1, 0, 0 ]
  , [ 4, 3, 2, 1, 0 ]
  ]

top :: Int
top = fromEnum (maxBound :: Olik)

-- | Trustworthiness to likelihood and back.
asLik :: Int -> Olik
asLik tw = toEnum (top - tw)

asTW :: Olik -> Int
asTW l = top - fromEnum l

levels :: [Int]
levels = [0 .. top]

-- | The population arithmetic against the Java Spyderisk's own transcribed
-- lookup tables.
--
-- Checks: @lS@ matches the Java lowest-trustworthiness table; @lN@ agrees only
-- on a unit population, and the divergence above that is characterised;
-- both tables are monotone and so are we; and only the De Morgan reading is
-- self-dual.
tests :: [Test]
tests =
  [ ("golden/lS-matches-the-java-lowest-trustworthiness-table", do
      -- The least trustworthy member of a population is the most likely
      -- failure, so Java's lowestTW is our lS under the inversion.  All 25
      -- cells.
      sequence_
        [ assertEqual ("atw=" ++ show atw ++ " p=" ++ show p)
                      (transcribedLowestTW !! atw !! p)
                      (asTW (lS (asLik atw) (toEnum p)))
        | atw <- levels, p <- levels ])

  , ("golden/lN-agrees-with-java-only-on-a-unit-population", do
      -- The p = 0 column: no population, so no adjustment, and both are the
      -- identity.  This is the case the whole "same result on singletons"
      -- requirement rests on, and it holds.
      sequence_
        [ assertEqual ("atw=" ++ show atw)
                      (transcribedHighestTW !! atw !! 0)
                      (asTW (lN (asLik atw) (toEnum 0)))
        | atw <- levels ])

  , ("golden/DIVERGENCE-java-highest-TW-saturates-where-lN-shifts", do
      -- Recorded, not resolved.  Java sends almost every populated cell to the
      -- top of the trustworthiness scale; ours shifts by the population level.
      -- The numbers are pinned so that a change to either side shows up here.
      let ours atw p = asTW (lN (asLik atw) (toEnum p))
      -- they agree on the p = 0 column and at the extreme of the scale
      sequence_
        [ assertEqual ("agree at atw=" ++ show atw ++ " p=" ++ show p)
                      (transcribedHighestTW !! atw !! p) (ours atw p)
        | atw <- levels, p <- levels, p == 0 || atw + p >= 4 ]
      -- and differ on exactly the cells where ours has not yet saturated
      sequence_
        [ assertBool ("should differ at atw=" ++ show atw ++ " p=" ++ show p)
                     (transcribedHighestTW !! atw !! p /= ours atw p)
        | atw <- levels, p <- levels, p >= 1, atw + p < 4 ]
      -- ours is exactly the saturating shift, which is the whole difference
      sequence_
        [ assertEqual ("ours at " ++ show (atw, p)) (min 4 (atw + p)) (ours atw p)
        | atw <- levels, p <- levels ]
      -- the two most telling cells, spelled out
      assertEqual "java: atw=1, p=1 saturates" 4 (transcribedHighestTW !! 1 !! 1)
      assertEqual "ours: atw=1, p=1 shifts"    2 (ours 1 1)
      assertEqual "java: atw=0, p=1"           2 (transcribedHighestTW !! 0 !! 1)
      assertEqual "ours: atw=0, p=1"           1 (ours 0 1))

  , ("golden/both-tables-are-monotone-and-so-are-we", do
      -- A structural agreement that survives the divergence: more population
      -- never makes the least trustworthy member more trustworthy, nor the
      -- most trustworthy member less so.  Whatever the arithmetic, the
      -- direction is shared.
      sequence_
        [ do assertBool "java lowest falls"
                        (transcribedLowestTW !! atw !! p >= transcribedLowestTW !! atw !! (p+1))
             assertBool "java highest rises"
                        (transcribedHighestTW !! atw !! p <= transcribedHighestTW !! atw !! (p+1))
             assertBool "our lS rises"
                        (lS (asLik atw) (toEnum p) <= lS (asLik atw) (toEnum (p+1)))
             assertBool "our lN falls"
                        (lN (asLik atw) (toEnum p) >= lN (asLik atw) (toEnum (p+1)))
        | atw <- levels, p <- [0 .. top - 1] ])

  , ("golden/the-JavaLik-instance-reproduces-the-transcribed-table", do
      -- The library carries its own copy of the table (Value.Ordinal), and the
      -- 'JavaLik' instance reads it.  This checks the instance against
      -- the transcription in THIS file, which was made independently -- so a
      -- typo in either shows up rather than agreeing with itself.
      sequence_
        [ assertEqual ("atw=" ++ show atw ++ " p=" ++ show p)
                      (transcribedHighestTW !! atw !! p)
                      (asTW (unJavaLik (allOf (JavaLik (asLik atw)) (toEnum p))))
        | atw <- levels, p <- levels ])

  , ("golden/the-two-spread-models-agree-on-anyOf-and-not-on-allOf", do
      -- The divergence, now as a property of the two types rather than of
      -- a table.  They are the same code with one function swapped.
      sequence_
        [ assertEqual ("anyOf at " ++ show (p, k))
                      (unDeMorganLik (anyOf (DeMorganLik p) k))
                      (unJavaLik     (anyOf (JavaLik     p) k))
        | p <- [minBound .. maxBound], k <- [minBound .. maxBound] ]
      assertBool "allOf differs somewhere"
        (or [ unDeMorganLik (allOf (DeMorganLik p) k)
                /= unJavaLik (allOf (JavaLik p) k)
            | p <- [minBound .. maxBound], k <- [minBound .. maxBound] ]))

  , ("golden/only-DeMorganLik-is-self-dual", do
      -- The argument for preferring it: allOf should be invert . anyOf . invert,
      -- so that a negated edge over a population reads the same either way.
      -- 'DeMorganLik' has that by construction; 'JavaLik' does not, and this
      -- says where.
      sequence_
        [ assertEqual ("dual at " ++ show (p, k))
                      (unDeMorganLik (invert (anyOf (DeMorganLik (invert p)) k)))
                      (unDeMorganLik (allOf (DeMorganLik p) k))
        | p <- [minBound .. maxBound], k <- [minBound .. maxBound] ]
      assertBool "JavaLik is not self-dual"
        (or [ unJavaLik (invert (anyOf (JavaLik (invert p)) k))
                /= unJavaLik (allOf (JavaLik p) k)
            | p <- [minBound .. maxBound], k <- [minBound .. maxBound] ]))

  , ("golden/a-unit-population-is-the-identity-both-sides", do
      -- The acceptance criterion in its narrowest form: at population zero
      -- (one instance) neither system adjusts anything.
      sequence_
        [ do assertEqual ("lS at " ++ show l) l (lS l PSingleton)
             assertEqual ("lN at " ++ show l) l (lN l PSingleton)
             assertEqual ("JavaLik allOf at " ++ show l) l
                         (unJavaLik (allOf (JavaLik l) PSingleton))
        | l <- [minBound .. maxBound] ])
  ]
