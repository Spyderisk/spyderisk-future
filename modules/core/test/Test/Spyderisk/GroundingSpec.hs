{-# LANGUAGE DataKinds #-}

-- | __What a model's classes stand for, and the wiring derived from it__
-- — "Spyderisk.Likelihood.Input.Grounding".
--
-- The example throughout is offices and doors, in the two wirings that have
-- the same doors-per-office and are nevertheless different models.  What
-- separates them is the domain's 'Arity' for the relation, not a number the
-- modeller supplies beside it.
module Test.Spyderisk.GroundingSpec (tests) where

import qualified Data.Map.Strict as Map

import Math.TypedGraph (NodeId(..))
import Spyderisk.Model.Sort (Sort(..), Nid(..))
import Spyderisk.Likelihood.Input.Grounding
import Spyderisk.Vocab.Cardinality (Arity(..), Cardinality(..))
import Spyderisk.Vocab.Population (ResiduatedMonoid(..))
import Spyderisk.Likelihood.Impl.Value.Ordinal (Opop(..))

import Test.Harness

office, door, hasDoor :: Nid 'System
office  = Nid (NodeId "Office")
door    = Nid (NodeId "Door")
hasDoor = Nid (NodeId "Office-has-Door")

-- | A grounding stating populations only.  No structural relation carries an
-- arity of its own: it is the domain's, read from the relation's type.
grounding :: Map.Map (Nid 'System) p -> Grounding p
grounding ps = ps

-- | Three offices, each with its own two doors.  Six doors, and each door
-- belongs to exactly one office — the doors __tile__ the offices.  One office
-- per door and many doors per office, so the relation is @OneToMany@.
tiling :: Grounding Int
tiling = grounding (Map.fromList [(office, 3), (door, 6)])

-- | Three offices, all sharing the same two doors.  Same doors-per-office,
-- and a different model: many offices per door as well, so @AnyAny@.
shared :: Grounding Int
shared = grounding (Map.fromList [(office, 3), (door, 2)])

-- | Three offices with two doors each, and five doors.  No wiring does that.
impossible :: Grounding Int
impossible = grounding (Map.fromList [(office, 3), (door, 5)])

theRelation :: Arity -> [(Nid 'System, Arity, Nid 'System, Nid 'System)]
theRelation ar = [(hasDoor, ar, office, door)]

-- | The four arities, each with the fan-out and fan-in it gives for three
-- sources and six targets.
--
-- @
--   OneToOne    1 target per source,  1 source per target
--   OneToMany   6\/3 = 2 targets,      1 source
--   ManyToOne   1 target,             3\/6 floored to 1 source
--   AnyAny      6 targets,            3 sources
-- @
theFour :: [(Arity, Int, Int)]
theFour =
  [ (Arity One  One,  1, 1)
  , (Arity One  Many, 2, 1)
  , (Arity Many One,  1, 1)
  , (Arity Many Many, 6, 3)
  ]

-- | A grounding and the wiring it determines
-- ("Spyderisk.Likelihood.Input.Grounding").
--
-- Checks: an absent population means a unit, on both the counting and the
-- ordinal scale; that the __domain's arity__, not a supplied degree, is what
-- separates two models with the same doors-per-office; the four rows of
-- 'fanOut' and 'fanIn'; that 'fanIn' is 'fanOut' read backwards; the
-- __coherence law__, which counts the pairs of a relation from both ends and
-- rejects an arity that no wiring of those two populations realises; and that
-- saturation of the ordinal scale is passed over rather than reported as a
-- modelling error.
tests :: [Test]
tests =
  [ ( "populations/ABSENT-means-unit"
    , do
        assertEqual "an unstated population" (1 :: Int) (populationOf noGrounding office)
        assertEqual "on the ordinal scale too"
          PSingleton (populationOf (noGrounding :: Grounding Opop) office)
        -- Which is why a model with no populations is well-formed rather than
        -- incomplete: it is the all-unit model we have been reading all
        -- along, and every arity agrees on it.
        assertEqual "and it is coherent, whatever the arity is"
          [] (concat [ checkCoherence (noGrounding :: Grounding Int) (theRelation ar)
                     | (ar, _, _) <- theFour ])
    )

  , ( "populations/THE-DOMAIN-ARITY-IS-WHAT-DISTINGUISHES-two-models"
    , do
        -- Two doors per office in both.  The models differ in how many doors
        -- there are and in what the domain says the relation may be; between
        -- them those fix the fan-in, and no third number is asserted.
        assertEqual "tiling: two doors per office"
          2 (fanOut (Arity One Many) (populationOf tiling office) (populationOf tiling door))
        assertEqual "tiling: each door belongs to one office"
          1 (fanIn  (Arity One Many) (populationOf tiling office) (populationOf tiling door))
        assertEqual "shared: two doors per office, as before"
          2 (fanOut (Arity Many Many) (populationOf shared office) (populationOf shared door))
        assertEqual "shared: each door belongs to all three"
          3 (fanIn  (Arity Many Many) (populationOf shared office) (populationOf shared door))
        -- Spec D3 reads these as ManyToOne and AnyAny respectively;
        -- "Test.Spyderisk.GenerateSpec" does that, here it is only the
        -- arithmetic.
    )

  , ( "populations/the-FOUR-ARITIES-each-determine-the-degree"
    , do
        let n = 3 :: Int
            m = 6 :: Int
        assertEqual "fan-out"
          [ f | (_, f, _) <- theFour ] [ fanOut ar n m | (ar, _, _) <- theFour ]
        assertEqual "fan-in"
          [ g | (_, _, g) <- theFour ] [ fanIn  ar n m | (ar, _, _) <- theFour ]
        -- AnyAny is not underdetermined: members of a population are
        -- equivalent, so a many-to-many relation is the complete one.
    )

  , ( "populations/the-DERIVED-fan-in-agrees-with-the-COHERENCE-LAW"
    , do
        -- Both ends are derived from the arity, and where the arity fits
        -- the two populations that agrees with the coherence law
        -- @g = n(A) * f / n(B)@.
        assertEqual "on every arity and population pair that is coherent"
          [ quotient (n `times` fanOut ar n m) m | (ar, n, m) <- fitting ]
          [ fanIn ar n m                         | (ar, n, m) <- fitting ]
    )

  , ( "populations/the-COHERENCE-LAW-counts-the-pairs-from-both-ends"
    , do
        assertEqual "tiling is realisable"
          [] (checkCoherence tiling (theRelation (Arity One Many)))
        assertEqual "so is sharing"
          [] (checkCoherence shared (theRelation (Arity Many Many)))
        assertEqual "three offices, five doors, one office per door is not"
          [Incoherence hasDoor office door 3 5]
          (checkCoherence impossible (theRelation (Arity One Many)))
        assertEqual "nor are three offices and six doors in bijection"
          [Incoherence hasDoor office door 3 6]
          (checkCoherence tiling (theRelation (Arity One One)))
        -- One of the four rows can never fail: AnyAny counts n(A)*n(B) from
        -- both ends whatever the populations are.
        assertEqual "AnyAny always fits"
          [] (concat [ checkCoherence ps (theRelation (Arity Many Many))
                     | ps <- [tiling, shared, impossible] ])
        -- The other three each constrain the populations: equality for
        -- OneToOne, and divisibility one way or the other for the two mixed
        -- rows.  Three offices and six doors fits OneToMany and not ManyToOne.
        assertEqual "six doors cannot tile onto three offices one apiece"
          [Incoherence hasDoor office door 3 6]
          (checkCoherence tiling (theRelation (Arity Many One)))
        assertEqual "but six offices and three doors can"
          [] (checkCoherence (grounding (Map.fromList [(office, 6), (door, 3)])
                                :: Grounding Int)
                             (theRelation (Arity Many One)))
    )

  , ( "populations/SATURATION-is-not-reported-as-a-modelling-error"
    , do
        -- On the ordinal scale, once both ends saturate there is nothing left
        -- to disagree about, and calling that an error would be reporting the
        -- scale's coarseness as the model's mistake.
        let big = grounding (Map.fromList [(office, PVeryMany), (door, PVeryMany)])
        assertBool "the pair count saturates"
          (saturated (populationOf big office
                        `times` fanOut (Arity Many Many) PVeryMany PVeryMany))
        assertEqual "and is passed over"
          [] (checkCoherence big (theRelation (Arity Many Many)))
        -- Below saturation the same check still bites.
        let small = grounding (Map.fromList [(office, PFew), (door, PSome)])
        assertEqual "a coarse but unsaturated model is still checked"
          1 (length (checkCoherence small (theRelation (Arity One One))))
    )
  ]
  where
    -- (arity, n(A), n(B)) triples the arity fits: equinumerous for OneToOne,
    -- n(A) dividing n(B) for OneToMany and the reverse for ManyToOne, and
    -- anything at all for AnyAny.
    fitting :: [(Arity, Int, Int)]
    fitting =
      [ (Arity One  One,  n, n) | n <- [1, 3, 6] ] ++
      [ (Arity One  Many, 3, 6), (Arity One  Many, 1, 7) ] ++
      [ (Arity Many One,  6, 3), (Arity Many One,  7, 1) ] ++
      [ (Arity Many Many, n, m) | (n, m) <- [(1, 1), (3, 6), (6, 3), (2, 7)] ]
