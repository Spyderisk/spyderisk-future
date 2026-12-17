-- | __The scales a file may state its values on__, and how each one's
-- literals are spelled.
--
-- A priors file or a result carries numbers, and a number means nothing until
-- the scale it lives on is known.  So a file declares its scale, and this
-- module is what that name denotes. (Populations come from a model's
-- cardinality, not from a file, but the population scales are still what a run
-- reads them at.)
--
-- @
--   scale likelihood ordinal5        LNegligible LLow LMedium LHigh LVeryHigh
--   scale likelihood probability    a decimal in [0,1]
--
--   scale population ordinal5        PSingleton PFew PSome PMany PVeryMany
--   scale population count          a non-negative integer
-- @
--
-- == A scale is not an implementation
--
-- The file names the __type__ a value is stated at and never the carrier that
-- will consume it.  @ordinal5@ denotes 'Olik', and
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.JavaLik' and
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.DeMorganLik' are two implementations
-- that both read it: a caller wraps after reading.  Which carrier and which
-- solver run is chosen where the calculator is called, and appears in no file.
--
-- == Scales are checked, never converted
--
-- 'sameScale' is the whole of the policy.  A file stating @probability@ read by
-- a caller who wants 'Olik' is __refused__, with both names in the message,
-- and never quietly passed through
-- 'Spyderisk.Likelihood.Impl.Value.Ordinal.olikOfProbability'.
--
-- This follows the rule "Spyderisk.Likelihood.Input.Priors" already states:
-- converting between two stated scales is a named function a caller applies,
-- and never something an input path does on its way past.  A conversion that
-- happens inside a reader is a conversion nobody wrote down, and the answer
-- then depends on it.
--
-- == The literals are derived from the types
--
-- 'ordinal5Lik' and 'ordinal5Pop' enumerate @['minBound' .. 'maxBound']@ and
-- spell each with 'show', so neither can fall behind its type: a sixth level
-- is readable and writable the day it is added.  The same device as
-- "Spyderisk.Exchange.Model"'s core kinds.
--
-- Checked in "Test.Spyderisk.ExchangeSpec".
module Spyderisk.Exchange.Scale
  ( -- * What a scale is
    Scale(..)
  , sameScale
    -- * The likelihood scales
  , ordinal5Lik
  , probability
    -- * The population scales
  , ordinal5Pop
  , count
    -- * Building one
  , enumScale
  ) where

import Spyderisk.Likelihood.Impl.Value.Ordinal (Olik, Opop)

-- ---------------------------------------------------------------------------
-- What a scale is

-- | __A named way of writing one kind of value down.__
--
-- Data, not a class: a scale is chosen at run time by a name in a file, and a
-- class would fix it at compile time.  The same reasoning makes
-- 'Spyderisk.Likelihood.API.Gate.Gate' data.
--
-- The two laws, checked by @exchange\/X5-every-scale-round-trips@ in
-- "Test.Spyderisk.ExchangeSpec":
--
-- [R1 read after show] @'scaleRead' s ('scaleShow' s v) == 'Just' v@ for every
--   @v@ the scale can write.
-- [R2 the name identifies it] two 'Scale's with the same 'scaleName' denote
--   the same type and the same literals.  Not checkable here — it is why
--   'sameScale' compares names and why this module is the only place scales
--   are defined.
data Scale v = Scale
  { scaleName :: String
    -- ^ What a @scale@ line says.
  , scaleRead :: String -> Maybe v
    -- ^ A literal, or 'Nothing' if it is not one of this scale's.
  , scaleShow :: v -> String
    -- ^ The spelling 'scaleRead' accepts.
  }

-- | __Does a file's declared scale name the one a caller is reading at?__
--
-- The refusal message a caller should give is the point of the second
-- component: both names, so that the writer of the file can see which end to
-- change.
sameScale :: Scale v -> String -> Either String ()
sameScale s declared
  | scaleName s == declared = Right ()
  | otherwise = Left ("this run reads the " ++ scaleName s
                        ++ " scale, and the file states " ++ declared
                        ++ "; scales are never converted on the way in, so \
                           \either restate the file or convert it with a \
                           \named function")

-- ---------------------------------------------------------------------------
-- Building one

-- | __A scale over a finite enumeration__, spelled by 'show'.
--
-- Every constructor of the type, and no other literal.  Because the list is
-- @['minBound' .. 'maxBound']@ it cannot drift from the type it describes.
--
-- \(O(n)\) per read for \(n\) constructors, which is five.
enumScale :: (Bounded v, Enum v, Show v) => String -> Scale v
enumScale nm = Scale
  { scaleName = nm
  , scaleRead = \t -> lookup t [ (show v, v) | v <- [minBound .. maxBound] ]
  , scaleShow = show
  }

-- ---------------------------------------------------------------------------
-- The scales

-- | The ordinal likelihood scale: @LNegligible@ … @LVeryHigh@.
ordinal5Lik :: Scale Olik
ordinal5Lik = enumScale "ordinal5"

-- | The ordinal population scale: @PSingleton@ … @PVeryMany@.
--
-- The same name as 'ordinal5Lik', and not an ambiguity: a @scale@ line says
-- which side it is declaring, and the two sides are different sets of
-- literals.
ordinal5Pop :: Scale Opop
ordinal5Pop = enumScale "ordinal5"

-- | Likelihood as a probability: a decimal in \([0,1]\).
--
-- Written with 'show', which round-trips a 'Double' exactly — it emits enough
-- digits to read back identically — so R1 holds at every representable value
-- and not merely at the ones that look tidy.
probability :: Scale Double
probability = Scale
  { scaleName = "probability"
  , scaleRead = \t -> case reads t of
      [(d, "")] | d >= 0 && d <= 1 -> Just d
      _                            -> Nothing
  , scaleShow = show
  }

-- | Population as a whole number of instances.  Non-negative.
count :: Scale Int
count = Scale
  { scaleName = "count"
  , scaleRead = \t -> case reads t of
      [(n, "")] | n >= 0 -> Just n
      _                  -> Nothing
  , scaleShow = show
  }

