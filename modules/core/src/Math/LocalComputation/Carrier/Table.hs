{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | The __table__ carrier: the exact valuation algebra over any semiring.
--
-- @
--   Φ_x  =  S^(Ω_x)            one semiring value per assignment to x
-- @
--
-- This is the reference implementation.  It satisfies V1--V5 with nothing to
-- check — combination is pointwise @'<.>'@ and marginalisation is a @'<+>'@
-- fold, so V5 is literally the distributive law — and it is exact for every
-- model, at a cost of @∏ |Ω_v|@ entries per factor.
--
-- __Any frame, not just two states.__  A variable's frame size comes from the
-- 'Math.LocalComputation.Frame.Frame' it is given, so @Ω_v@ may be @{0..N_v}@ as readily as @{0,1}@ and
-- nothing here changes: V1--V5 never mention frames, being statements about
-- /which/ variables a valuation is about and never about what they range over.
-- Widening a variable therefore costs entries and nothing structural, and no
-- algorithm over "Math.ValuationAlgebra" was touched to allow it.
--
-- __What it is for.__  Two things, both of which need it to be exact rather
-- than fast:
--
--   * a ground-truth oracle that summary carriers are measured against;
--   * the /specification/ of "Math.LocalComputation.Approx": an approximate carrier
--     says what it approximates by giving maps to and from this type, and each
--     of its operations then has something concrete to be right about.
module Math.LocalComputation.Carrier.Table
  ( Tab(..)
  , mkTab
  , tabAt
  , tabFrame
  , tabBottom
  , tabOne
  ) where


import Data.List (elemIndex)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as Map
import Data.Maybe (fromMaybe)

import Math.Lattice
import Math.LocalComputation.Divisible
import Math.LocalComputation.Frame
import Math.LocalComputation.Idempotence
import Math.Metric
import Math.Semiring
import Math.ValuationAlgebra

-- ---------------------------------------------------------------------------
-- The carrier

-- | A semiring value for every assignment to the domain.
--
-- __Invariant.__  @tabDom@ is sorted by class and duplicate-free, and
-- @tabVal@ is total: exactly @∏ sizes@ keys, each of length @length tabDom@,
-- read in @tabDom@ order, with entry @i@ in @[0 .. size_i - 1]@.  'mkTab'
-- establishes it; every operation below preserves it.
data Tab s = Tab
  { tabDom :: Frame           -- ^ sorted, duplicate-free, with each class's size
  , tabVal :: Map [Int] s     -- ^ keyed by assignment, in @tabDom@ order
  }

instance Show s => Show (Tab s) where
  show t = "Tab " ++ show (tabDom t) ++ " " ++ show (Map.toList (tabVal t))

-- | Two tables are equal when they agree everywhere.
instance Eq s => Eq (Tab s) where
  a == b = tabDom a == tabDom b && tabVal a == tabVal b

-- | The frame, i.e. 'tabDom'.  Named separately because callers usually want
-- it for its sizes rather than for its domain.
tabFrame :: Tab s -> Frame
tabFrame = tabDom

-- | Build a table from a function on assignments, normalising the frame.
--
-- The caller's function is given the assignment as a lookup
-- @VarId -> Int@ rather than as a list, so it cannot depend on the frame's
-- internal order.
mkTab :: Frame -> ((VarId -> Int) -> s) -> Tab s
mkTab cs f = Tab fr $ Map.fromList
  [ (c, f (\x -> c !! idx x)) | c <- assignments fr ]
  where
    fr    = normFrame cs
    idx x = fromMaybe (error "Math.LocalComputation.Carrier.Table.mkTab: absent")
                      (elemIndex x (map fst fr))

-- | The value at an assignment, given as a lookup.
tabAt :: Semiring s => Tab s -> (VarId -> Int) -> s
tabAt t at = Map.findWithDefault zero [ at x | (x, _) <- tabDom t ] (tabVal t)

-- | The all-'zero' table on a frame: the least element of the fibre over that
-- frame, when the semiring is idempotent and @'Lattice' (Tab s)@ therefore
-- exists.
--
-- Not a member of 'Lattice', because it is not an operation on valuations: it
-- consumes none and needs the frame to know what shape to build.  Nothing in
-- "Math.LocalComputation.Algorithm" calls it — Kleene's floor is the model's,
-- not the lattice's — so its only consumer is
-- @lattice\/bottom-is-least@ in "Test.Infer.LatticeSpec".
--
-- \(\prod_v |\Omega_v|\) entries, one per assignment.
tabBottom :: Semiring s => Frame -> Tab s
tabBottom fr = Tab fr' (Map.fromList [ (c, zero) | c <- assignments fr' ])
  where fr' = normFrame fr

-- ---------------------------------------------------------------------------
-- The algebra

instance Semiring s => ValuationAlgebra (Tab s) where
  vDomain = frameDomain . tabDom

  -- Pointwise product on the union.  V1 is the union; V2 follows from
  -- commutativity and associativity of (<.>); V5 is distributivity.
  combine f g = Tab fr $ Map.fromList
    [ (c, look f into_f c <.> look g into_g c) | c <- assignments fr ]
    where
      fr          = normFrame (tabDom f ++ tabDom g)
      into_f      = projector fr (frameDomain (tabDom f))
      into_g      = projector fr (frameDomain (tabDom g))
      look t at c = Map.findWithDefault zero (at c) (tabVal t)

  -- Sum out everything outside x.  This is the operation a conditional
  -- distribution cannot perform: it needs the value, not a pending argument.
  marginalise x t
    | not (x' `domSubset` vDomain t) = error $
        "Math.LocalComputation.Carrier.Table.marginalise: " ++ show x'
          ++ " is not a sub-domain of " ++ show (vDomain t)
    | otherwise = Tab fr $ Map.fromListWith (<+>)
        [ (onto c, v) | (c, v) <- Map.toList (tabVal t) ]
    where
      x'   = x
      fr   = frameMeet (tabDom t) x
      onto = projector (tabDom t) x

-- | Pointwise 'sdiv' on the union, which is 'combine' with the semiring's
-- division in place of its product — so D2 is 'combine' \'s domain rule and D1
-- is the scalar inverse law taken cell by cell.
--
-- __The union, not the difference.__  Dividing does not remove a variable any
-- more than combining adds one: @f ⊘ g@ is about every variable either
-- mentions, and it is 'marginalise' that shrinks a domain.  HUGIN only ever
-- divides by a valuation on a sub-domain, where the union is @f@\'s own
-- domain and nothing widens.
--
-- \(\prod_v |\Omega_v|\) cells over the union, one 'sdiv' each.
instance DivisibleSemiring s => DivisibleValuation (Tab s) where
  vDivide f g = Tab fr $ Map.fromList
    [ (c, look f into_f c `sdiv` look g into_g c) | c <- assignments fr ]
    where
      fr          = normFrame (tabDom f ++ tabDom g)
      into_f      = projector fr (frameDomain (tabDom f))
      into_g      = projector fr (frameDomain (tabDom g))
      look t at c = Map.findWithDefault zero (at c) (tabVal t)

-- | Absorption lifts pointwise, exactly as division does: @combine@ is
-- @'<.>'@ cell by cell and @marginalise@ a @'<+>'@-fold, so
-- @f ⊗ f↓x = f@ is the semiring's @a '<.>' (a '<+>' b) = a@ applied at each
-- cell of @f@ with @b@ ranging over the cells summed into that one.  The
-- instance is therefore exactly as wide as 'Math.Semiring.Absorptive' is, and
-- @Tab P@ is outside it.
instance Absorptive s => IdempotentCombination (Tab s)

-- | Pointwise, from the semiring's own order.  __Available for every
-- semiring__, because @⊔@ /is/ @⊕@ (law C5) and nothing about computing a
-- fibrewise @'<+>'@ needs it to be idempotent.  Whether the result orders
-- anything is 'IdempotentValuation' 's claim, below.
instance (Semiring s, Eq s) => Lattice (Tab s) where
  vJoin f g
    | tabDom f /= tabDom g = error $
        "Math.LocalComputation.Carrier.Table.vJoin: frames differ, "
          ++ show (tabDom f) ++ " vs " ++ show (tabDom g)
    | otherwise = Tab (tabDom f) (Map.unionWith (<+>) (tabVal f) (tabVal g))

  vLte f g
    | tabDom f /= tabDom g = error $
        "Math.LocalComputation.Carrier.Table.vLte: frames differ, "
          ++ show (tabDom f) ++ " vs " ++ show (tabDom g)
    | otherwise = and [ sLte v (Map.findWithDefault zero c (tabVal g))
                      | (c, v) <- Map.toList (tabVal f) ]

-- ---------------------------------------------------------------------------
-- The full structure

-- | The all-'one' table on a frame: \(e_d\), the neutral element of that
-- fibre, and the identity of 'combine' on it.
tabOne :: Semiring s => Frame -> Tab s
tabOne fr = mkTab fr (const one)

-- | __The sup metric__, and infinity across fibres.
--
-- \(d(f,g) = \max_c d(f(c), g(c))\) over the shared frame, which is a genuine
-- extended metric whenever the semiring's is: M1--M3 lift pointwise from @s@,
-- and M4 holds by construction since valuations on different frames are given
-- distance infinity rather than compared cell by cell.
instance (MetricSpace s, Eq s) => MetricSpace (Tab s) where
  dist f g
    | tabDom f /= tabDom g = 1 / 0
    | otherwise = maximum (0 : Map.elems (Map.intersectionWith dist (tabVal f)
                                                                   (tabVal g)))

-- | __Exact.__  This carrier satisfies V1--V5 on the nose, so its tolerance is
-- zero and every lax law reads as its strict form.  That is the whole content
-- of the instance, and it is the claim the rest of the library measures other
-- carriers against.
instance (Semiring s, MetricSpace s, Eq s) => LaxValuationAlgebra (Tab s) where
  vEps = 0

-- | The fibrewise semiring, exposed.  @'vPlus'@ is pointwise @'<+>'@ — note
-- that this is the same computation as 'vJoin' above, which is precisely C5:
-- the join /is/ the sum exactly when @'<+>'@ is idempotent, and 'vJoin' is
-- available only then while 'vPlus' is available always.
-- | The ambient setup is the frame assignment \(X \mapsto |\Omega_X|\), which is
-- exactly the literature's, and nothing else: this carrier has no policy dial.
instance (Semiring s, MetricSpace s, Eq s) => SemiringValuationAlgebra (Tab s) where
  type Env (Tab s) = VarId -> Int

  vPlus f g
    | tabDom f /= tabDom g = error $
        "Math.LocalComputation.Carrier.Table.vPlus: frames differ, "
          ++ show (tabDom f) ++ " vs " ++ show (tabDom g)
    | otherwise = Tab (tabDom f) (Map.unionWith (<+>) (tabVal f) (tabVal g))

  vZero env d = tabBottom (envFrame env d)
  vOne  env d = tabOne    (envFrame env d)

-- | Idempotence lifts pointwise: @f ⊕ f@ is @'<+>'@ applied cell by cell, so
-- the fibre is idempotent exactly when the scalar semiring is.  This is the
-- one line that carries 'Math.Semiring.Idempotent' up to the carrier, and the
-- reason @Tab P@ is refused by every fixpoint solver while @Tab Poss@ is not.
instance (Idempotent s, MetricSpace s, Eq s) => IdempotentValuation (Tab s)

-- | The frame of a domain, read off the ambient assignment.  This is
-- \(\Omega_d = \prod_{X \in d} \Omega_X\) --- the one place a 'Domain' becomes
-- a 'Frame', and the reason a carrier needs no per-value shape to build a
-- constant.
envFrame :: (VarId -> Int) -> Domain -> Frame
envFrame env d = [ (x, env x) | x <- domElems d ]
