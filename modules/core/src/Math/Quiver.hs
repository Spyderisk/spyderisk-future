-- | __Quiv__: quivers and their homomorphisms, with the 'Quiver' constructor
-- sealed so that the endpoint invariant cannot be broken from outside.
--
-- This is the module to import.  Everything here is re-exported from
-- "Math.Quiver.Internal", which documents it and which also exposes the
-- unchecked constructor for the few places that need it.
--
-- The 'Math.Category.Cat' instance for @QuiverHom@ makes this the category
-- /Quiv/; 'abstractPushout' supplies the pushout that "Math.Rewrite"
-- applies rules with.
module Math.Quiver
  ( -- * Quiver (constructor sealed; use emptyQuiver / addObject / addArrow / mkQuiver)
    Quiver
  , qObjects
  , qArrows
  , quiverSrc
  , quiverTrg
  , emptyQuiver
  , addObject
  , addArrow
  , outArrows
  , inArrows
  , mkQuiver
  , terminalQuiver
    -- * Quiver homomorphism (parameterised by map type; use mkQuiverHom)
  , QuiverHom
  , qhSrc
  , qhTrg
  , qhObjMap
  , qhArrMap
  , qhObj
  , qhArr
  , mkQuiverHom
  , addObjMapping
  , addArrMapping
    -- * Injective homomorphism
  , mkInjQuiverHom
    -- * Abstract pushout
  , abstractPushout
    -- * Cat instance re-exported implicitly
  ) where

import Math.Quiver.Internal
