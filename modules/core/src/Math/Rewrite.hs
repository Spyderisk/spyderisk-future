-- | Abstract rewrite control flow.
-- This module provides the 'Rule' type and fixpoint loop combinators.
-- All actual algorithms (match enumeration, pushout computation) are
-- supplied as callbacks; this module imposes no structure on them.
module Math.Rewrite
  ( Rule(..)
  , applyExhaustively
  , closure
  ) where


-- | A rewrite rule in a slice category: two typing morphisms (@lhs@, @rhs@)
-- and an injective embedding of the LHS into the RHS.
data Rule hom inj = Rule
  { lhsTyping :: hom
  , rhsTyping :: hom
  , ruleEmb   :: inj
  }

-- | Apply @rule@ exhaustively to @host@ until no new matches remain.
-- The incremental callback @findNew@ is called with the new elements
-- returned by each @applyOne@; for a full re-search pass @findNew@ can
-- simply ignore the new-elements argument.
-- Returns 'Nothing' from @applyOne@ to skip a match without modifying the host.
applyExhaustively
  :: (host -> rule -> [match])               -- ^ find all initial matches
  -> (host -> rule -> newElems -> [match])   -- ^ find matches from new elements
  -> (rule -> match -> host -> Maybe (host, newElems))  -- ^ apply one match
  -> rule -> host -> host
applyExhaustively findAll findNew applyOne rule host0 =
  go host0 (findAll host0 rule)
  where
    go h []     = h
    go h (m:ms) = case applyOne rule m h of
      Nothing      -> go h ms
      Just (h', ne) -> go h' (ms ++ findNew h' rule ne)

-- | Apply @rules@ in sequence, repeating from the first rule until the
-- host reaches a fixpoint (checked via the supplied equality predicate).
-- The equality predicate should be a fast structural check; for addition-only
-- rules on finite graphs it always terminates.
closure
  :: (host -> host -> Bool)                  -- ^ fixpoint check: old same-as new?
  -> (host -> rule -> [match])
  -> (host -> rule -> newElems -> [match])
  -> (rule -> match -> host -> Maybe (host, newElems))
  -> [rule] -> host -> Either String host
closure sameHost findAll findNew applyOne rules host0 =
  let host' = foldl (\h r -> applyExhaustively findAll findNew applyOne r h) host0 rules
  in if sameHost host0 host'
       then Right host'
       else closure sameHost findAll findNew applyOne rules host'
