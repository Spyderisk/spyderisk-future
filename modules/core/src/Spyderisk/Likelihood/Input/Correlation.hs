-- | __How an exogenous class's own population is read.__  A third input
-- method, beside "Spyderisk.Likelihood.Input.Grounding" (how many instances)
-- and "Spyderisk.Likelihood.Input.Priors" (what each believes): whether those
-- instances act together or apart.
--
-- An exogenous class — one with no cause, carrying only a stated prior — also
-- carries a population: how many exchangeable instances it stands for.
-- 'Correlation' names the two ways to read what that population does to the
-- prior:
--
-- [Independent] the population's @n@ instances are @n@ independent trials at
--   the stated prior.  Today's reading, and the default:
--   'Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics.priorOf'
--   takes the population because the prior over a count frame is a binomial,
--   not two numbers.
-- [Correlated] the population's @n@ instances share one fate: a single draw
--   at the stated prior decides all of them together, so the reading is the
--   two-point distribution — all @n@ fire, or none do — rather than a
--   binomial.  Built by redirecting the class through a synthetic singleton
--   parent at the lift; see "Spyderisk.Infer.Solver.Translate".
--
-- A bare @'Bool'@ would say the same thing, but every call site that reads
-- one would need its own comment to say which way is which; naming the two
-- readings is that comment, paid once.
module Spyderisk.Likelihood.Input.Correlation
  ( Correlation(..)
  ) where

-- | Which of the two readings an exogenous class's population takes.
data Correlation = Correlated | Independent
  deriving (Eq, Ord, Show)
