-- | An exact ground-network oracle, for measuring the error each inference
-- instance incurs on correlated populations.
--
-- The lifted calculators ("Spyderisk.Infer.Solver.Network") approximate a __ground
-- network__: one binary node per /instance/, not per class.  In that network
-- every endogenous node is a deterministic function of its parents (an OR or
-- AND of literals), so the only randomness is in the exogenous priors.  Exact
-- marginals therefore need only enumerate the @2^e@ exogenous assignments, not
-- @2^n@ over all nodes — cheap enough to be a reference for any graph we can
-- draw.
--
-- This is the reference the lifted answers are /wrong against/; it is what
-- makes "how wrong" a number rather than an intuition.
module Test.Oracle
  ( GComb(..)
  , GNode(..)
  , exactMarginals
  , exactAt
  ) where

-- | How a ground node combines its parent literals.
data GComb = GOr | GAnd
  deriving (Eq, Show)

-- | A node of the ground network.  Nodes must be listed in topological order
-- (every parent index strictly less than the node's own index).
data GNode
  = GExo Double              -- ^ exogenous: fires with this probability
  | GGate GComb [(Int, Bool)]
    -- ^ endogenous: deterministic.  Each parent contributes @(index, positive)@;
    -- @False@ means the /negation/ of that parent's value is used.
  deriving (Eq, Show)

-- | Exact marginal firing probability of every node, by enumeration over the
-- exogenous assignments.
--
-- __Cyclic ground networks are allowed, and mean their least fixpoint.__  Each
-- node's value under one exogenous assignment is computed by iterating from
-- all-false to stability rather than by a topological recursion.  On an
-- acyclic network the two agree (the iteration settles in at most @n@ rounds);
-- on a cyclic one the iteration is the /well-founded/ reading --- a node holds
-- only if some repetition-free chain of causes makes it hold --- which is the
-- semantics "Spyderisk.Infer.Solver.Unroll" implements and the only one under
-- which a self-supporting loop stays off.
--
-- Requires the gates to be __monotone__ in the nodes they read: a negated
-- parent inside a cycle can make the iteration oscillate, and there is then no
-- least fixpoint to be the answer.  The same precondition as 'Spyderisk.Infer.Solver.Unroll.unroll'.
exactMarginals :: [GNode] -> [Double]
exactMarginals nodes =
  [ sum [ w | (w, vals) <- worlds, vals !! i ] | i <- [0 .. n - 1] ]
  where
    n      = length nodes
    exos   = [ (i, p) | (i, GExo p) <- zip [0 ..] nodes ]
    worlds = [ (weight bits, evalAll bits) | bits <- assignments (length exos) ]

    -- probability of one exogenous assignment
    weight bits = product [ if b then p else 1 - p
                          | ((_, p), b) <- zip exos bits ]

    -- evaluate every node under one exogenous assignment, by least fixpoint
    evalAll bits = iterate' (replicate n False)
      where
        exoVal = zip (map fst exos) bits

        iterate' cur
          | next == cur = cur
          | otherwise   = iterate' next
          where next = [ step i cur | i <- [0 .. n - 1] ]

        step i cur = case nodes !! i of
          GExo _     -> maybe False id (lookup i exoVal)
          GGate c ps ->
            let lits = [ if pos then cur !! j else not (cur !! j) | (j, pos) <- ps ]
            in  case c of
                  GOr  -> or  lits
                  GAnd -> and lits

-- | All Boolean assignments of the given length.
assignments :: Int -> [[Bool]]
assignments 0 = [[]]
assignments k = [ b : rest | b <- [False, True], rest <- assignments (k - 1) ]

-- | Exact marginal of one node.
exactAt :: Int -> [GNode] -> Double
exactAt i nodes = exactMarginals nodes !! i
