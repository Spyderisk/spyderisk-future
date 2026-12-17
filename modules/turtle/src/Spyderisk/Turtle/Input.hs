-- | __A causal model in Turtle, and a priors file, as what a solver takes.__
--
-- The Turtle carries the model, the populations (from @score:cardinality@) and
-- which classes are correlated (from @score:population_correlation@).  It
-- carries no likelihood: those come from a priors file, which is required,
-- since a prior nobody wrote is what a risk calculation must not contain.
--
-- A third file may be given, the annotations ("Spyderisk.Turtle.Annotations"):
-- a population for each class and an arity for each edge, derived from the
-- tangible model.  Without it a class has the Singleton\/NonSingleton bit it
-- is written with and an edge takes the default for its kind, which is right
-- only where every class is a singleton.  With it, a class it names has its
-- count, converted to the population scale by the function the caller passes,
-- and an edge it names has its arity; whatever it does not name is read as
-- before.
--
-- The result is the 'Spyderisk.Infer.ModelInput' a solver takes.
module Spyderisk.Turtle.Input
  ( readModelInputTurtle
  , modelInputOfReading
  , modelInputOfReadingWith
  ) where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set

import Math.TypedGraph (NodeId(..))
import Spyderisk.Exchange
import Spyderisk.Exchange.Model (Declarations(..))
import Spyderisk.Infer (ModelInput)
import Spyderisk.Likelihood.Input.Grounding (Grounding)
import Spyderisk.Model.Sort (Nid(..))
import Spyderisk.Turtle.Annotations (Annotations(..))
import Spyderisk.Turtle.Causal
import Spyderisk.Turtle.Graph

-- | Read the domain model, the causal model and a priors file.
readModelInputTurtle
  :: Scale i -> Scale p
  -> [FilePath]        -- ^ the domain model: one file, or one for each of its parts
  -> FilePath          -- ^ the causal model, @causal_model.ttl@
  -> String            -- ^ the text of the priors file
  -> IO (Either [Defect] (ModelInput i p, [Remark]))
readModelInputTurtle si sp domainF causalF priors = do
  d <- readTurtleFiles domainF
  c <- readTurtleFile causalF
  pure $ case (d, c) of
    (Left e, _)         -> Left [Defect 0 "" e]
    (_, Left e)         -> Left [Defect 0 "" e]
    (Right dg, Right cg) -> do
      reading <- readCausal dg cg
      modelInputOfReading si sp reading priors

-- | The pure half: a reading and a priors file's text.
modelInputOfReading
  :: Scale i -> Scale p -> CausalReading -> String
  -> Either [Defect] (ModelInput i p, [Remark])
modelInputOfReading = modelInputOfReadingWith (const Nothing) Nothing

-- | The same, with annotations.  The function turns a count into a population
-- of the scale being read at; it is the caller's named conversion, and a scale
-- that has none passes @const Nothing@, which refuses annotated populations.
modelInputOfReadingWith
  :: (Int -> Maybe p) -> Maybe Annotations
  -> Scale i -> Scale p -> CausalReading -> String
  -> Either [Defect] (ModelInput i p, [Remark])
modelInputOfReadingWith convert mAnn si sp reading0 priors = do
  let an        = maybe (Annotations Map.empty Map.empty) id mAnn
      decls0    = crDeclarations reading0
      reading   = reading0 { crDeclarations = decls0
        { declEdges = [ (n, a, s, t, maybe ar Just (Map.lookup n (anArities an)))
                      | (n, a, s, t, ar) <- declEdges decls0 ] } }
      classes   = Set.fromList (map fst (declClasses decls0))
      edges     = Set.fromList [ n | (n, _, _, _, _) <- declEdges decls0 ]
      annotated = Map.filterWithKey (\k _ -> Set.member k classes) (anPopulations an)
      bitOnly   = Map.filterWithKey (\k _ -> not (Map.member k annotated)) (crPopulations reading)
      unknown   = [ remark ("the annotation for the class " ++ k ++ " is not read: the causal model has no such class")
                  | k <- Map.keys (anPopulations an), not (Set.member k classes) ]
                  ++ [ remark ("the annotation for the edge " ++ k ++ " is not read: the causal model has no such edge")
                     | k <- Map.keys (anArities an), not (Set.member k edges) ]
  counts     <- case [ k | (k, n) <- Map.toList annotated, Nothing <- [convert n] ] of
                  [] -> Right (Map.fromList [ (Nid (NodeId k), v)
                                            | (k, n) <- Map.toList annotated, Just v <- [convert n] ])
                  ks -> Left [ Defect 0 "" ("the population scale " ++ scaleName sp
                                             ++ " cannot state the annotated population of " ++ k)
                             | k <- ks ]
  bits       <- populations sp bitOnly
  (_, ps)    <- readPriorsFile si priors
  let vs0 = noValues { valPopulations = Map.union counts bits
                     , valCorrelated  = Set.map (Nid . NodeId) (crCorrelated reading) }
      vs  = mergePriorStatements ps vs0
  (mi, rs) <- modelInput (Just "read from Turtle") (crDeclarations reading) vs
  pure (mi, [ remark ("the predicate " ++ p ++ " is not read: the causal model \
                      \uses it, and the mapping does not name it")
            | p <- crUnread reading ]
            ++ unknown ++ rs)

populations :: Scale p -> Map.Map String Cardinality -> Either [Defect] (Grounding p)
populations sp cards = do
  let word Singleton    = "PSingleton"
      word NonSingleton = "PMany"
      bad = [ Defect 0 "" ("the population scale " ++ scaleName sp
                           ++ " cannot state a " ++ show c ++ " class: it does not read "
                           ++ word c)
            | c <- Set.toList (Set.fromList (Map.elems cards))
            , Nothing <- [scaleRead sp (word c)] ]
  if not (null bad) then Left bad else
    Right (Map.fromList [ (Nid (NodeId n), v)
                        | (n, c) <- Map.toList cards, Just v <- [scaleRead sp (word c)] ])
