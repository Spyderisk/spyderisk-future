-- | __A Turtle file as a set of triples__, and the lookups the readers make
-- on one.
--
-- This is the only module that touches @rdf4h@: it parses a file with the
-- library's Turtle parser and hands back plain 'Term's, so that every reader
-- above it is a function of ordinary Haskell values.  A parse failure is
-- reported with the file's name; nothing is read from the network.
module Spyderisk.Turtle.Graph
  ( -- * Terms and graphs
    Term(..)
  , Graph
  , fromTriples
  , triplesOf
    -- * Reading a file
  , readTurtleFile
  , readTurtleFiles
  , readTurtleText
    -- * Names
  , curie
  , expandCurie
  , prefixesOf
  , withPrefixes
    -- * Lookups
  , objectsOf
  , pairsOf
  , subjectsOf
  , allSubjects
  , iris
  ) where

import qualified Data.RDF as R
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.List (isPrefixOf)
import qualified Data.Text as T

-- | A node of an RDF graph, as far as the readers distinguish them.  A literal
-- keeps its lexical form only: no reader here consults a datatype or a
-- language tag.
data Term = Iri String | Lit String | Blank String
  deriving (Eq, Ord, Show)

-- | A graph, indexed by subject and predicate, with the prefixes its file
-- declared.  \(O(\log n)\) per lookup.
data Graph = Graph (Map (Term, String) (Set Term)) [(String, String)]

instance Semigroup Graph where
  Graph a p <> Graph b q = Graph (Map.unionWith Set.union a b) (p ++ q)

instance Monoid Graph where
  mempty = Graph Map.empty []

-- | The prefixes a graph's file declared, as (prefix, namespace).
prefixesOf :: Graph -> [(String, String)]
prefixesOf (Graph _ ps) = ps

-- | A prefixed name as an IRI, by the graph's prefixes; the name itself where
-- its prefix is not one of them.
expandCurie :: Graph -> String -> String
expandCurie (Graph _ ps) name = case break (== ':') name of
  (p, ':' : rest) | Just ns <- lookup p ps -> ns ++ rest
  _ -> name

-- | An IRI as a prefixed name, by the longest namespace among the graph's
-- prefixes that begins it; the IRI itself where none does.  This is how a type
-- of a domain is named: @spaces:Space@, not
-- @http://surridge.net/ns/spaces#Space@.
curie :: Graph -> String -> String
curie (Graph _ ps) iri =
  case [ (length ns, p ++ ":" ++ drop (length ns) iri)
       | (p, ns) <- ps, not (null ns), ns `isPrefixOf` iri ] of
    [] -> iri
    cs -> snd (maximum cs)

-- | \(O(n \log n)\).
fromTriples :: [(Term, String, Term)] -> Graph
fromTriples ts = Graph (Map.fromListWith Set.union [ ((s, p), Set.singleton o) | (s, p, o) <- ts ]) []

-- | Every triple, in subject, predicate, object order.
triplesOf :: Graph -> [(Term, String, Term)]
triplesOf (Graph m _) = [ (s, p, o) | ((s, p), os) <- Map.toAscList m, o <- Set.toAscList os ]

withPrefixes :: [(String, String)] -> Graph -> Graph
withPrefixes ps (Graph m _) = Graph m ps

-- | Parse Turtle text.
readTurtleText :: String -> Either String Graph
readTurtleText txt =
  case R.parseString (R.TurtleParser Nothing Nothing) (T.pack txt) :: Either R.ParseFailure (R.RDF R.TList) of
    Left e  -> Left (show e)
    Right g -> Right (fromRdf g)

-- | Parse several Turtle files as one graph: their triples together, and the
-- prefixes of each.  This is how a domain model stated in parts is read; the
-- parts need not declare the same prefixes.  Stops at the first file that does
-- not parse.
readTurtleFiles :: [FilePath] -> IO (Either String Graph)
readTurtleFiles paths = fmap mconcat . sequence <$> mapM readTurtleFile paths

-- | Parse a Turtle file.
readTurtleFile :: FilePath -> IO (Either String Graph)
readTurtleFile path = do
  r <- R.parseFile (R.TurtleParser Nothing Nothing) path :: IO (Either R.ParseFailure (R.RDF R.TList))
  pure $ case r of
    Left e  -> Left (path ++ ": " ++ show e)
    Right g -> Right (fromRdf g)

fromRdf :: R.RDF R.TList -> Graph
fromRdf g = withPrefixes
  [ (T.unpack k, T.unpack v)
  | (k, v) <- (case R.prefixMappings g of R.PrefixMappings pm -> Map.toList pm) ]
  (fromTriples [ (node s, T.unpack (predicate p), node o) | R.Triple s p o <- R.triplesOf g ])
  where
    node (R.UNode t)     = Iri (T.unpack t)
    node (R.BNode t)     = Blank (T.unpack t)
    node (R.BNodeGen i)  = Blank ("_gen" ++ show i)
    node (R.LNode (R.PlainL t))    = Lit (T.unpack t)
    node (R.LNode (R.PlainLL t _)) = Lit (T.unpack t)
    node (R.LNode (R.TypedL t _))  = Lit (T.unpack t)
    predicate (R.UNode t) = t
    predicate _           = T.empty

-- | The objects of a subject's statements with one predicate.
objectsOf :: Graph -> String -> String -> Set Term
objectsOf (Graph m _) s p = Map.findWithDefault Set.empty (Iri s, p) m

-- | Every (subject, object) of a predicate.
pairsOf :: Graph -> String -> [(Term, Term)]
pairsOf (Graph m _) p = [ (s, o) | ((s, p'), os) <- Map.toAscList m, p' == p, o <- Set.toAscList os ]

-- | Every subject that has a statement with the predicate and the object.
subjectsOf :: Graph -> String -> Term -> [Term]
subjectsOf (Graph m _) p o = [ s | ((s, p'), os) <- Map.toAscList m, p' == p, Set.member o os ]

-- | Every subject, once.
allSubjects :: Graph -> [Term]
allSubjects (Graph m _) = Set.toAscList (Set.fromList [ s | (s, _) <- Map.keys m ])

-- | The IRIs among some terms.
iris :: Set Term -> [String]
iris ts = [ i | Iri i <- Set.toAscList ts ]
