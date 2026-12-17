{-# LANGUAGE OverloadedStrings #-}

-- |
-- Inline the source of each declaration into the generated documentation.
--
-- Haddock, run with @--hyperlinked-source@, writes two things: a page per
-- module, and a syntax-highlighted, hyperlinked copy of the module's source
-- under @doc\/src@.  It joins them with a @Source@ link per declaration, so
-- reading the code behind a signature means leaving the page.
--
-- This program removes that step.  For every declaration on a module page it
-- cuts that declaration -- and only that declaration -- out of the source
-- page, rewrites the identifier links inside it to point at the /documentation/
-- rather than back at the source tree, and folds the result into a
-- @\<details\>@ under the signature.  The reader expands the definition in
-- place, and every name in it leads to that name's documentation.
--
-- It is a post-processing pass: it reads and rewrites @doc\/@ after Haddock
-- has finished, and knows nothing about Haskell beyond what the generated
-- HTML already says.  Running it twice over the same tree is harmless -- the
-- second run finds no @Source@ links left to replace.
--
-- Usage: @doc-inline [DOCDIR]@, where @DOCDIR@ defaults to @doc@.
--
-- == What it relies on
--
-- Four regularities of Haddock's output, all of them stable across the
-- versions that support @--hyperlinked-source@:
--
-- * a declaration's @Source@ link is @\<a href="src\/M.html#anchor"
--   class="link"\>Source\<\/a\>@, and the anchor is either the declaration's
--   name or @line-N@;
-- * the source page is one @\<pre\>@ in which every line begins with a
--   @\<span id="line-N"\>\<\/span\>@ marker;
-- * a definition is anchored by @id="name"@ at its binding occurrence, with
--   the name percent-encoded;
-- * a documentation anchor is @id="t:name"@ or @id="v:name"@, with the name
--   escaped by writing each non-alphanumeric character as @-CODE-@.
--
-- == What it deliberately leaves alone
--
-- The @Source@ link in the page menu, which still opens the whole module, and
-- the @Source@ links in instance tables.  The latter point at whatever line
-- the instance was derived on -- for a @deriving@ clause, the data
-- declaration -- so inlining them would repeat a type's definition under each
-- of its instances.  Those rows already carry an @Instance details@ expander.
module Main (main) where

import Control.Monad (forM, guard, unless, when)
import Data.Char (chr, digitToInt, isAlphaNum, isDigit, isHexDigit, isSpace)
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IM
import Data.List (isPrefixOf, isSuffixOf)
import Data.Maybe (fromMaybe)
import Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.ByteString as BS
import System.Directory (doesDirectoryExist, listDirectory)
import System.Environment (getArgs)
import System.Exit (die)
import System.FilePath ((</>))

-- * Driver

main :: IO ()
main = do
    args <- getArgs
    let docDir = case args of
            (d : _) -> d
            []      -> "doc"
        srcDir = docDir </> "src"

    ok <- doesDirectoryExist srcDir
    unless ok $
        die $ "doc-inline: " <> srcDir <> " does not exist; was haddock run "
           <> "with --hyperlinked-source?"

    pageNames <- filter isModulePage <$> listDirectory docDir
    srcNames  <- filter (".html" `isSuffixOf`) <$> listDirectory srcDir

    -- Both trees are held in memory at once.  The documentation is a few tens
    -- of megabytes and the pass touches every page, so streaming would buy
    -- nothing.
    sources <- fmap M.fromList . forM srcNames $ \f -> do
        t <- readUtf8 (srcDir </> f)
        pure (T.pack f, sourcePage t)

    pages <- forM pageNames $ \f -> (,) f <$> readUtf8 (docDir </> f)

    let env = Env { envSource = sources
                  , envDoc    = M.fromList (map (docPage . snd) pages)
                  }

    counts <- forM pages $ \(f, t) -> do
        let (t', n) = inlinePage env t
            t''     = wrapRemarks t'
        when (n > 0 || t'' /= t) $ writeUtf8 (docDir </> f) t''
        pure n

    installStyle (docDir </> "linuwial.css")

    putStrLn $ "doc-inline: " <> show (sum counts) <> " declarations inlined "
            <> "into " <> show (length (filter (> 0) counts)) <> " pages"

-- | The pages that carry declarations: one per module.  The contents page and
-- the index pages have no @Source@ links, and reading them costs nothing, but
-- naming the exclusion keeps the intent visible.
isModulePage :: FilePath -> Bool
isModulePage f =
    ".html" `isSuffixOf` f && not ("doc-index" `isPrefixOf` f) && f /= "index.html"

readUtf8 :: FilePath -> IO Text
readUtf8 = fmap TE.decodeUtf8 . BS.readFile

writeUtf8 :: FilePath -> Text -> IO ()
writeUtf8 f = BS.writeFile f . TE.encodeUtf8

-- * The two indices

-- | Everything the rewrite needs to know about the tree as a whole.
data Env = Env
    { envSource :: Map Text SourcePage
      -- ^ Keyed by source file name, @Math.Lattice.html@ -- the form the
      -- @Source@ links use.
    , envDoc    :: Map Text DocPage
      -- ^ Keyed by dotted module name, @Math.Lattice@ -- the form the links
      -- /inside/ the source use.
    }

-- | A module's documentation page, reduced to what a link into it needs: the
-- file to point at, and the anchors it actually defines.
data DocPage = DocPage
    { dpFile    :: Text
      -- ^ @Math-Lattice.html@.
    , dpAnchors :: Map (Char, Text) Text
      -- ^ @(namespace, plain name)@ to the anchor as written, so that an
      -- operator's mangled anchor never has to be reconstructed.
    }

-- | A module's source page, cut into lines twice over: as HTML, which is what
-- gets inlined, and as plain text, which is what decides where a declaration
-- ends.
data SourcePage = SourcePage
    { spHtml   :: IntMap Text
    , spText   :: IntMap Text
    , spAnchor :: Map Text Int
      -- ^ Definition anchor to the line it sits on.  A name that is anchored
      -- twice -- a type and its constructor -- keeps its first, outermost
      -- occurrence, which is the one whose extent covers both.
    }

docPage :: Text -> (Text, DocPage)
docPage page = (modName, DocPage { dpFile = file, dpAnchors = anchors })
  where
    -- <title>Math.Lattice</title> is the only place the page names its module
    -- in dotted form; the file name has had the dots replaced by dashes, which
    -- is not invertible in general.
    modName = T.takeWhile (/= '<') (T.drop 7 (snd (T.breakOn "<title>" page)))
    file    = T.replace "." "-" modName <> ".html"
    anchors = M.fromList
        [ ((ns, unmangle nm), a)
        | a <- attributes "id=\"" page
        , Just (ns, rest) <- [T.uncons a]
        , ns == 't' || ns == 'v'
        , Just nm <- [T.stripPrefix ":" rest]
        ]

sourcePage :: Text -> SourcePage
sourcePage full = SourcePage
    { spHtml   = IM.fromList ls
    , spText   = IM.fromList [ (n, plain h) | (n, h) <- ls ]
    , spAnchor = M.fromListWith (\_new old -> old)
        [ (a, n)
        | (n, h) <- ls
        , a <- attributes "id=\"" h
        , not ("line-" `T.isPrefixOf` a || "local-" `T.isPrefixOf` a)
        ]
    }
  where
    body = T.drop 5 (snd (T.breakOn "<pre>" full))
    ls   = sourceLines (fst (T.breakOn "</pre>" body))

-- | Cut the body of a source page at its line markers.  The first line has no
-- marker -- it is whatever precedes the marker for line two.
sourceLines :: Text -> [(Int, Text)]
sourceLines = go 1
  where
    marker = "<span id=\"line-"
    go n t = case T.breakOn marker t of
        (chunk, rest)
            | T.null rest -> [(n, chunk)]
            | otherwise ->
                let after       = T.drop (T.length marker) rest
                    (digits, r) = T.span isDigit after
                in (n, chunk) : go (readInt digits) (T.drop 9 r) -- "\"></span>"

-- | A source line as the reader sees it: no markup, no entities.  Only the
-- indentation and the tokens matter, so the trailing newline goes too.
plain :: Text -> Text
plain = T.stripEnd . unescape . stripTags

stripTags :: Text -> Text
stripTags t = case T.breakOn "<" t of
    (a, rest)
        | T.null rest -> a
        | otherwise   -> a <> stripTags (T.drop 1 (snd (T.breakOn ">" rest)))

-- | Expand the character references Haddock writes for markup characters and
-- for everything outside ASCII.
unescape :: Text -> Text
unescape t = case T.breakOn "&" t of
    (a, rest)
        | T.null rest -> a
        | otherwise ->
            let (ent, r) = T.breakOn ";" (T.drop 1 rest)
            in if T.null r
                 then a <> rest
                 else a <> entity ent <> unescape (T.drop 1 r)
  where
    entity e = case e of
        "lt"   -> "<"
        "gt"   -> ">"
        "amp"  -> "&"
        "quot" -> "\""
        "apos" -> "'"
        _ | Just d <- T.stripPrefix "#" e, T.all isDigit d, not (T.null d)
              -> T.singleton (chr (readInt d))
          | otherwise -> "&" <> e <> ";"

-- | The values of every occurrence of one attribute, in order.
attributes :: Text -> Text -> [Text]
attributes attr = go
  where
    go t = case T.breakOn attr t of
        (_, rest)
            | T.null rest -> []
            | otherwise ->
                let (v, r) = T.breakOn "\"" (T.drop (T.length attr) rest)
                in v : go r

-- * Finding a declaration

-- | The source of one declaration, ready to be dropped into a page, or
-- 'Nothing' if the link does not resolve -- in which case the caller leaves
-- the original @Source@ link alone rather than emitting something broken.
sliceFor :: Env -> Text -> Maybe Text
sliceFor env href = do
    page <- M.lookup file (envSource env)
    (line, name) <- case T.stripPrefix "line-" frag of
        Just n  -> Just (readInt n, Nothing)
        Nothing -> do
            n <- M.lookup frag (spAnchor page)
            pure (n, Just (percentDecode frag))
    let (from, to) = extent page name line
        html = mconcat [ IM.findWithDefault "" i (spHtml page) | i <- [from .. to] ]
    -- A class method with no default is one line long, and that line is the
    -- signature the page has already printed.  There is nothing to show, so
    -- the link is left as it was rather than opening onto a repetition.
    guard (not (isBareSignature (IM.findWithDefault "" from (spText page)) && from == to))
    pure (rewriteSlice env (dropFinalNewline html))
  where
    (file, rest) = T.breakOn "#" href
    frag         = T.drop 1 rest

-- | A line that declares a type and defines nothing.  The @=>@ of a context
-- is not a definition, and @->@ contains no @=@ to begin with.
isBareSignature :: Text -> Bool
isBareSignature l =
    "::" `T.isInfixOf` l && not (T.any (== '=') (T.replace "=>" "" l))

-- | Every source line ends in a span holding its newline, so a slice would
-- otherwise close on a blank line inside the box.
dropFinalNewline :: Text -> Text
dropFinalNewline t = case T.stripSuffix "<span>\n</span>" t of
    Just t' -> t'
    Nothing -> fromMaybe t (T.stripSuffix "\n" t)

-- | How far a declaration reaches, given the line its name is anchored on.
--
-- The rule is the one a reader applies by eye: the declaration owns every
-- following line that is indented past it, and also any line at its own
-- indentation that mentions its name -- which is what makes a signature, its
-- equations and its @where@ block one unit, and what stops a class method at
-- the next method rather than at the end of the class.  Blank and comment
-- lines carry the run forward but cannot end it, so a trailing comment
-- belongs to whatever comes next.
--
-- The same rule runs backwards for one step's worth of the same reason: a
-- function is anchored at its first equation, and the type signature above it
-- is the part a reader most wants to see.
extent :: SourcePage -> Maybe Text -> Int -> (Int, Int)
extent page name from = (back from, go (from + 1) from)
  where
    -- A signature may be several lines long, so the step above the first
    -- equation skips the continuation lines before testing.  The preceding
    -- declaration's own indented body is skipped the same way, and then
    -- rejected: the line it hangs from carries a different name.
    back n
        | m >= 1, let l = lineAt m
        , not (blank l), not (comment l), indent l == base, defines l
        = back m
        | otherwise = n
      where m = skipBody (n - 1)

    skipBody k
        | k >= 1, let l = lineAt k, not (blank l), indent l > base = skipBody (k - 1)
        | otherwise = k

    lineAt n = IM.findWithDefault "" n (spText page)
    end      = maybe 0 fst (IM.lookupMax (spText page))
    base     = indent (lineAt from)

    go n best
        | n > end       = best
        | not (accept l) = best
        | strong l      = go (n + 1) n
        | otherwise     = go (n + 1) best
      where l = lineAt n

    accept l
        | blank l         = True
        | indent l > base = True
        | comment l       = True
        | otherwise       = defines l

    strong l = accept l && not (blank l) && not (comment l)

    -- The name has to be in a defining position -- the head of the line, or
    -- the second token, which is where an infix definition's operator and an
    -- associated type's name both sit -- and not merely somewhere on the
    -- line.  A class is named by every signature constrained by it, and by
    -- every one of its instances, and those are other declarations; the
    -- keywords that open one are what rules them out.
    defines l = case (name, take 2 (tokens l)) of
        (Nothing, _)        -> False
        (_, [])             -> False
        (Just nm, a : rest)
            | a `elem` opensDeclaration -> False
            | otherwise                 -> a == nm || take 1 rest == [nm]

    opensDeclaration :: [Text]
    opensDeclaration =
        [ "class", "instance", "module", "import", "deriving", "foreign"
        , "infix", "infixl", "infixr", "pattern"
        ]

    blank   = T.null . T.strip
    comment = T.isPrefixOf "--" . T.stripStart
    indent  = T.length . T.takeWhile (== ' ')

-- | A line's identifiers and operators, so that a line at the declaration's
-- own indentation can be tested for the declaration's name.  Identifiers and
-- operator symbols are separate runs, which is what lets an infix definition
-- @a \<+\> b = ...@ be recognised as belonging to @(\<+\>)@.
tokens :: Text -> [Text]
tokens t
    | T.null t     = []
    | isIdent c    = let (a, b) = T.span isIdent t in a : tokens b
    | isSymbol c   = let (a, b) = T.span isSymbol t in a : tokens b
    | otherwise    = tokens (T.drop 1 t)
  where
    c = T.head t
    isIdent x  = isAlphaNum x || x == '_' || x == '\''
    isSymbol x = x `elem` ("!#$%&*+./<=>?@\\^|-~:" :: String)

-- * Rewriting a slice

-- | Prepare a fragment of a source page for life on a documentation page:
-- drop the anchors, which would collide with the page's own, and send every
-- link that has a documented target to that target's documentation.
rewriteSlice :: Env -> Text -> Text
rewriteSlice env = rewriteLinks env . stripIds

-- | Remove every @id@ attribute.  The line markers and definition anchors are
-- meaningful on a source page and duplicate identifiers on a module page,
-- where the same declaration may be inlined beside its own documentation
-- anchor.
stripIds :: Text -> Text
stripIds t = case T.breakOn " id=\"" t of
    (a, rest)
        | T.null rest -> a
        | otherwise ->
            let r = T.drop 5 rest
            in a <> stripIds (T.drop 1 (snd (T.breakOn "\"" r)))

-- | Redirect the links inside a slice.  Anchors in a source page are simple
-- and never nested, so this reads one at a time rather than parsing.
rewriteLinks :: Env -> Text -> Text
rewriteLinks env = go
  where
    go t = case T.breakOn "<a href=\"" t of
        (a, rest)
            | T.null rest -> a
            | otherwise ->
                let (href, r1)  = T.breakOn "\"" (T.drop 9 rest)
                    r2          = T.drop 1 (snd (T.breakOn ">" r1))
                    (inner, r3) = T.breakOn "</a>" r2
                in a <> link env href inner <> go (T.drop 4 r3)

-- | One rewritten link.
--
-- A locally bound name -- a lambda or @where@ binding -- has documentation
-- nowhere, so it loses its link and keeps its highlighting.  A name whose
-- module is documented becomes a link into that module's page, in the right
-- namespace: the source already distinguishes types from values by the class
-- on the span it wraps, and the answer is checked against the anchors the
-- target page really defines.  Anything else falls back to the source tree,
-- which is where the link pointed to begin with.
link :: Env -> Text -> Text -> Text
link env href inner
    | "#local-" `T.isPrefixOf` href = inner
    | "http" `T.isPrefixOf` href    = anchor href
    | otherwise = case M.lookup modName (envDoc env) of
        Nothing -> anchor ("src/" <> href)
        Just dp
            | T.null frag -> anchor (dpFile dp)
            | otherwise ->
                case resolve dp of
                    Just a  -> anchor (dpFile dp <> "#" <> a)
                    Nothing -> anchor ("src/" <> href)
  where
    (file, rest) = T.breakOn "#" href
    frag         = T.drop 1 rest
    modName      = T.dropEnd 5 file          -- ".html"
    name         = percentDecode frag

    -- A type and a constructor may share a name; the span class says which
    -- one this occurrence is.
    preferred = if "hs-type" `T.isInfixOf` inner then 't' else 'v'
    other     = if preferred == 't' then 'v' else 't'
    resolve dp = case M.lookup (preferred, name) (dpAnchors dp) of
        Just a  -> Just a
        Nothing -> M.lookup (other, name) (dpAnchors dp)

    anchor h = "<a href=\"" <> h <> "\">" <> inner <> "</a>"

-- * Rewriting a page

-- | Replace each declaration's @Source@ link with the declaration's source.
--
-- The @\<details\>@ goes after the signature's paragraph rather than inside
-- it: it is a block element, and a browser parsing one inside a @\<p\>@ closes
-- the paragraph early and takes the layout with it.
inlinePage :: Env -> Text -> (Text, Int)
inlinePage env = go
  where
    open = "<a href=\"src/"
    tag href = open <> href <> "\" class=\"link\">Source</a>"

    go t = case T.breakOn open t of
        (a, rest)
            | T.null rest -> (a, 0)
            | otherwise ->
                let (href, r1) = T.breakOn "\"" (T.drop (T.length open) rest)
                in case T.stripPrefix "\" class=\"link\">Source</a>" r1 of
                    Nothing -> prepend a open (go (T.drop (T.length open) rest))
                    Just r2 -> case inParagraph r2 >> sliceFor env href of
                        Nothing   -> prepend a (tag href) (go r2)
                        Just body ->
                            let (mid, r3) = T.breakOn "</p>" r2
                                rendered  = mid <> "</p>" <> details body
                            in prepend a rendered (succeed (go (T.drop 4 r3)))

    prepend a b (t, n) = (a <> b <> t, n)
    succeed (t, n)     = (t, n + 1)

    -- A declaration's link sits in a <p class="src">; an instance row's sits
    -- in a <td class="src">.  Which closing tag comes first tells them apart
    -- without tracking the enclosing element.
    inParagraph r = if endsParagraph r then Just () else Nothing
    endsParagraph r =
        let p  = T.breakOn "</p>" r
            td = T.breakOn "</td>" r
        in not (T.null (snd p)) && T.length (fst p) < T.length (fst td)

    details body =
        "<details class=\"src-inline\"><summary>Source</summary>\
        \<pre class=\"hs-src\">" <> body <> "</pre></details>"

-- * Remarks

-- | Fold a /remark/ and everything that continues it into one coloured box.
--
-- A remark is a paragraph written in a Haddock comment as @__Remark.__ ...@,
-- which Haddock renders as @\<p\>\<strong\>Remark.\<\/strong\> ...\<\/p\>@.  It
-- is where a comment records a fact about the surrounding project -- which
-- concrete module or asset relies on the construct just specified -- rather
-- than about the mathematics, so it is set apart from the specification
-- rather than woven into it.
--
-- By convention a remark is the last thing in its comment, so everything
-- that follows it belongs in the box too: every @\<p\>@ or @\<pre\>@
-- immediately adjacent (nothing but whitespace between) is folded in, one
-- block need not repeat the marker, and the box ends at the first tag that
-- is neither -- the comment's own closing @\<\/div\>@.
wrapRemarks :: Text -> Text
wrapRemarks = go
  where
    marker = "<p><strong>Remark.</strong>"

    go t = case T.breakOn marker t of
        (before, rest)
            | T.null rest -> before
            | otherwise ->
                let (box, after) = run rest
                in before <> "<div class=\"remark\">" <> box <> "</div>" <> go after

    -- @t@ starts at a block's opening tag, either @\<p\>@ or @\<pre\>@;
    -- consume that block and, if another @\<p\>@ or @\<pre\>@ follows with
    -- only whitespace before it, fold that in too.
    run t
        | "<pre>" `T.isPrefixOf` t = closeWith "</pre>" t
        | otherwise                = closeWith "</p>" t
      where
        closeWith closeTag t' =
            let (p, rest)     = T.breakOn closeTag t'
                block          = p <> closeTag
                afterBlock     = T.drop (T.length closeTag) rest
                (gap, more)    = T.span isSpace afterBlock
            in if "<p>" `T.isPrefixOf` more || "<pre>" `T.isPrefixOf` more
                 then let (restBox, after) = run more
                      in (block <> gap <> restBox, after)
                 else (block, afterBlock)

-- * Style

-- | Teach the module pages the highlighting the source pages already use, and
-- give the disclosure something to look like.  Appended to Haddock's own
-- stylesheet, which it rewrites on every run, so the marker only guards
-- against this program running twice between two builds.
installStyle :: FilePath -> IO ()
installStyle path = do
    css <- readUtf8 path
    unless (marker `T.isInfixOf` css) $ writeUtf8 path (css <> extra)
  where
    marker = "/* doc-inline */"
    extra = T.unlines
        [ ""
        , marker
        , "div.remark {"
        , "  margin: 1em 0; padding: 0.6em 1em; border-radius: 3px;"
        , "  background-color: #eef4fb; border-left: 3px solid #4a86c5;"
        , "}"
        , "div.remark > p { margin: 0.4em 0; }"
        , "div.remark > p:first-child { margin-top: 0; }"
        , "div.remark > p:last-child { margin-bottom: 0; }"
        , "div.remark strong:first-child { color: #2a5788; }"
        , "details.src-inline { margin: -0.6em 0 1.2em 2em; }"
        , "details.src-inline > summary {"
        , "  cursor: pointer; font-size: 0.9em; color: #6c757d;"
        , "  list-style-position: outside; width: max-content;"
        , "}"
        , "details.src-inline > summary:hover { color: #000; }"
        , "details.src-inline > pre.hs-src {"
        , "  background-color: #fdf6e3; color: #073642;"
        , "  border-left: 3px solid #eee8d5; border-radius: 0;"
        , "  margin: 0.5em 0 0 0; padding: 0.7em 1em; overflow-x: auto;"
        , "  font-size: 0.95em; line-height: 1.35;"
        , "}"
        , "pre.hs-src a:link, pre.hs-src a:visited {"
        , "  color: inherit; text-decoration: none;"
        , "  border-bottom: 1px solid #ddd6c1;"
        , "}"
        , "pre.hs-src a:hover { background-color: #eee8d5; }"
        , "pre.hs-src .hs-identifier { color: #073642; }"
        , "pre.hs-src .hs-identifier.hs-type { color: #5f5faf; }"
        , "pre.hs-src .hs-keyword { color: #af005f; }"
        , "pre.hs-src .hs-string, pre.hs-src .hs-char { color: #cb4b16; }"
        , "pre.hs-src .hs-number { color: #268bd2; }"
        , "pre.hs-src .hs-operator { color: #d33682; }"
        , "pre.hs-src .hs-glyph, pre.hs-src .hs-special { color: #dc322f; }"
        , "pre.hs-src .hs-comment { color: #8a8a8a; }"
        , "pre.hs-src .hs-pragma { color: #2aa198; }"
        , "pre.hs-src .hs-cpp { color: #859900; }"
        -- The inferred type of every binding rides along in the markup,
        -- hidden until the name is hovered.  Without these rules it would be
        -- printed inline and bury the code.
        , "pre.hs-src span.annot { position: relative; }"
        , "pre.hs-src span.annottext { display: none; }"
        , "pre.hs-src span.annot:hover { background-color: #ff0; }"
        , "pre.hs-src span.annot:hover span.annottext {"
        , "  display: block; position: absolute; left: 1em; top: 1.8em;"
        , "  z-index: 99; white-space: pre; background: #ffffaa; color: #073642;"
        , "  border: 1px solid #ffad33; border-radius: 5px; padding: 0.4em 0.8em;"
        , "  box-shadow: 3px 3px 5px rgba(0, 0, 0, 0.1);"
        , "}"
        ]

-- * Names as the two halves write them

-- | Undo Haddock's documentation-anchor escaping, which writes every character
-- that is not a letter or a digit as its decimal code between dashes:
-- @-60--43--62-@ is @\<+\>@.
unmangle :: Text -> Text
unmangle t = case T.uncons t of
    Nothing -> T.empty
    Just ('-', r)
        | (digits, r') <- T.span isDigit r
        , not (T.null digits)
        , Just ('-', r'') <- T.uncons r'
        -> T.cons (chr (readInt digits)) (unmangle r'')
    Just (c, r) -> T.cons c (unmangle r)

-- | Undo the percent-encoding the source pages use for the same names.
percentDecode :: Text -> Text
percentDecode t = case T.uncons t of
    Nothing -> T.empty
    Just ('%', r)
        | (hex, r') <- T.splitAt 2 r
        , T.length hex == 2
        , T.all isHexDigit hex
        -> T.cons (chr (T.foldl' (\a c -> a * 16 + digitToInt c) 0 hex))
                  (percentDecode r')
    Just (c, r) -> T.cons c (percentDecode r)

-- | The digits are Haddock's own, so a malformed one is a bug here rather
-- than a case to recover from; zero keeps the pass total.
readInt :: Text -> Int
readInt = T.foldl' (\a c -> a * 10 + digitToInt c) 0
