-- | __The grammar of the files that cross the boundary__: the line syntax the
-- priors file and the result file are written in, and nothing about what the
-- lines mean.
--
-- A file is a sequence of __directives__, one per line.  A directive is a
-- keyword followed by whitespace-separated fields.  That is the whole syntax:
-- no nesting, no indentation, no quoting and no escapes.
--
-- @
--   prior  class  Office-World-Inaccessible  LHigh   # a comment, to end of line
--   value  Office-World-Accessible  LMedium
-- @
--
-- == Why a format this plain
--
-- The file is __generated and diffed__, not written by hand, and its writer
-- may be a Java or Python program that holds a set of priors and nothing else.  A
-- grammar that is @lines@ and @words@ can be emitted by such a program in an
-- afternoon and parsed here without a parser library; this package depends on
-- @base@, @containers@ and @prettyprinter@, and the specification suite
-- carries its own harness so that it builds offline with @base@ alone.  A
-- format needing a parser combinator needs a dependency, on both sides of the
-- boundary.
--
-- == The lexical rules, in full
--
--   * A line is split on whitespace.  Runs of whitespace are one separator,
--     and leading whitespace is insignificant, so a writer may align columns
--     freely.
--   * A token beginning with @#@ begins a comment: it and every token after it
--     on that line are dropped.
--   * A line with no tokens left is not a directive.  Blank lines and
--     comment-only lines therefore vanish, and 'lexDocument' never reports
--     them.
--   * The first surviving token is the keyword; the rest are the fields, in
--     order.
--   * Line numbers are counted from 1 over the __original__ text, so a
--     'Defect' points at the line a reader can see.
--
-- == Identifiers carry no whitespace, and there is no escape
--
-- A field may not be empty, may not contain whitespace, and may not contain
-- @#@ anywhere.  'checkField' is the rule and 'renderDocument' enforces it:
-- a writer asked to emit an identifier that would need quoting __refuses and
-- names it__ rather than inventing a quoting convention that the other side of
-- the boundary would have to guess.
--
-- Spyderisk identifiers are URI local names, so this costs nothing today.  The
-- refusal is what stops it starting to cost something silently.
--
-- == This module names no Spyderisk layer
--
-- It knows about lines, tokens and defects.  What a keyword means is
-- "Spyderisk.Exchange.Priors" and "Spyderisk.Exchange.Result"; what a field
-- denotes is theirs too.  So the same grammar serves both formats without
-- being touched.
--
-- Checked in "Test.Spyderisk.ExchangeSpec".
module Spyderisk.Exchange.Syntax
  ( -- * Documents
    Directive(..)
  , Document
    -- * Reading
  , lexDocument
    -- * Writing
  , renderDocument
  , checkField
    -- * Section comments
  , Section(..)
  , section
    -- * Defects
  , Defect(..)
  , defect
  , renderDefect
  , renderDefects
    -- * Remarks
  , Remark(..)
  , remark
  , renderRemark
    -- * Reading a directive's fields
  , exactly
  , checkKeywords
  ) where

import Data.Char (isSpace)
import Data.List (isPrefixOf)

-- ---------------------------------------------------------------------------
-- Documents

-- | __One line of an exchange file__: its keyword, its fields in order, and
-- the line it was read from.
--
-- A directive built by a writer rather than read from a file carries line 0,
-- which 'renderDefect' prints as no line at all.
data Directive = Directive
  { dirKeyword :: String
    -- ^ The first token.  Never empty, and never begins with @#@.
  , dirFields  :: [String]
    -- ^ The remaining tokens, in order.
  , dirLine    :: Int
    -- ^ Where it came from, counting from 1; 0 if it was built rather than
    -- read.
  }
  deriving (Eq, Show)

-- | A whole file: its directives, in the order they appear.
--
-- __Blank lines, comments and column alignment are not represented__, because
-- nothing downstream may depend on them.  The document is what the file means;
-- 'renderDocument' decides afresh how to lay it out.
type Document = [Directive]

-- ---------------------------------------------------------------------------
-- Defects

-- | __Why a file does not denote what it claims to.__
--
-- Always located: a reader is told which line to look at and what was on it,
-- because a message that says only @unknown core kind@ is a message that
-- sends its reader searching.
data Defect = Defect
  { defLine :: Int
    -- ^ The line, counting from 1; 0 where there is none.
  , defText :: String
    -- ^ The line's text, as far as it was read; @\"\"@ where there is none.
  , defWhat :: String
    -- ^ What is wrong, in a sentence and without a trailing stop.
  }
  deriving (Eq, Show)

-- | A defect at a directive: the line it came from, and what is wrong with it.
defect :: Directive -> String -> Defect
defect d what = Defect (dirLine d) (renderDirective d) what

-- | A defect as one line of a report.
--
-- @
--   line 14: unknown core kind AssetTypeNodes
--     class  Office-World  AssetTypeNodes
-- @
renderDefect :: Defect -> String
renderDefect (Defect n txt what) =
  loc ++ what ++ (if null txt then "" else "\n  " ++ txt)
  where
    loc | n <= 0    = ""
        | otherwise = "line " ++ show n ++ ": "

-- | A report of every defect, worst-located first — which is to say in line
-- order, since a reader fixes a file from the top.
renderDefects :: [Defect] -> String
renderDefects = unlines . map renderDefect

-- ---------------------------------------------------------------------------
-- Remarks

-- | __Something a file says that has no effect.__
--
-- Not a defect: the file denotes a model, and this is the model it denotes.
-- But a line that is read and then ignored is a line whose writer believed
-- something untrue, and silence about it would be the real defect — the same
-- reasoning that gives 'Spyderisk.Infer.Warning' its constructors.
--
-- Separate from 'Defect' in the type, because a caller must not have to
-- inspect a message to decide whether it was handed a model.
data Remark = Remark
  { remLine :: Int
    -- ^ The line, counting from 1; 0 where there is none.
  , remWhat :: String
    -- ^ What is inert, and why.
  }
  deriving (Eq, Show)

-- | A remark with no line to point at.
remark :: String -> Remark
remark = Remark 0

-- | A remark as one line of a report.
renderRemark :: Remark -> String
renderRemark (Remark n what)
  | n <= 0    = what
  | otherwise = "line " ++ show n ++ ": " ++ what

-- ---------------------------------------------------------------------------
-- Reading

-- | __Split a file into directives.__
--
-- Total: a file whose every line is blank or a comment lexes to the empty
-- document.  The one defect this stage can report is a token with an
-- interior @#@, which would otherwise be silently truncated into a shorter
-- identifier — the single place where the absence of an escape mechanism
-- could do harm if it were not checked.
--
-- \(O(n)\) in the length of the text.
lexDocument :: String -> Either [Defect] Document
lexDocument src
  | null bad  = Right ds
  | otherwise = Left bad
  where
    numbered = zip [1 :: Int ..] (lines src)
    ds  = [ d | (n, l) <- numbered, Just d <- [lexLine n l] ]
    bad = concat [ hashes n l | (n, l) <- numbered ]

    hashes n l =
      [ Defect n l ("the identifier " ++ show w ++ " contains a '#', which \
                    \begins a comment; identifiers may not contain one, and \
                    \there is no escape")
      | w <- takeWhile (not . ("#" `isPrefixOf`)) (words l)
      , '#' `elem` w ]

lexLine :: Int -> String -> Maybe Directive
lexLine n l = case takeWhile (not . ("#" `isPrefixOf`)) (words l) of
  []       -> Nothing
  (k : fs) -> Just (Directive k fs n)

-- ---------------------------------------------------------------------------
-- Writing

-- | __Is this a field a file can carry?__  'Nothing' if it is; otherwise why
-- not.
--
-- The three rules of §/Identifiers carry no whitespace/: non-empty, no
-- whitespace, no @#@.
checkField :: String -> Maybe String
checkField s
  | null s            = Just "an empty identifier"
  | any isSpace s     = Just ("the identifier " ++ show s ++ " contains whitespace")
  | '#' `elem` s      = Just ("the identifier " ++ show s ++ " contains a '#'")
  | otherwise         = Nothing

-- | __A section of a written file__: a comment to introduce it, and the
-- directives under it.
--
-- Sections exist for the reader's eye only.  'lexDocument' discards the
-- comments, so a document that is written, read and written again comes back
-- byte for byte — which is the law 'Test.Spyderisk.ExchangeSpec' checks — and
-- no meaning may be attached to the grouping.
data Section = Section
  { secComment    :: [String]
    -- ^ Lines of commentary, each written with a leading @#@.
  , secDirectives :: Document
  }

-- | A section with a one-line comment.
section :: String -> Document -> Section
section c = Section [c]

-- | __Lay a document out as text__, or refuse, naming every field that cannot
-- be written.
--
-- The keyword is padded to a constant width and the fields are separated by
-- one space.  Per-column alignment is deliberately __not__ done: it would make
-- the width of every line a function of the longest identifier in the file, so
-- adding one long name would rewrite every line of the diff.
--
-- \(O(n)\) in the number of directives.
renderDocument :: [Section] -> Either [Defect] String
renderDocument secs
  | null bad  = Right (unlines (concatMap renderSection secs))
  | otherwise = Left bad
  where
    bad = [ Defect (dirLine d) (renderDirective d) why
          | s <- secs, d <- secDirectives s
          , f <- dirKeyword d : dirFields d
          , Just why <- [checkField f] ]

renderSection :: Section -> [String]
renderSection (Section cs ds) =
  [ "" ] ++ map ("# " ++) cs ++ map renderDirective ds

renderDirective :: Directive -> String
renderDirective (Directive k fs _) = unwords (pad k : fs)
  where pad s = s ++ replicate (max 0 (keywordWidth - length s)) ' '

-- | The column the fields of every directive start in.  Wide enough for the
-- longest keyword the two format readers define.
keywordWidth :: Int
keywordWidth = 10

-- ---------------------------------------------------------------------------
-- Reading a directive's fields

-- | __A directive's fields, if there are exactly this many.__
--
-- The arity of a keyword is part of the grammar, so a wrong count is a defect
-- and not something to be tolerated by ignoring the extra: a file with a
-- stray field is a file whose writer believed something this reader does not.
exactly :: Int -> Directive -> Either Defect [String]
exactly n d
  | length fs == n = Right fs
  | otherwise      = Left (defect d
      (dirKeyword d ++ " takes " ++ show n ++ " field" ++ plural n
        ++ ", but this line has " ++ show (length fs)))
  where
    fs = dirFields d
    plural 1 = ""
    plural _ = "s"

-- | __Every directive whose keyword is not one of these.__
--
-- __A whole-file check__, taking the vocabulary as an argument and called once
-- on the whole document: a reader that dealt with each directive as it met it
-- would have to carry the vocabulary in every branch, and could not say which
-- of several unknown keywords came first.
--
-- \(O(nk)\) for \(n\) directives and \(k\) keywords, both small.
checkKeywords :: [String] -> Document -> [Defect]
checkKeywords known doc =
  [ defect d ("unknown keyword " ++ show (dirKeyword d)
                ++ "; this format's are: " ++ unwords known)
  | d <- doc, dirKeyword d `notElem` known ]
