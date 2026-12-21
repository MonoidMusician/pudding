{- HLINT ignore "Use unless" -}
-- | This is the lexer/tokenizer for the surface syntax of Pudding. It is a bit
-- | unique, operating in two phases to gradually parse more structure, but
-- | this gives some predictability to the complicated lexical syntax, and
-- | makes the parser afterwards relatively straightforward.
-- |
-- | The first stage, basic lexing, takes care of basic lexical forms:
-- | whitespace and comments, name-likes and operator-likes and builtins,
-- | basically taking care of what you would use regular expressions for.
-- |
-- | The next stage, which I call tokenizing, assembles these lexemes into bits
-- | that the parser cares about. No longer what looks like a name, but what
-- | actually acts like a name for the surface language, and so on.
-- | Rather uniquely, this step also handles parenthesization/bracketing.
-- | This is important for operators that include bracketing, and is just
-- | generally convenient/aesthetic to avoid e.g. tokens for `(` and `@(` but
-- | only one for `)`. The other nice thing is that whitespace disappears
-- | after this stage.
-- |
-- | Eventually it will be indentation-sensitive, but that needs more research.
{- HLINT ignore "Redundant pure" -}
module Pudding.Surface.Lexer
  ( module Pudding.Surface.Lexer
  , module Pudding.Types.Base
  , module Pudding.Types.Structure
  ) where

import Prelude hiding (lex)
import Control.Applicative (many, (<|>), empty, asum, Alternative (some))
import Data.Foldable (fold, traverse_)
import Data.Functor (void, (<&>))
import Data.Function ((&))
import Data.List (unsnoc)
import qualified Data.Text as T
import Data.Text (Text)
import Pudding.Types.Base (VariableDB(..), Plicit(..))
import qualified Text.Parsec as P
import qualified Data.Set as Set
import GHC.Unicode (isAlpha, isAlphaNum, generalCategory, GeneralCategory (..))
import qualified Data.Text.IO.Utf8 as TIO
import GHC.Generics (Generic)
import Control.DeepSeq (NFData, rnf)
import Control.Monad.Identity (Identity (runIdentity))
import Witherable (Filterable(catMaybes))
import qualified Data.List as List
import qualified Prettyprinter as Doc
import Data.List.NonEmpty (NonEmpty(..), some1, toList)
import Data.Semigroup.Foldable (intercalateMap1)
import qualified Data.Aeson as AE
import Pudding.Types.Parser (SourceSpan (SourceSpan, spanEnd))
import Control.Monad (join)
import Data.Bifunctor (Bifunctor(first))
import Pudding.Types.Structure (InterList(..), InterList1(..), Surround(..), un1InterList)
import Data.Builder (Builds(build, built))
import Data.Text.Internal.StrictBuilder (StrictTextBuilder(StrictTextBuilder))

instance NFData P.SourcePos where
  rnf a = seq a ()

demo :: IO ()
demo = do
  line <- TIO.getLine
  let lexed = runIdentity (P.runPT (lex <* P.eof) WHITESPACE "<input>" line)
  case lexed of
    Left err -> TIO.putStrLn $ T.pack $ show err
    Right r -> do
      TIO.putStrLn $ T.pack $ show r
      let tokenized = runIdentity (P.runPT (tokenize <* P.eof) Nothing "<input>" r)
      case tokenized of
        Left err -> TIO.putStrLn $ T.pack $ show err
        Right ts -> do
          TIO.putStrLn $ T.pack $ show ts
  demo

infixr 3 /|\
(/|\) :: Applicative m => m x -> m y -> m (x, y)
(/|\) = liftA2 (,)

parseInterList1 :: Tokenizer x -> Tokenizer y -> Tokenizer (InterList1 x y)
parseInterList1 x y = construct <$> x <*> some1 (y /|\ x)
  where
  construct hd ((sep, mid) :| tl) = InterCons1 hd sep case tl of
    [] -> InterEnd mid
    keep : going -> un1InterList $ construct mid (keep :| going)




simpleParse :: Tokenizer t -> Text -> Either Text t
simpleParse parser input = do
  lexed <- first (T.pack . show) $ runIdentity $
    P.runPT (many lex1 <* P.eof) WHITESPACE "<simple>" input
  result   <- first (T.pack . show) $ runIdentity $
    P.runPT (parser <* P.eof) Nothing "<simple>" lexed
  pure result

parse :: Tokenizer t -> P.SourceName -> Text -> Either Text ([LEXED], Either Text t)
parse parser filename input = do
  lexed <- first (T.pack . show) $ runIdentity $
    P.runPT (many lex1 <* P.eof) WHITESPACE filename input
  pure $ (lexed,) <$> first (T.pack . show) $ runIdentity $
    P.runPT (parser <* P.eof) Nothing filename lexed


-- Parsing the surface syntax is ... pretty complicated. I wanted nice pretty
-- syntax.
--
-- So there will be four(?) phases:
-- - Lexical categorization, where the very basic lexemes are recognized: names,
--   operators, and symbols that could be builtins.
-- - Tokenizing, where these are grouped into tokens that the parser actually
--   cares about. Things that are actually treated as names and operators
--   in the source.
-- - LR parsing, that assembles the overall structure.
-- - Sentence parsing, that resolves user-defined mixfix operators and so on.


--------------------------------------------------------------------------------
-- Data types and basics for lexing
--------------------------------------------------------------------------------

-- This is a basic parsec parser, from text to basic lexemes.
-- TODO: add better source spans and handle indentation, eventually.
-- (megaparsec?)
type Lexer = P.ParsecT Text LEX Identity

-- | Individual reserved characters: not allowed in any operators. That is,
-- | they are always filtered out of operators.
reserved :: Set.Set Char
reserved = Set.fromList
  [ ',' -- comma is used to separate lots of syntax
  , '\'', '"', '`' -- important for strings, comments, modules
  , '§' -- dedicated to modules
  , '·', ':' -- these are really really special separators
  , '(', ')' -- parens and braces are always reserved
  , '{', '}' -- (not brackets ... i think those will technically be resolved as user operators)
  ]

-- | Semi-reserved characters that we need to distinguish after lexing
-- | but may get coalesced back into user operators/names
semiReserved :: Set.Set Char
semiReserved = Set.fromList
  [ '_'
  , '[', ']'
  ] <> reserved

-- | These are grabbed from the operator (or name) that they would match.
builtins :: [String]
builtins = List.nub $
  [ "@", "@^", "@_"
  , ":", "::"
  , ".", ";"
  , "|", "&"
  , ":=", "=:"
  , "?=", "=?", "??"
  , "\\", "λ", "Π", "Σ", "\\*", "\\+", "∀"
  ] <> (syntaxTable <&> \(_, b, _) -> T.unpack b)

-- | A lexeme from lexing, with its source position and lexeme data.
data LEXED = LEXED !SourceSpan !LEX
  deriving (Eq, Ord, Generic, NFData, AE.ToJSON, AE.FromJSON)
instance Show LEXED where
  show (LEXED _ l) = show l

-- | The types of comments: a line comment, and area comment, and a code comment.
data Comment
  = LineC !Text
  | AreaC !Text
  | CodeC ![LEXED]
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)

-- | A piece of syntax with comments, before and after if applicable.
data Commented t = Commented ![Comment] !t ![Comment]
  deriving (Eq, Ord, Generic, NFData, Functor, Foldable, Traversable, AE.ToJSON, AE.FromJSON)

-- TODO
-- I really think there should be some kind of hashconsed Name structure that
-- stores interned text, integers, and lists of names ... something like that
data Qualified t = Qualified ![Text] !t

-- | Basic lexeme data, as recognized during lexing.
data LEX
  = WHITESPACE
  | COMMENT !Comment
  | BUILTIN !Text -- As enumerated in `builtins` and `reserved`/`semiReserved`
  | NAME !Text -- Roughly a recognizeable “word”: letters, combining marks, ...
  | OP !Text -- The operator syntax, including all the symbols
  | MOD !Text -- A module is a name followed by an apostrophe
  | NUM !Text -- Number
  | STR !Text -- String (raw contents, not processed)
  | UNKNOWN !Char
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)


--------------------------------------------------------------------------------
-- Some parser helpers
--------------------------------------------------------------------------------


-- | Run the parser. If it succeeds, revert to the state from before running it,
-- | and return the source position it ended at plus an action to resume from
-- | where it left off with the parsed result. Used to implement `longestOf`.
revertWithPos ::
  forall s u m a.
    Monad m =>
  P.ParsecT s u m a ->
  P.ParsecT s u m (P.SourcePos, P.ParsecT s u m a)
revertWithPos parser = do
  saved <- P.getParserState
  r <- parser
  p2 <- P.getPosition
  resumption <- P.getParserState
  _ <- P.setParserState saved
  pure (p2, r <$ P.setParserState resumption)

-- | Try several parsers and return the result of the one that parsed the most.
longestOf ::
  forall s u m a.
    Monad m =>
  [P.ParsecT s u m a] ->
  P.ParsecT s u m a
longestOf = go Nothing
  where
  go :: Maybe (P.SourcePos, P.ParsecT s u m a) -> [P.ParsecT s u m a] -> P.ParsecT s u m a
  go (Just (_, resultAndResume)) [] = resultAndResume
  go Nothing [] = empty -- throwError (userError "No token matched")
  go running (parser : more) = asum
    [ P.try do
        newResult <- revertWithPos parser
        let
          newRunning = Just case (running, newResult) of
            (Just (oldLen, r), (newLen, _)) | oldLen >= newLen ->
              (oldLen, r)
            (_, r) -> r
        go newRunning more
    , go running more
    ]

-- | During lexing, run a parser and return the text that it matched.
sourceOf :: Lexer a -> Lexer Text
sourceOf parser = do
  i1 <- P.getInput
  _r <- parser
  i2 <- P.getInput
  pure $ T.take (T.length i1 - T.length i2) i1


--------------------------------------------------------------------------------
-- Actual stuff for the lexing pass
--------------------------------------------------------------------------------


-- | Parse something that looks like a name.
nameLike :: Lexer Text
nameLike = sourceOf do
  _ <- P.satisfy isAlpha
  _ <- many $ P.satisfy \c -> isAlphaNum c ||
    -- Need to double check, but I think this covers combining diacritics
    -- and stuff like that.
    generalCategory c `elem` [NonSpacingMark, SpacingCombiningMark, EnclosingMark]
  pure ()

-- | Parse something that looks like an operator.
opLike :: Lexer Text
opLike = sourceOf $ some do
  -- TODO: v@[+5]+2 ???
  -- P.notFollowedBy do
  --   P.anyChar
  --   _ <- numSign
  --   P.digit
  P.satisfy \c -> (&& not (Set.member c semiReserved)) $
    generalCategory c `elem`
    -- All the punctuation categories
    -- (Open and Close are not treated specially)
    -- (But open and close brackets may be... to be seen.)
    [ ConnectorPunctuation
    , DashPunctuation
    , OpenPunctuation
    , ClosePunctuation
    , OtherPunctuation
    -- Quotes
    , InitialQuote
    , FinalQuote
    -- All the symbols
    , MathSymbol
    , CurrencySymbol
    , ModifierSymbol
    , OtherSymbol
    ]

-- | Parse something that looks like a number: a sign, a base prefix, underscores
-- | as grouping, period as a decimal point, and an exponential suffix that is
-- | appropriate for the base.
numLike :: Lexer Text
numLike = sourceOf do
  P.optional do
    -- Parse `3+5` as `3 + 5`
    P.getState >>= \case
      NAME _ -> empty
      OP _ -> empty
      NUM _ -> empty
      BUILTIN ")" -> empty
      BUILTIN "}" -> empty
      _ -> pure ()
    numSign
  asum $ numFormats <&> \(pre, chars, suf) -> do
    _ <- P.try $ P.string pre
    _ <- P.sepBy1 (P.many1 chars) (void (P.char '_'))
    P.optional $ P.char '.' <* P.sepBy1 (P.many1 chars) (void (P.char '_'))
    P.optional suf

-- | Number signs that we will consider prefixes to a number.
numSign :: Lexer Char
numSign = P.char '+' <|> P.char '-' <|>
  P.char '±' <|> P.char '∓' <|> P.char '−' -- minus sign U+2212
    -- superscripts?

-- | Number formats: decimal, hexadecimal, octal, and binary.
numFormats :: [(String, Lexer (), Lexer ())]
numFormats =
  [ ("0x", void P.hexDigit, suffix "pP" P.digit)
  , ("0o", void P.octDigit, suffix "pP" P.digit)
  , ("0b", void (P.char '0' <|> P.char '1'), suffix "pP" P.digit)
  , ("", void P.digit, suffix "eE" P.digit)
  ]
  where
  suffix chars dig =
    void $ P.oneOf chars <* P.many1 dig

-- | Turn a text stream into a stream of lexed tokens.
lex :: Lexer [LEXED]
lex = do
  before <- (`LEXED` WHITESPACE) . join SourceSpan <$> P.getPosition
  inner <- many lex1
  after <- (`LEXED` WHITESPACE) . join SourceSpan <$> P.getPosition
  pure $ [before] <> inner <> [after]

lexWrapper :: Lexer LEX -> Lexer LEXED
lexWrapper inner = do
  p1 <- P.getPosition
  t <- inner
  P.setState t
  p2 <- P.getPosition
  pure $ LEXED (SourceSpan p1 p2) t

lex1 :: Lexer LEXED
lex1 = lexWrapper $ asum
  -- These options take priority
  [ asum
    [ WHITESPACE <$ some P.space
    -- Single line comments
    , ((P.try (P.string "''") <* some P.space) <|> P.try (P.string "#!")) *> do
        COMMENT . LineC . T.pack <$> P.manyTill P.anyChar (void (P.char '\n') <|> P.eof)
    -- Multi line comments (plain nesting)
    , P.try (P.string "/'") *> do
        COMMENT . AreaC . T.pack <$> P.manyTill P.anyChar (P.try (P.string "'/"))
    -- Multi line comments (tokenized nesting)
    , P.try (P.string "/`") *> (COMMENT . CodeC <$> lex) <* P.try (P.string "`/")
    -- P.try (P.string "'\"'")
    -- Plain strings: returns the literal source
    , P.char '"' *> do
        STR . T.dropEnd 1 <$> sourceOf do
          P.manyTill
            -- This just selects one character of a backslash escape, because
            -- that handles escaping a quote and escaping a backslash
            ((P.char '\\' *> P.anyChar) <|> P.anyChar)
            (P.char '"')
    ]
  -- These options are lexed based on the longest available
  , longestOf
    -- A builtin, from `builtins`/`reserved`/`semiReserved`
    [ BUILTIN <$> longestOf (builtins <&> \s -> T.pack s <$ P.string s)
    , BUILTIN <$> asum (Set.toList semiReserved <&> \c -> T.singleton c <$ P.char c)
    -- Parse something that looks like a name:
    --   if it ends in an apostrophe, it becomes a module name
    --   (but it cannot end in two apostrophes, cuz that looks like a comment)
    , nameLike >>= \name ->
        -- Uhm module names are not *that* special,
        -- there is this trickiness about making sure we don't swallow comments here ...
        -- but I think since almost every Token ends up being qualified, it will be
        -- nice to have them handled up front!
        MOD name <$ ((P.char '\'' <* P.notFollowedBy (P.char '\'')) <|> P.char '§')
          <|> pure (NAME name)
    -- An operator
    , OP <$> opLike
    -- A number
    , NUM <$> P.try numLike
    ]
  -- Finally, a fallback
  , UNKNOWN <$> P.anyChar
  ]

--------------------------------------------------------------------------------
-- Now onto tokenizing
--------------------------------------------------------------------------------


-- | Relexing takes lexemes from lexing and turns them into tokens.
-- | Whitespace+comments and handled specially: whitespace may be consumed but
-- | state is set so it can act again, as an assertion. Comments may be consumed
-- | or left for someone else to consume.
type Tokenizer = P.ParsecT [LEXED] (Maybe [Comment]) Identity


-- | A lexed token, with its position and token data.
-- TODO: source spans and indentation
data Token = Token !SourceSpan !Tok
  deriving (Eq, Ord, Generic, NFData, AE.ToJSON, AE.FromJSON)

instance Show Token where show (Token _ t) = show t

-- | Tokens are divided into content words (containing data about what the user
-- | wrote), and functional words that shape the core syntax (commas and the like).
data Tok
  -- Content words, with data
  = Content !Content
  -- Functional words
  | Syntax !Syntax
  -- Comments
  | Comment !Comment
  deriving (Eq, Ord, Generic, NFData, AE.ToJSON, AE.FromJSON)

instance Show Tok where
  show (Content c) = show c
  show (Syntax s) = show s
  show (Comment c) = show c

type VariableName = (Maybe NameForm, VariableDB)

-- | Content words include names, operators, numbers, and so on. Names and
-- | operators are tricky because operators can be turned into names and names
-- | can serve as distfix operators, hence the need for pre-lexing. Also because
-- | some characters (especially the poor colon) are overloaded so much. In
-- | pursuit of an ASCII-amenable source code for a dependently typed language
-- | with custom user operators. Ahem.
data Content
  -- | A variable name, including (un)qualified names and names with a de Bruijn
  -- | index `x@^0` for index `0` of variable `x` (innermost/most recently bound,
  -- | i.e. always equal to `x`), and de Bruijn level `x@_0` for level `0` of
  -- | variable `x` (outermost/first bound)
  = VariableName !(Maybe NameForm) !VariableDB
  -- | A bare module name
  | ModuleName ![Text]
  -- | An operator, for the purposes of the syntax
  | QualifiedOp !OpForm
  -- | A command `@data`, `@module`, `@Builtin'thingy`, etc.
  | Command ![Text] !Text
  -- | Just a numeric literal
  | Number !Text
  -- | A string, lexed into its literal and template components
  | String ![Either Text [Token]]
  -- | Universe
  | Univ
  -- | A field `(expr).fieldName`
  | Field !Text
  -- | An index `(expr).0`
  | Index !Text
  -- | A symbol `(.symbolName)` (hmm maybe having the parentheses isn't a bad idea)
  | Symbol !Text
  -- | An dimension `(.1)` i guess?
  | Dimension !Text
  -- | A stage literal `@0`
  | Stage !Text
  -- | An attribute annotation `@(derive stuff ...)`, `@(Qualified'attribute data ...)`
  | Attribute ![Text] !Text ![Token]
  -- | An implicit argument `@{Int}`, `@{T := Int}`
  | Implicits ![Token]
  -- | An operator section, like `(: 2 + _ :)`
  | Section ![Token]
  -- | A splice or quote, `$s[ ... ]` and `$q[ ... ]`
  | Splote ![Text] !Text ![Token]
  -- | Bracketed operator, like `Module'+[ ... ]+` for `Module'(+[:]+)`
  -- | (the bracket *is not* included in the texts, but should be included
  -- | in the Name later). Note that some operators like `,` may be parsed
  -- | as user operators inside brackets
  | Bracketed ![Text] !(InterList1 Text [Token])

  | Parens ![Token]
  | Braces ![Token]
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)
-- | Functional syntax, like separators, parentheses, assignment, and so on.
data Syntax
  = SComma -- ,
  | SDisj -- |
  | SConj -- &
  | SAscribe -- :
  | SAssignL -- :=
  | SAssignR -- =:
  | SInspect -- ??
  | SMatchL -- ?=
  | SMatchR -- =?
  | SPeriod -- .
  | SPlaceholder -- _

  | SLambda
  | SPi
  | SSigma
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)
-- | Forms of names.
data NameForm
  -- | Just a plain name: `Quali'fied'name`, `thingy`
  = PlainName ![Text] !Text
  -- | Operators and names may be smushed together into a name with the use
  -- | of underscore or interpunct. (To be decided on interpunct, it may
  -- | conflict with other syntax where interpunct stands for colon...)
  -- | This will be nice for theorem names and so on.
  -- |
  -- | I want to keep good ol' ASCII hyphen-minus for minus, so you do not need
  -- | Unicode to do arithmetic (and so spaces are not required. is the whole
  -- | point of this elaborate dance with names and operators).
  -- | Hehehe, you are not the first to suggest `&nbsp;`!
  -- |
  -- | Examples: `Quali§fied§+_commutative`, `Q'f'commutate·+`
  | CompoundName ![Text] !(NonEmpty Text)
  -- | Like Haskell, it is nice to refer to operators in positions where a name
  -- | is expected. Each operand is represented with a interpunct or colon.
  -- |
  -- | `(+)` short for `(:+:)`, `(:Vector'@[:])`, `(:+[:]+:)`
  | OperatorName  ![Text] !(Maybe Text) ![Text] !(Maybe Text)
  -- | `(if:then:else:)`, `Control'(:if:else:)`,
  | DistfixPhrase ![Text] !(Maybe Text) ![Text] !(Maybe Text)
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)
-- | Forms of operators.
data OpForm
  -- | Just a plain operator, `+` or `<>` or `!` or so on.
  = PlainOp ![Text] !Text
  -- | Distfix prefix: `if:`, `Control'if:`.
  | DistPrefix ![Text] !Text
  -- | Distfix infix: `:then:`, `:else:`, `:Control'if:`.
  | DistInfix ![Text] !Text
  -- | Distfix postfix: `:done`, `:Control'done`.
  | DistPostfix ![Text] !Text
  -- | Bracketed phrase (just the operator sections, not the bundled operands).
  -- | This is not returned by the parser, but is mapped out of `SBracketed`
  -- | nodes during operator parsing.
  | BracketOp ![Text] !(NonEmpty Text)
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)


prettyMod :: [Text] -> Doc.Doc ann
prettyMod = foldMap \mname ->
  Doc.pretty mname <> "'"

namePhrase :: (Maybe Text, [Text], Maybe Text) -> Text
namePhrase (Just pre, [], Nothing) = pre <> ":"
namePhrase (Nothing, [], Just post) = ":" <> post
namePhrase (Just pre, [], Just post) = pre <> ":" <> post
namePhrase (pre, inf, post) = T.intercalate ":"
  [ fold pre
  , T.intercalate ":" inf
  , fold post
  ]

instance Doc.Pretty NameForm where
  pretty = \case
    PlainName qual name -> prettyMod qual <> Doc.pretty name
    CompoundName qual name -> prettyMod qual <> intercalateMap1 (Doc.pretty ("." :: String)) Doc.pretty name
    -- OperatorName qual Nothing [inf] Nothing -> prettyMod qual <> fold
    --   [ "("
    --   , Doc.pretty inf
    --   , ")"
    --   ]
    OperatorName qual pre inf post -> prettyMod qual <> fold
      [ "("
      , Doc.pretty $ namePhrase (pre, inf, post)
      , ")"
      ]
    DistfixPhrase qual pre inf post -> prettyMod qual <> fold
      [ "("
      , Doc.pretty $ namePhrase (pre, inf, post)
      , ")"
      ]
instance Doc.Pretty OpForm where
  pretty = \case
    PlainOp qual name -> prettyMod qual <> Doc.pretty name
    DistPrefix qual name -> prettyMod qual <> Doc.pretty name <> ":"
    DistInfix qual name -> prettyMod qual <> ":" <> Doc.pretty name <> ":"
    DistPostfix qual name -> prettyMod qual <> ":" <> Doc.pretty name

-- | Match a lexeme and reset the cached whitespace/comment state.
lexeme :: forall r. (LEX -> Maybe r) -> Tokenizer r
lexeme f = P.setState Nothing *> P.tokenPrim show (\_ (LEXED pos _) _ -> spanEnd pos)
  \(LEXED _ lexed) -> f lexed

-- | Match a specific value from a parser.
is :: forall t. Eq t => t -> Tokenizer t -> Tokenizer ()
is t p = P.try $ p >>= \r ->
  if r == t then pure () else empty


-- | Required whitespace, returns comments that may have occurred and clears
-- | them (so the next `comments` returns `mempty`).
comments1 :: Tokenizer [Comment]
comments1 = P.try $ asum
  [ P.getState >>= maybe empty pure
  , catMaybes <$> some do
      Nothing <$ pWHITESPACE <|> Just <$> pCOMMENT
  ] <* P.setState (Just mempty)

-- | Optional whitespace.
comments :: Tokenizer [Comment]
comments = comments1 <|> mempty

-- | Required whitespace. Leaves comments in state for the next `comments`.
-- | (They may never be read, that is okay.)
spaces1 :: Tokenizer ()
spaces1 = P.try $ asum
  [ P.getState >>= maybe empty (pure . const ())
  , do
      savedComments <- catMaybes <$> some do
        Nothing <$ pWHITESPACE <|> Just <$> pCOMMENT
      void $ P.setState (Just savedComments)
  ]

-- | Required whitespace on both sides of the given parser.
spaced :: Tokenizer t -> Tokenizer t
spaced p = spaces1 *> p <* spaces1

-- | Optional whitespace.
spaces :: Tokenizer Bool
spaces = True <$ spaces1 <|> pure False

-- | Assert there is no whitespace, no comments.
-- | TODO: maybe multiline comments can be used?
nospace :: Tokenizer ()
nospace = P.notFollowedBy spaces1


pWHITESPACE :: Tokenizer ()
pWHITESPACE = lexeme \case
  WHITESPACE -> pure ()
  _ -> empty
pCOMMENT :: Tokenizer Comment
pCOMMENT = lexeme \case
  COMMENT v -> pure v
  _ -> empty
pBUILTIN :: Tokenizer Text
pBUILTIN = lexeme \case
  BUILTIN v -> pure v
  _ -> empty
-- Consolidate underscores into a name
pNAME :: Tokenizer Text
pNAME = do
  pre <- many $ "_" <$ pB "_"
  body <- lexeme \case
    NAME v -> pure v
    _ -> empty
  pure $ build @StrictTextBuilder $ foldMap built pre <> built body
-- Incorporate direct brackets, like `-[+]-`
pOP :: Tokenizer Text
pOP = fmap (build @StrictTextBuilder) $ P.try $ asum
  [ fold
    [ lexeme \case
      OP v -> pure $ built v
      _ -> empty
    , P.try (brOP <> (fmap built pOP <|> mempty)) <|> mempty
    ]
  , brOP <> (fmap built pOP <|> mempty)
  ]
  where
  -- operand wrapped in brackets
  brOP = fmap built (bB "[") <> fmap built pOP <> fmap built (bB "]")
pMOD :: Tokenizer Text
pMOD = lexeme \case
  MOD v -> pure v
  _ -> empty
pNUM :: Tokenizer Text
pNUM = lexeme \case
  NUM v -> pure v
  _ -> empty
pSTR :: Tokenizer Text
pSTR = lexeme \case
  STR v -> pure v
  _ -> empty
pUNKNOWN :: Tokenizer Char
pUNKNOWN = lexeme \case
  UNKNOWN v -> pure v
  _ -> empty


-- | Match a specific builtin.
pB :: Text -> Tokenizer ()
pB t = pBUILTIN & is t

-- | Match a sequence of builtins.
pBs :: [Text] -> Tokenizer ()
pBs = P.try . traverse_ pB

-- | Match a specific builtin and return its text for convenience.
bB :: Text -> Tokenizer Text
bB t = t <$ pB t

parens :: forall t. Tokenizer t -> Tokenizer t
parens inner = pB "(" *> spaces *> inner <* spaces <* pB ")"

braces :: forall t. Tokenizer t -> Tokenizer t
braces inner = pB "{" *> spaces *> inner <* spaces <* pB "}"

qualifier :: Tokenizer [Text]
qualifier = many pMOD


-- Table of operators/syntax to recognize. Note that
-- `SPlaceholder` is deliberately omitted.
syntaxTable :: [(Syntax, Text, Tokenizer () -> Tokenizer ())]
syntaxTable =
  [ (SComma, ",", id)
  , (SDisj, "|", id)
  , (SConj, "&", id)
  , (SAscribe, ":", P.try . spaced)
  , (SAssignL, ":=", id)
  , (SAssignR, "=:", id)
  , (SInspect, "??", id)
  , (SMatchL, "?=", id)
  , (SMatchR, "=?", id)
  , (SLambda, "λ", id)
  , (SLambda, "\\", id)
  , (SPi, "Π", id)
  , (SPi, "∀", id)
  , (SSigma, "Σ", id)
  , (SPi, "\\*", id)
  , (SSigma, "\\+", id)
  , (SPeriod, ".", P.try . (<* spaces1))
  ]




-- | Transform the lexed stream to proper tokens.
tokenize :: Tokenizer [Token]
tokenize = spaces *> many (tokenize1 <* spaces)

tokenizeWrapper :: Tokenizer Tok -> Tokenizer Token
tokenizeWrapper inner = do
  p1 <- P.getPosition
  t <- inner
  p2 <- P.getPosition
  pure $ Token (SourceSpan p1 p2) t

-- And that is where it is at, currently!
tokenize1 :: Tokenizer Token
tokenize1 = tokenizeWrapper $ asum
  -- All the bits and bobs of syntax that stand on their own
  [ Syntax <$> asum do
      -- e.g. `SAssignL` recognizes `BUILTIN ":="`
      syntaxTable <&> \(r, s, w) -> r <$ w (pB s)
  -- The main tokens we recognize
  , Content <$> longestOf
    -- A number
    [ Number <$> pNUM
    , Univ <$ do pNAME & is "Type"
    -- Splice/quote
    , Splote <$> (is "$" pOP *> qualifier) <*> pNAME <*>
        (pB "[" *> tokenize <* pB "]")
    -- Bracketed operators
    , reBracketed <$> qualifier <*> parseInterList1
        (pOP <|> mempty)
        (bB "[" /|\ tokenize /|\ bB "]")
    -- Variable names, qualified or with index/level (but not both)
    , uncurry VariableName <$> anyVariableName
    -- Plain operators and distfix operators
    , QualifiedOp <$> anyOperator
    -- A module name on its own, `Control'Monad'`
    , ModuleName <$> some pMOD
    -- An attribute
    , do
        let inner = Attribute <$> qualifier <*> pNAME <*> tokenize
        pB "@" *> pB "(" *> spaces *> inner <* spaces <* pB ")"
    -- An implicit argument
    , Implicits <$> do
        pB "@" *> pB "{" *> spaces *> tokenize <* spaces <* pB "}"
    -- Field/index access
    , nospace *> pB "." *> do
        Field <$> pNAME <|> Index <$> pNUM
    -- A symbol/dimension
    , parens do
        nospace *> pB "."
        Symbol <$> pNAME <|> Dimension <$> pNUM
    -- A stage literal
    , Stage <$> do nospace *> pB "@" *> pNUM
    -- A command
    , Command <$> (pB "@" *> qualifier) <*> pNAME
    ]
  , asum
    [ Syntax SPlaceholder <$ pB "_" -- FIXME: re-disallow +_+
    , pBs ["{", ":"] *> (Content . Section <$> tokenize) <* pBs [":", "}"]
    , Content . Parens <$> parens tokenize
    , Content . Braces <$> braces tokenize
    ]
  ]
  where
  reBracketed :: [Text] -> InterList1 Text (Text, ([Token], Text)) -> Content
  reBracketed qual = Bracketed qual . spread

  -- Spread the bracketing x and y to their neighbors
  spread :: InterList1 Text (Text, ([Token], Text)) -> InterList1 Text [Token]
  spread (InterCons1 pre (x, (d, y)) more) =
    let
      rest = case more of
        InterEnd mid0 -> InterEnd (y <> mid0)
        InterCons mid0 hd tl -> un1InterList $ spread (InterCons1 (y <> mid0) hd tl)
    in InterCons1 (pre <> x) d rest

parseVariable :: Text -> Either Text (Maybe NameForm, VariableDB)
parseVariable = simpleParse anyVariableName

anyVariableName :: Tokenizer (Maybe NameForm, VariableDB)
anyVariableName = asum
  -- A variable, including a bare name and `x@^0`/`x@_0` index/level notation
  [ (,) . Just
      <$> anyNameForm []
      <*> asum
        [ DBIndex . read . T.unpack <$> (pB "@^" *> pNUM)
        , DBLevel . read . T.unpack <$> (pB "@_" *> pNUM)
        , pure PlainVar
        ]
  -- A strictly qualified name, `Module'Path'To'identifier`
  , (,) . Just <$> (qualifier >>= anyNameForm) <*> pure PlainVar
  -- An anonymous variable index or level
  , (,) Nothing <$> asum
      [ DBIndex . read . T.unpack <$> (pB "@^" *> pNUM)
      , DBLevel . read . T.unpack <$> (pB "@_" *> pNUM)
      ]
  ]

parseOperator :: Text -> Either Text OpForm
parseOperator = simpleParse anyOperator

anyOperator :: Tokenizer OpForm
anyOperator = longestOf
  [ PlainOp <$> qualifier <*> pOP
  , DistPrefix  <$>                       qualifier  <*> (pNAME <* pB ":" <* spaces1)
  , DistInfix   <$> (spaces1 *> pB ":" *> qualifier) <*> (pNAME <* pB ":" <* spaces1)
  , DistPostfix <$> (spaces1 *> pB ":" *> qualifier) <*> pNAME
  , DistPrefix  <$>                       qualifier  <*> (pNAME <* pB "·" <* spaces1)
  , DistInfix   <$> (spaces1 *> pB "·" *> qualifier) <*> (pNAME <* pB "·" <* spaces1)
  , DistPostfix <$> (spaces1 *> pB "·" *> qualifier) <*> pNAME
  -- TODO: smart errors
  ]

parseNameForm :: Text -> Either Text NameForm
parseNameForm = simpleParse do
  (qualifier <|> pure []) >>= anyNameForm

anyNameForm :: [Text] -> Tokenizer NameForm
anyNameForm qual = longestOf
  -- Plain names (single identifiers)
  [ PlainName qual <$> pNAME
  -- Compound names
  , CompoundName qual <$> compoundName
  , parens $ asum
    let sep = pB ":" <|> pB "·" in
    -- FIXME: weird edge case with `(?[:]:)` vs `(?[:]?:)`
    let brsep = Just ("[", "]") <$ P.try (pB "[" *> sep <* pB "]") in
    -- Mixfix operator names
    [ P.try $ phrase sep pOP   brsep True  $ OperatorName qual
    -- Distfix phrases
    , P.try $ phrase sep pNAME empty False $ DistfixPhrase qual
    ]
  ]
  where
  phrase :: forall t r. Semigroup t =>
    Tokenizer () -> Tokenizer t -> Tokenizer (Maybe (t, t)) -> Bool ->
    (Maybe t -> [t] -> Maybe t -> r) -> Tokenizer r
  phrase sep item biitem singletonAllowed ast = do
    (hasPre, pre) <- (False, Nothing) <$ sep <|> (True,) <$> biitem <|> pure (True, Nothing)
    let
      items :: Tokenizer (Bool, [t])
      items = do
        it <- item
        asum
          [ do
              (hasPost, post) <- (False, Nothing) <$ sep <|> (True,) <$> biitem
              let
                incorporate = case post of
                  Nothing -> (it :)
                  Just (x, y) -> \case
                    [] -> [it <> x, y]
                    hd : tl -> [it <> x, y <> hd] <> tl
              (fmap incorporate <$> items)
                <|> pure (hasPost, incorporate [])
          , pure (True, [it])
          ]
    (hasPost, ops0) <- items
    let
      ops = case (pre, List.uncons ops0) of
        (Nothing, _) -> ops0
        (Just (pre0, mid0), Nothing) -> [pre0, mid0]
        (Just (pre0, mid0), Just (mid1, more)) -> [pre0, mid0 <> mid1] <> more
    -- Reject `(if)` but allow `(+)` for `(:+:)`
    case (hasPre, ops, hasPost) of
      (True, [_], True)
        | singletonAllowed ->
            assemble ast False ops False
        | otherwise -> empty
      _ -> assemble ast hasPre ops hasPost
  assemble :: forall t r.
    (Maybe t -> [t] -> Maybe t -> r) ->
    Bool -> [t] -> Bool ->
    Tokenizer r
  assemble ast hasPre ops0 hasPost = do
    let (pre, ops1) =
          case ops0 of
            (hd:tl) | hasPre ->
              (Just hd, tl)
            _ ->
              (Nothing, ops0)
    let (post, ops) =
          case unsnoc ops1 of
            Just (lt, dh) | hasPost ->
              (Just dh, lt)
            _ ->
              (Nothing, ops1)
    pure $! ast pre ops post

compoundName :: Tokenizer (NonEmpty Text)
compoundName = do
  -- FIXME: leading and trailing underscores not working?
  let
    part start = asum
      [ (True,) <$> pNAME
      , (False,) <$> (if start then bB "_" <|> mempty else mempty) <> pOP
      , (False,) <$> pNUM
      ]
    sep = pB "_" <|> pB "·"
    addFinal x (y :| []) = x <> y :| []
    addFinal x (y :| (z : zs)) = y :| toList (addFinal x (z :| zs))
  parts <- liftA2 (:|)
    do part True <* sep
    do P.sepBy1 (part False) sep
  final <- bB "_" <|> mempty
  if any fst parts
    then pure $ addFinal final $ snd <$> parts
    else error "Compound name requires one part to be a name"


type Parser r = forall u m. Monad m => P.ParsecT [Token] u m r

token :: forall u m r. Monad m => (Tok -> Maybe r) -> P.ParsecT [Token] u m r
token f = P.tokenPrim show (\_ (Token pos _) _ -> spanEnd pos)
  \(Token _ tok) -> f tok

content :: forall u m. Monad m => P.ParsecT [Token] u m Content
content = token \case
  Content c -> pure c
  _ -> empty

syntax :: forall u m. Monad m => P.ParsecT [Token] u m Syntax
syntax = token \case
  Syntax s -> pure s
  _ -> empty
