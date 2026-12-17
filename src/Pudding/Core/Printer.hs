{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
module Pudding.Core.Printer
  ( module Pudding.Core.Printer
  , module ReExports
  ) where

import Prettyprinter qualified as Doc

import Pudding.Core.Types
import qualified Prettyprinter.Render.Terminal as Ansi
import Data.Foldable (fold)
import Data.Functor ((<&>))
import Data.Text (Text)
import qualified Data.Vector as Vector
import Control.Monad (join)
import qualified Data.Map as Map
import Control.Lens (view)
import Text.Parsec.Pos (sourceLine, sourceColumn)
import Pudding.Types.Parser (SourceSpan(SourceSpan))
import qualified Data.Set as Set
import Data.List (intercalate)
import qualified Pudding.Types.Rich as Rich
import Pudding.Types.Rich hiding (Printer)
import qualified Pudding.Types.Rich as ReExports

type Print = Doc.Doc Ansi.AnsiStyle
type Printer = Rich.Printer ()

sexp :: [Printer] -> Printer
sexp fs ctx = Doc.hang 1 (wrapRainbow "(" ")" (spaced fs) ctx)

bound :: Binder -> (Term -> Printer) -> (ScopedTerm -> Printer)
bound _ f (Scoped term) ctx = f term (ctx { psDepth = psDepth ctx + 1 })

formatCore :: OutputStyle -> Term -> Text
formatCore style term = format style $ printCore term psU

formatCoreFrom :: OutputStyle -> Int -> Term -> Text
formatCoreFrom style depth term = format style $ printCore term $ psU { psDepth = depth }

formatCoreWithSpan :: Term -> Text
formatCoreWithSpan term = format PlainText $ withSpan printCore term psU

withSpan :: (Term -> Printer) -> Term -> Printer
withSpan main term = fold
  [ pure $ "@{" <> Doc.pretty (intercalate "," spans) <> "} "
  , main term
  ]
  where
  Metadata { sourcePos } = view metadata term
  compactPos pos = show (sourceLine pos) <> ":" <> show (sourceColumn pos)
  spans = Set.toList sourcePos <&> \(SourceSpan lower upper) ->
    "(" <> compactPos lower <> "--" <> compactPos upper <> ")"

printCore :: Term -> Printer
printCore = \case
  TVar _m idx -> \ctx -> fold
    [ "_" <> Doc.pretty (level (psDepth ctx) idx)
    -- , "." <> Doc.pretty idx
    ]
  TGlobal _m name -> pure $ Doc.pretty name
  -- FIXME: scope?
  THole _m fresh scope -> sexp
    [ pure $ "??" <> Doc.pretty fresh
    , sexp $ printCore <$> Vector.toList scope
    ]
  TUniv _m _univ -> pure $ Doc.pretty ("Type" :: String) -- $ case univ of
    -- UBase lvl -> "(Type0 " <> show lvl <> ")" -- (Type0 0), (Type0 1), ...
    -- UMeta lvl -> "(Type1 " <> show lvl <> ")" -- (Type1 0), ...
    -- UVar fresh incr -> "(Type?" <> show fresh <> "+" <> show incr <> ")"
  TLambda _m p binder ty body -> sexp
    [ pure $ "λ" <> if p == Implicit then "?" else ""
    , sexp
      [ \ctx -> "_" <> Doc.pretty (psDepth ctx)
      , printCore ty
      ]
    , pure Doc.hardline
    , bound binder printCore body
    ]
  TPi _m p binder ty body -> sexp
    [ pure $ "Π" <> if p == Implicit then "?" else ""
    , sexp
      [ \ctx -> "_" <> Doc.pretty (psDepth ctx)
      , printCore ty
      ]
    , pure Doc.hardline
    , bound binder printCore body
    ]
  app@(TApp _m _ _ _) ->
    let (fun, args) = funcSpine app in
    sexp $ printCore <$> fun : args
  TSigma _m p binder ty body -> sexp
    [ pure $ "Σ" <> if p == Implicit then "?" else ""
    , sexp
      [ \ctx -> "_" <> Doc.pretty (psDepth ctx)
      , printCore ty
      ]
    , pure Doc.hardline
    , bound binder printCore body
    ]
  TPair _m ty left right -> sexp
    [ pure "pair"
    , printCore ty
    , printCore left
    , printCore right
    ]
  TFst _m term -> sexp [ pure "fst", printCore term ]
  TSnd _m term -> sexp [ pure "snd", printCore term ]
  TTyCtor _m name params indices ->
    sexp $ join
      [ pure $ pure $ "$" <> Doc.pretty name
      , printCore <$> Vector.toList params
      , printCore <$> Vector.toList indices
      ]
  TTmCtor _m (_, name) params args ->
    sexp $ join
      [ pure $ pure $ "$" <> Doc.pretty name
      , printCore <$> Vector.toList params
      , printCore <$> Vector.toList args
      ]
  TAscribe _m tm ty ->
    sexp [ printCore tm, pure ":", printCore ty ]
  TLet _m binder ty defn body -> sexp
    [ pure "let"
    , \ctx -> "_" <> Doc.pretty (psDepth ctx)
    , pure ":", printCore ty
    , pure ":=", printCore defn
    , pure "in", bound binder printCore body
    ]
  TCase _m motive cases scrutinee ->
    sexp
      [ pure "case"
      , printCore motive
      , printCore cases
      , printCore scrutinee
      ]
  TRecordTy _m fields ->
    sexp
      [ pure "Record"
      , foldMap (\(name, fn) -> sexp [ pure $ Doc.pretty name, printCore fn ]) (Map.toList fields)
      ]
  TRecordTm _m fields ->
    sexp
      [ pure "record"
      , foldMap (\(name, fn) -> sexp [ pure $ Doc.pretty name, printCore fn ]) (Map.toList fields)
      ]
  TField _m focus field ->
    sexp
      [ pure $ "." <> Doc.pretty field
      , printCore focus
      ]
  TLift _m ty -> sexp [ pure "Lift", printCore ty ]
  TQuote _m ty -> sexp [ pure "quote", printCore ty ]
  TSplice _m ty -> sexp [ pure "splice", printCore ty ]
