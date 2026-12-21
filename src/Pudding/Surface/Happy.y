{
-- cabal exec -- happy --ghc src/Pudding/Surface/Happy.y --info=src/Pudding/Surface/Happy.info
module Pudding.Surface.Happy where

import Prelude hiding (lex)

import qualified Data.List.NonEmpty as NE
import Data.List.NonEmpty (NonEmpty)

import Pudding.Surface.Lexer
import Pudding.Surface.Types
import Pudding.Types.Base (type (@::), Plicit (..))
import qualified Data.Text as T
import Data.Text (Text)
import Control.Monad (join)
import Data.Foldable (fold, traverse_)
import Data.Functor (void, (<&>))
import Data.Function ((&))
import Data.Maybe (fromMaybe)
}

-- Report all conflicts as errors
%expect 0

%tokentype { Token }
%monad { Either String }
%error { Left . show }

%name parseExpr expr
%name parseExprInParens exprInParens
%name parseRecordInBraces recordInBraces
%name parseBindersInner bindersInner
%name parseBindersImplicit bindersImplicit
%name parseNamedPatternInner namedPatternInner
%name parseImplicits implicits
%name parseDecl decl
%name parseDecls decls


%token
  'λ' { Token _ (Syntax SLambda) }
  'Π' { Token _ (Syntax SPi) }
  'Σ' { Token _ (Syntax SSigma) }

  ','   { Token _ (Syntax SComma) }
  '|'   { Token _ (Syntax SDisj) }
  '&'   { Token _ (Syntax SConj) }
  ':'   { Token _ (Syntax SAscribe) }
  ':='  { Token _ (Syntax SAssignL) }
  '=:'  { Token _ (Syntax SAssignR) }
  '??'  { Token _ (Syntax SInspect) }
  '?='  { Token _ (Syntax SMatchL) }
  '=?'  { Token _ (Syntax SMatchR) }
  '.'   { Token _ (Syntax SPeriod) }
  '_'   { Token _ (Syntax SPlaceholder) }

  '%'   { Token _ (Content (QualifiedOp (PlainOp [] "%"))) }

  'Type' { Token _ (Content Univ) }

  '@data' { Token _ (Content (Command _ "data")) }
  '@module' { Token _ (Content (Command _ "module")) }
  '@define' { Token _ (Content (Command _ "define")) }
  '@example' { Token _ (Content (Command _ "example")) }
  '@evaluate' { Token _ (Content (Command _ "evaluate")) }
  '@normalize' { Token _ (Content (Command _ "normalize")) }

  '$q[...]' { Token _ (Content (Splote _ "q" _)) }
  '$s[...]' { Token _ (Content (Splote _ "s" _)) }

  VNAME { Token _ (Content (VariableName _ _)) }
  MNAME { Token _ (Content (ModuleName _)) }
  ONAME { Token _ (Content (QualifiedOp _)) }
  CNAME { Token _ (Content (Command _ _)) }
  NUM { Token _ (Content (Number _)) }

  PARENS { Token _ (Content (Parens _)) }
  BRACES { Token _ (Content (Braces _)) }
  IMPLICITS { Token _ (Content (Implicits _)) }
  BRACKETED { Token _ (Content (Bracketed _ _)) }

%%

VariableName :: { (Maybe NameForm, VariableDB) }
  : VNAME { case $1 of Token _ (Content (VariableName n d)) -> (n, d) }
ModuleName :: { [Text] }
  : MNAME { case $1 of Token _ (Content (ModuleName m)) -> m }
QualifiedOp :: { OpForm }
  : ONAME { case $1 of Token _ (Content (QualifiedOp o)) -> o }
Command :: { ([Text], Text) }
  : CNAME { case $1 of Token _ (Content (Command m n)) -> (m, n) }
Number :: { Text }
  : NUM { case $1 of Token _ (Content (Number n)) -> n }
Parens :: { [Token] }
  : PARENS { case $1 of Token _ (Content (Parens ts)) -> ts }
Braces :: { [Token] }
  : BRACES { case $1 of Token _ (Content (Braces ts)) -> ts }
Implicits :: { [Token] }
  : IMPLICITS { case $1 of Token _ (Content (Implicits ts)) -> ts }
Bracketed :: { ([Text], InterList1 Text [Token]) }
  : BRACKETED { case $1 of Token _ (Content (Bracketed qual ts)) -> (qual, ts) }


-- Main expression precedence ladder
expr :: { CST }
  : exprAscribe { $1 }

-- Type ascriptions are lowest precedence / bind weakest
exprAscribe :: { CST }
  -- %shift here disambiguates `\(X : Type). X : Type`
  : exprNoAscribe %shift { $1 }
  | exprNoAscribe ':' exprAscribe { CAscribe $1 $3 }

exprNoAscribe :: { CST }
  : exprSentence { $1 }

-- A sentence is a sequence of operators and function applications
exprSentence :: { CST }
  : exprTrailing { $1 }
  -- Syntax for lifting types between stages (it has low precedence)
  | '%' exprSentence { CLift $2 }
  -- Handle things with operators (including function application)
  -- as a flat list of operators \/ expressions, which gets parsed into
  -- a tree after resolving namespaces. Being a list automatically takes care
  -- of parenthesization.
  | someAux(wordAtom) word(exprTrailing) { cSentence (NE.reverse (NE.cons $2 $1)) }
  -- One special case: Bracketed can stand on its own, as a circumfix operator
  | Bracketed {% fmap (cSentence . pure . SBracketed (fst $1)) (traverse parseExpr (snd $1)) }

  wordAtom :: { PartOfSpeech CST }
    : word(exprAtom) { $1 }

  word(inner) :: { PartOfSpeech CST }
    : QualifiedOp { SOperator $1 }
    | Implicits {% fmap SImplicits (parseImplicits $1) }
    | Bracketed {% fmap (SBracketed (fst $1)) (traverse parseExpr (snd $1)) }
    | inner { Subexpr $1 }

  implicits :: { [(Maybe (Maybe NameForm, VariableDB), CST)] }
    : commas(implicit) { $1 }

  implicit :: { (Maybe (Maybe NameForm, VariableDB), CST) }
    : VariableName ':=' expr { (Just $1, $3) }
    | expr { (Nothing, $1) }

-- Operators open on the right with trailing precedence
exprTrailing :: { CST }
  : exprAtom { $1 }
  | 'λ' binders '.' expr { CLambda $2 $4 }
  | 'Π' binders '.' expr { CPi $2 $4 }
  | 'Σ' binders '.' expr { CSigma $2 $4 }

-- Atomic expressions with well-defined start and end
exprAtom :: { CST }
  : Parens {% parseExprInParens $1 }
  | Braces {% parseRecordInBraces $1 }
  | var { $1 }
  | num { $1 }
  | '_' { CPlaceholder }
  | 'Type' { CUniv }
  | ModuleName { CMod $1 }
  | '$q[...]' {% fmap CQuote  case $1 of Token _ (Content (Splote _ _ ts)) -> parseExprInParens ts }
  | '$s[...]' {% fmap CSplice case $1 of Token _ (Content (Splote _ _ ts)) -> parseExprInParens ts }

-- Parse an expression inside parens
exprInParens :: { CST }
  : pattern { $1 }
  | hole { $1 }

pattern :: { CST }
  : expr { $1 }
  | expr ',' pattern { CPair $1 $3 }
  | expr ':=' pattern { CAssign $1 $3 }

hole :: { CST }
  : '??' { CHole Nothing Nothing }
  | '??' VNAME { CHole (Just case $2 of Token _ (Content (VariableName (Just (PlainName [] n)) PlainVar)) -> n) Nothing }

-- Parse a record term or record type inside braces
-- (assume term by default)
recordInBraces :: { CST }
  : commas1(recordTy) { CRecordTy (NE.toList $1) }
  | commas (recordTm) { CRecordTm $1 }

  recordTy :: { (NameForm, CST) }
    : VariableName ':' expr { (fromMaybe (error "whoops") (fst $1), $3) }
  recordTm :: { (NameForm, CST) }
    : VariableName ':=' expr { (fromMaybe (error "whoops") (fst $1), $3) }

var :: { CST }
  : VariableName { CVar (fst $1) (snd $1) }
varOrNot :: { CST }
  : var { $1 }
  | '_' { CPlaceholder }

num :: { CST }
  : Number { CNum $1 }

-- A list of binders
binders :: { NonEmpty CBinderGroup }
  : some(binder) { join $1 }

binder :: { NonEmpty CBinderGroup }
  : varOrNot { pure (Explicit, pure $1, Nothing) }
  | Parens {% parseBindersInner $1 <&> fmap \(vs, t) -> (Explicit, vs, t) }
  | Implicits {% parseBindersImplicit $1 <&> fmap \(vs, t) -> (Implicit, vs, t) }

bindersInner :: { NonEmpty (NonEmpty CBinder, Maybe CST) }
  : binderInner { pure $1 }

binderInner :: { (NonEmpty CBinder, Maybe CST) }
  : someSep(exprNoAscribe, '&') { ($1, Nothing) }
  | someSep(exprNoAscribe, '&') ':' expr { ($1, Just $3) }

bindersImplicit :: { NonEmpty (NonEmpty CBinder, Maybe CST) }
  : commas1(namedBinder) { $1 }

namedBinder :: { (NonEmpty CBinder, Maybe CST) }
  : someSep(namedPattern, '&') { ($1, Nothing) }
  | someSep(namedPattern, '&') ':' expr { ($1, Just $3) }

namedPattern :: { CBinder }
  : var { $1 }
  | Parens {% parseNamedPatternInner $1 }

namedPatternInner :: { CBinder }
  : var ':=' expr { CAssign $1 $3 }

------


decl :: { Decl }
  : '@module' ModuleName Braces {% fmap (DModule $2 []) $ parseDecls $3 }
  | '@data' datatype { $2 }
  | '@define' definition { $2 }
  -- | definition { $1 }
  | '@example' expr { DDefine [] (Nothing, PlainVar) Nothing $2 }
  | '@evaluate' expr { DDefine [RawAttribute [] "normalize" []] (Nothing, PlainVar) Nothing $2 }
  | '@normalize' expr { DDefine [RawAttribute [] "normalize" []] (Nothing, PlainVar) Nothing $2 }

decls :: { [Decl] }
  : many(decl) { $1 }

datatype :: { Decl }
  : VariableName many(binder) ':' expr many(datatypeCase) opt('.')
    { DDataType $1 (NE.toList =<< $2) [] (Just $4) $5 }
  | VariableName many(binder) many(datatypeCase) opt('.')
    { DDataType $1 (NE.toList =<< $2) [] Nothing $3 }

datatypeCase :: { (VariableName, "arguments" @:: [CBinderGroup], "result" @:: Maybe CST) }
  : '|' VariableName many(binder) ':' expr
    { ($2, NE.toList =<< $3, Just $5) }
  | '|' VariableName many(binder)
    { ($2, NE.toList =<< $3, Nothing) }

definition :: { Decl }
  : VariableName ':' expr ':=' expr { DDefine [] $1 (Just $3) $5 }
  | VariableName ':=' expr { DDefine [] $1 Nothing $3 }
  | '_' ':' expr ':=' expr { DDefine [] (Nothing, PlainVar) (Just $3) $5 }
  | '_' ':=' expr { DDefine [] (Nothing, PlainVar) Nothing $3 }

------

opt(a) :: { Maybe a }
  : {- empty -} { Nothing }
  | a { Just $1 }

many(a) :: { [a] }
  : {- empty -} { [] }
  | some(a) { NE.toList $1 }

some(a) :: { NE.NonEmpty a }
  : someAux(a) %shift { NE.reverse $1 }

someAux(a) :: { NE.NonEmpty a }
  : a { pure $1 }
  | someAux(a) a { NE.cons $2 $1 }

manySep(a, sep) :: { [a] }
  : {- empty -} { [] }
  | someSep(a, sep) { NE.toList $1 }

someSep(a, sep) :: { NE.NonEmpty a }
  : someSepAux(a, sep) { NE.reverse $1 }

someSepAux(a, sep) :: { NE.NonEmpty a }
  : a { pure $1 }
  | someSepAux(a, sep) sep a { NE.cons $3 $1 }

commas(a) :: { [a] }
  : commas1(a) ',' { NE.toList $1 }
  | commas1(a)     { NE.toList $1 }
  | {- empty -} { [] }
  | ',' { [] }

commas1(a) :: { NE.NonEmpty a }
  : a %shift { pure $1 }
  | a ',' commas1(a) { NE.cons $1 $3 }

-- sep(a, s) :: { Separated a }
--   : sep1(a, s) { separated $1 }

-- sep1(a, s) :: { [(SourceToken, a)] }
--   : a %shift { [(placeholder, $1)] }
--   | sep1(a, s) s a { ($2, $3) : $1 }

-- delim(a, b, c, d) :: { Delimited b }
--   : a d { Wrapped $1 Nothing $2 }
--   | a sep(b, c) d { Wrapped $1 (Just $2) $3 }
