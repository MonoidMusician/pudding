-- | Datatypes and helper functions for the actual surface syntax parser,
-- | which is located in Happy.y and compiled by Happy to Happy.hs.
module Pudding.Surface.Types where

import Prelude hiding (lex)
import Data.List.NonEmpty (NonEmpty(..))
import Data.Text (Text)
import GHC.Generics (Generic, Generically(..))
import Control.DeepSeq (NFData)

import qualified Pudding.Surface.Lexer as L
import Pudding.Types.Base (type (@::), Plicit (..))
import Pudding.Surface.Lexer (VariableDB)
import Data.Traversable (for)
import qualified Data.Aeson as AE
import Data.Monoid (Any)
import Pudding.Types.Structure (InterList1)

-- | A binder currently is just the same CST type since it shares overlap
-- | and parsing.
type CBinder = CST

-- | These are all bound with the *same* type: even if the expression contains
-- | variables that are mentioned in the binders, they are not reinterpreted
-- | each time. This is important, this is why `CBinderGroup` has a field of
-- | `NonEmpty CBinder` instead of just `CBinder` and letting it spill out
-- | into the larger multiple-binding structure.
type CBinderGroup = (Plicit, NonEmpty CBinder, "ty" @:: Maybe CST)

-- | A top-level declaration: data types, definitions, nested modules, etc.
data Decl
  -- A datatype declaration
  -- ```
  -- @data Vector (T : Type) : Π (len : Nat). Type
  -- | Nil : Vector zero
  -- | Cons (len : Nat) (hd : T) (tl : Vector len) : Vector (succ len)
  -- ```
  = DDataType L.VariableName
    -- Parameters
    ![CBinderGroup]
    -- Indices into Type:
    ![CBinderGroup] -- those that are written out?
    !(Maybe CST) -- must evaluate to a Pi type resulting in Type
    -- Constructors
    ![(L.VariableName, "arguments" @:: [CBinderGroup], "result" @:: Maybe CST)]
  | DDefine ![RawAttribute] L.VariableName !(Maybe CST) !CST
  | DModule ![Text] ![CBinderGroup] ![Decl]
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)

data RawAttribute = RawAttribute ![Text] !Text ![L.Token]
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)

data Attributes = Attributes
  { aNormalize :: Any
  }
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)
  deriving Monoid via Generically Attributes
  deriving Semigroup via Generically Attributes


data PartOfSpeech t
  = SOp L.OpForm
  | SBracketed ![Text] !(InterList1 Text CST)
  | SImplicits ![(Maybe (Maybe L.NameForm, L.VariableDB), t)]
  | Subexpr t
  deriving (Eq, Ord, Show, Generic, NFData, Functor, Foldable, Traversable, AE.ToJSON, AE.FromJSON)

-- | A Concrete Syntax Tree, representing an expression as returned by the Happy
-- | parser. This is the input to elaboration.
data CST
  = CApps !CST !(NonEmpty CST)
  | CLambda !(NonEmpty CBinderGroup) !CST
  | CPi     !(NonEmpty CBinderGroup) !CST
  | CSigma  !(NonEmpty CBinderGroup) !CST
  | CLet    ![(CBinder, "ty" @:: Maybe CST, "tm" @:: CST)]    !CST
  | CPair !CST !CST

  | CSentence !(NonEmpty (PartOfSpeech CST))

  | CVar  !(Maybe L.NameForm) !VariableDB
  | CMod  ![Text]

  | CUniv
  | CNum !Text
  | CStr ![Either Text CST]
  | CHole !(Maybe Text) !(Maybe [CST])

  | CRecordTy ![(L.NameForm, CST)]
  | CRecordTm ![(L.NameForm, CST)]

  | CLift !CST
  | CQuote !CST
  | CSplice !CST

  | CMatch ![CST] !("cases" @:: [("pats" @:: [CST], "body" @:: CST)])
  | CField  !CST !Text
  | CAscribe !CST !CST
  | CAssign !CST !CST -- for patterns and do notation
  | CPlaceholder
  | CArray ![CST]
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)

-- | Construct a sentence, handling easy cases that do not rely on precedence
-- | info (and thus name and import resolution).
cSentence :: NonEmpty (PartOfSpeech CST) -> CST
-- No operators, just function applications
cSentence sentence | Just appForm <- for sentence unsubexpr =
  apps appForm
  where
  unsubexpr = \case
    Subexpr e -> Just e
    _ -> Nothing
-- Single infix op
-- cSentence (Subexpr l :| [SOp (L.PlainOp qual op), Subexpr r]) =
--   apps (CVar (Just $ L.OperatorName qual Nothing [op] Nothing) L.PlainVar :| [l, r])
-- Single prefix op
cSentence (SOp (L.PlainOp qual op) :| [Subexpr arg]) =
  apps (CVar (Just $ L.OperatorName qual (Just op) [] Nothing) L.PlainVar :| [arg])
-- Single postfix op
cSentence (Subexpr arg :| [SOp (L.PlainOp qual op)]) =
  apps (CVar (Just $ L.OperatorName qual Nothing [] (Just op)) L.PlainVar :| [arg])
-- Needs disambiguation still
cSentence sentence = CSentence sentence

apps :: NonEmpty CST -> CST
apps (f :| (arg : args)) = CApps f (arg :| args)
apps (f :| []) = f

-- map @{A&B : % Type} : (% A -> % B) -> % List A -> % List B
-- map @{A&B} f as := $q[
--   foldr @{A, List B} (λ a bs. cons @{B} $s[f $q[a]] bs) (nil @{B})
-- ]
-- map @{A&B : % Type} : (% $s[A] -> % $s[B]) -> % List $s[A] -> % List $s[B]
-- map @{A&B} f as := $q[
--   foldr @{$s[A], List $s[B]} (λ a bs. cons @{$s[B]} $s[f $q[a]] bs) (nil @{$s[B]})
-- ]
-- exp : Nat -> % Nat -> % Nat
-- exp := λ x y. iter x (λ n. $q[ y * n ]) $q[ 1 ]
-- exp : Nat -> % Nat -> % Nat
-- exp := λ x y. iter x (λ n. $q[ $s[y] * $s[n] ]) $q[ 1 ]

onelayerCST :: forall m. Applicative m => (CST -> m CST) -> CST -> m CST
onelayerCST f = \case
  CApps c cs -> CApps <$> f c <*> traverse f cs
  CLambda cgs c -> CLambda <$> traverse fcg cgs <*> f c
  CPi     cgs c -> CPi     <$> traverse fcg cgs <*> f c
  CSigma  cgs c -> CSigma  <$> traverse fcg cgs <*> f c
  CLet clbs c -> CLet <$> traverse flb clbs <*> f c
  CPair x y -> CPair <$> f x <*> f y

  CSentence parts -> CSentence <$> traverse (traverse f) parts

  t@CVar {} -> pure t
  t@CMod {} -> pure t
  t@CUniv {} -> pure t
  t@CNum {} -> pure t
  CStr ts -> CStr <$> traverse (traverse f) ts
  CHole nm lcls -> CHole nm <$> traverse (traverse f) lcls

  CRecordTy fields -> CRecordTy <$> traverse (traverse f) fields
  CRecordTm fields -> CRecordTm <$> traverse (traverse f) fields

  CLift t -> CLift <$> f t
  CQuote t -> CLift <$> f t
  CSplice t -> CLift <$> f t

  CMatch ts cases -> CMatch <$> traverse f ts <*>
    for cases \(pats, body) -> liftA2 (,) (traverse f pats) (f body)
  CField t fld -> CField <$> f t <*> pure fld
  CAscribe tm ty -> CAscribe <$> f tm <*> f ty
  CAssign x y -> CAssign <$> f x <*> f y
  CPlaceholder -> pure CPlaceholder
  CArray ts -> CArray <$> traverse f ts
  where
  fcg :: CBinderGroup -> m CBinderGroup
  fcg (p, cbs, ty) = (p,,) <$> traverse f cbs <*> traverse f ty

  flb (b, ty, tm) = (,,) <$> f b <*> traverse f ty <*> f tm
