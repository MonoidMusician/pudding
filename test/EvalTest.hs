{-# OPTIONS_GHC -Wno-type-defaults #-}
module EvalTest where

import Control.Monad.IO.Class (liftIO, MonadIO)
import qualified Data.Text as T

import Control.Monad.Reader.Class (MonadReader (reader, ask), asks, local)
import Data.Foldable (fold, Foldable (toList))
import Data.Functor (void, (<&>))
import Data.Pair (Pair(..))
import Data.Text (Text)
import GHC.Stack (HasCallStack)
import Pudding (parseAndBootGlobals)
import Pudding.Core.Parser ( runParserScope, globalTable )
import Pudding.Core.Printer (PrinterState(..), formatCore, OutputStyle(AsAnsi), format, printCore)
import Pudding.Core.Types
import Pudding.Core.Unify (subsume, validateQuote)
import Pudding.Types.Name (canonicalName)
import Pudding.Types.Monads.Prover (unsafeRunProver)
import Testing
import qualified Data.Map as Map
import qualified Data.Vector as Vector
import qualified Pudding.Core.Eval as Eval
import qualified Pudding.Core.Parser as Parse

-- NamedDefaults requires GHC 9.12.1
default (Text)

type EvalTest = Test EvalTypeCtx

addVar ::
  (MonadIO m, MonadReader EvalTypeCtx m) =>
  Text -> Term -> m a -> m a
addVar nameText ty inner = do
  name <- liftIO $ internalize globalTable nameText
  tyE <- Eval.eval <$> asks (fmap snd) <*> pure ty
  local (\ctx -> ctx :> (BVar (Meta (canonicalName name)), (tyE, neutralVar (Level (size ctx))))) do
    inner

addVars :: [("name" @:: Text, "type" @:: Term)] -> EvalTest a -> EvalTest a
addVars = flip $ foldr (uncurry addVar)

globalSource :: Text
globalSource = T.unlines
  -- Id := \(x : Type 0) -> x
  [ "(define Id (lambda (x (Type 0)) x))"
  , "(define Id1 (lambda (x (Type 0 1)) x))"
  -- Polymorphic identity function
  , "(define identity (lambda (t (Type 0)) (lambda (x t) x)))"
  , "(define identity1 (lambda (t (Type 0 1)) (lambda (x t) x)))"
  -- Non-dependent function type
  , "(define Fun (lambda (I (Type 0)) (lambda (O (Type 0)) (Pi (x I) O))))"
  -- Basic ADTs
  , "(inductive Void () ())"
  , "(inductive Unit () () (unit))"
  , "(inductive Bool () () (true) (false))"
  , "(inductive Maybe ((T (Type 0))) () (nothing) (just ((v T)) ()))"
  , "(inductive IsJust ((T (Type 0))) ((mv (Maybe T))) (proveJust ((v T)) ((just T v))))"
  , "(inductive Either ((L (Type 0)) (R (Type 0))) ()"
  , "  (left ((v L))) (right ((v R))))"
  ]

withTestContext :: EvalTest r -> Test () r
withTestContext = withContext $ ctxOfGlobals $ parseAndBootGlobals globalSource

toNeutralCtx :: Ctx t -> Ctx Eval
toNeutralCtx = mapCtx (\_ lvl _ty -> neutralVar lvl)

(.::) :: "name" @:: Text -> "type" @:: Term -> ("name" @:: Text, "type" @:: Term)
(.::) = (,)

class Convert i o where
  convert :: i -> EvalTest o
instance Convert Term Term where
  convert = pure
instance Convert Eval Eval where
  convert = pure
instance Convert Text Term where
  convert = parseTerm
instance Convert Term Eval where
  convert = fmap fst . evalNorm
instance Convert Text Eval where
  convert s = do
    (e :: Term) <- convert s
    convert e


evalTest :: TestSuite
evalTest = TestSuite "EvalTest" $ withTestContext do
  let
    -- FIXME??
    type0 = TUniv mempty $ ULevel (Fresh 0) (Fresh 1)
  testCase "Globals" do
    globals <- asks ctxGlobals
    expect (Map.size (globalDefns globals) > 0) "Global definitions not empty"
    expect (Map.size (globalTypes globals) > 0) "Global types not empty"
    -- _ <- flip Map.traverseWithKey (globalDefns globals) \name -> \case
    --   GlobalDefn _ (GlobalTerm ty _) (GlobalTerm tm _) -> do
    --     liftIO $ putStrLn $ T.unpack $ nameText name <> " : " <> formatCore Ansi ty
    --     liftIO $ putStrLn $ T.unpack $ nameText name <> " := " <> formatCore Ansi tm
    --     -- liftIO $ putStrLn $ T.unpack $ formatCore Ansi $ typecheckUnder [] ty
    --   _ -> pure ()
    testCase "Id" do
      expectType "Id1" "(Pi (t (Type 0 1)) (Type 0 1))"
    testCase "identity" do
      expectType "identity1" "(Pi (t (Type 0 1)) (Pi (x t) t))"
  testCase "AlphaEquivalence" do
    t1 <- parseTerm "(lambda (A (Type 0)) A)"
    t2 <- parseTerm "(lambda (B (Type 0)) B)"
    expectEquiv Term' t1 t2
  testCase "BetaReduction" do
    t1 <- parseTerm "(lambda (x (Type 0 1)) x)"
    t2 <- parseTerm "(Type 0)"
    t3 <- parseTerm "(identity1 (Type 0 1) (Type 0))"
    TApp mempty Explicit t1 t2 `defEqTo` t3
    testCase "SimpleDefinition" do
      "(Fun Unit Void)" `defEqTo` "(Pi (t Unit) Void)"
  testCase "EtaEquivalence" do
    testCase "Lambdas" $
      addVars ["A" .:: type0, "B" .:: type0] do
        t1 <- parseTerm $ T.unlines
          [ "(lambda (f (Pi (x A) B))"
          , "  f)"
          ]
        t2 <- parseTerm $ T.unlines
          [ "(lambda (f (Pi (x A) B))"
          , "  (lambda (x A)"
          , "    (f x)))"
          ]
        defEqTo t1 t2
    testCase "Pairs" do
      addVars ["A" .:: type0, "B" .:: type0] do
        t1 <- parseTerm $ T.unlines
          [ "(lambda (p (Sigma (x A) B))"
          , "  p)"
          ]
        t2 <- parseTerm $ T.unlines
          [ "(lambda (p (Sigma (x A) B))"
          , "  (pair (Sigma (x A) B) (fst p) (snd p)))"
          ]
        defEqTo t1 t2
  testCase "AlreadyNormalized" do
    let
      alreadyNormalized s = normalizesTo s s
    alreadyNormalized "(lambda (x (Type 0)) x)"
    alreadyNormalized "(Pi (t (Type 0)) (Type 0))"
    alreadyNormalized "(lambda (t (Type 0)) (lambda (x t) x))"
    alreadyNormalized "(Pi (t (Type 0)) (Pi (x t) t))"
  testCase "DoubleNormalize" do
    let
      doublyNormalize s = do
        (_, t) <- evalNorm =<< convert s
        normalizesTo t t
    doublyNormalize "(Id1 (Id1 (Type 0)))"
    doublyNormalize "identity1 (Type 0) (Type 0)"
    doublyNormalize $ T.unlines
      [ "(lambda (A (Type 0))"
      , "  (lambda (B (Type 0))"
      , "    (lambda (f (Pi (x A) B))"
      , "      f)))"
      ]
    doublyNormalize $ T.unlines
      [ "(lambda (A (Type 0))"
      , "  (lambda (B (Type 0))"
      , "    (lambda (f (Pi (x A) B))"
      , "      (lambda (x A)"
      , "        (f x)))))"
      ]
  testCase "Constructor" do
    addVars ["t" .:: type0] do
      tm <- parseTerm "(nothing t)"
      ty <- typecheck tm
      liftIO $ print $ SubTerm' 1 ty

    addVars ["l" .:: type0, "r" .:: type0] do
      tmL <- parseTerm "(identity (Fun l (Either l r)) (left l r))"
      tyL <- typecheck tmL
      liftIO $ print $ SubTerm' 2 tmL
      liftIO $ print $ SubTerm' 2 tyL

    do
      tmR <- parseTerm "(right Void Unit unit)"
      tyR <- typecheck tmR
      liftIO $ print $ SubTerm' 0 tmR
      liftIO $ print $ SubTerm' 0 tyR

    do
      tmT <- parseTerm "(lambda (Err (Type 0)) (identity (Either Err Unit) (right Err Unit unit)))"
      tyT <- typecheck tmT
      liftIO $ print $ SubTerm' 0 tmT
      liftIO $ print $ SubTerm' 0 tyT

    do
      tmP <- parseTerm
        -- "(IsJust Unit (just Unit unit))"
        -- "(proveJust Unit unit)"
        "(identity (IsJust Unit (just Unit unit)) (proveJust Unit unit))"
      tyP <- typecheck tmP
      liftIO $ print $ SubTerm' 0 tmP
      liftIO $ print $ SubTerm' 0 tyP
  testCase "2LTT" do
    liftBoolType <- parseTerm "(Lift Bool)"
    "(splice (quote (lambda (x (Type 0)) x)))"
      `normalizesTo` "(lambda (x (Type 0)) x)"
    addVar "v" liftBoolType do
      "(quote (splice v))" `normalizesTo` "v"

parseTerm :: Text -> EvalTest Term
parseTerm s = do
  names <- asks \ctx -> toList (ctxStack ctx <&> \(BVar (Meta name), _) -> nameText $ chosenName name)
  name <- testCaseName
  r <- liftIO $ runParserScope Parse.term names (show name) s
  assertRight r

evalNorm :: Term -> EvalTest (Eval, Term)
evalNorm term = do
  evaled <- reader \ctx -> Eval.eval (toNeutralCtx ctx) term
  normed <- reader \ctx -> Eval.quote (void ctx) evaled
  pure (evaled, normed)

typecheck :: HasCallStack => Term -> EvalTest Term
typecheck term = do
  ctx <- ask
  testNF $ unsafeRunProver ctx $ validateQuote term

conversionCheck :: HasCallStack => EvalTypeCtx -> Eval -> Eval -> Bool
conversionCheck ctx e1 e2 = True <$ unsafeRunProver ctx $
  subsume (UnifyMode RSubsumesL IdentitySubsumption Unifying) (e1 :# e2)

defEqTo :: forall i1 i2. Convert i1 Eval => Convert i2 Eval => "term1" @:: i1 -> "term2" @:: i2 -> EvalTest ()
defEqTo i1 i2 = do
  (e1 :: Eval) <- convert i1
  (e2 :: Eval) <- convert i2
  ctx <- ask
  expect (conversionCheck ctx e1 e2) $ fold
    [ "Terms are equal under the conversion check:"
    , "\n", T.unpack $ formatCore AsAnsi $ Eval.quote (void ctx) e1
    , "\n", T.unpack $ formatCore AsAnsi $ Eval.quote (void ctx) e2
    ]

normalizesTo :: forall i1 i2. Convert i1 Term => Convert i2 Term => "term1" @:: i1 -> "term2" @:: i2 -> EvalTest ()
normalizesTo i1 i2 = do
  (t0 :: Term) <- convert i1
  (t2 :: Term) <- convert i2
  (e1, t1) <- evalNorm t0
  ctx <- ask
  let wrapper = SubTerm' (size ctx)
  expectEquiv wrapper t1 t2
  (e2, t3) <- evalNorm t2
  expectEquiv wrapper t2 t3 -- Already normalized?
  expectEquiv wrapper t1 t3 -- Still equal to normalized version...
  expect (conversionCheck ctx e1 e2) "Conversion check should succeed for equivalent terms"

expectType :: "term" @:: Text -> "type" @:: Text -> EvalTest ()
expectType tm ty = do
  tm' <- parseTerm tm
  ty' <- parseTerm ty
  defEqTo ty' =<< typecheck tm'

termEquiv :: Term -> Term -> Bool
termEquiv (TVar _ i1) (TVar _ i2) = i1 == i2
termEquiv (THole _ f1 es1) (THole _ f2 es2) =
  f1 == f2 && Vector.length es1 == Vector.length es2 && and (Vector.zipWith termEquiv es1 es2)
termEquiv (TUniv _ l1) (TUniv _ l2) = l1 == l2
termEquiv (TGlobal _ n1) (TGlobal _ n2) = n1 == n2
termEquiv (TLambda _ p1 _ t1 (Scoped b1)) (TLambda _ p2 _ t2 (Scoped b2)) =
  p1 == p2 && t1 `termEquiv` t2 && b1 `termEquiv` b2
termEquiv (TPi _ p1 _ t1 (Scoped b1)) (TPi _ p2 _ t2 (Scoped b2)) =
  p1 == p2 && t1 `termEquiv` t2 && b1 `termEquiv` b2
termEquiv (TApp _ p1 a1 b1) (TApp _ p2 a2 b2) =
  p1 == p2 && a1 `termEquiv` a2 && b1 `termEquiv` b2
termEquiv _ _ = False

newtype Term' = Term' Term

instance Show Term' where
  show (Term' t) = "\n" <> T.unpack (formatCore AsAnsi t)

instance Eq Term' where
  Term' t1 == Term' t2 = t1 `termEquiv` t2

data SubTerm' = SubTerm' Int Term

instance Show SubTerm' where
  show (SubTerm' depth t) = "\n" <> T.unpack (format AsAnsi $ printCore t $ PS 0 depth freshGlobals ())

instance Eq SubTerm' where
  SubTerm' _ t1 == SubTerm' _ t2 = t1 `termEquiv` t2
