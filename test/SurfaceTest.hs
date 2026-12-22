module SurfaceTest (surfaceTest) where

import Control.Applicative (many, (<|>))
import Control.Monad.IO.Class (liftIO)
import Data.Functor (void)
import Data.Set (elems)
import Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.IO as TIO
import qualified Text.Parsec as P

import Pudding.Surface.Operators
import qualified Pudding.Surface.Lexer as L
import Testing
import Data.Bifunctor (Bifunctor(first))
import Data.Functor ((<&>))
import Pudding.Types.Base ( Assoc(..) )
import Control.Monad (join, when)
import qualified Pudding.Surface.Happy as Happy
import qualified Data.Vector as Vector
import Pudding.Surface.Types (CST(..), PartOfSpeech)
import Data.Functor.Identity (Identity(runIdentity))
import Data.Foldable (toList)
import qualified Pudding.Surface.Delaborator as Delab
import GHC.IO (evaluate)
import Control.DeepSeq (force)
import Data.Vector.Internal.Check (HasCallStack)
import Control.Comonad (Comonad(extract))

(</>) :: Either x y -> Either x y -> Either x y
Left _ </> v = v
v </> _ = v

infixl 3 </>

precInfo :: PrecInfo
precInfo = (assocOperators, precChains) where
  parse :: Text -> L.NameForm
  parse input = either (error . T.unpack) id $
    L.parseNameForm ("(" <> input <> ")") </> L.parseNameForm input

  assocOperators = first parse <$>
    [ ("+", AssocL)
    , ("-", AssocL)
    , ("+:", AssocR)
    , ("-:", AssocR)
    , ("*", AssocL)
    , ("/", AssocL)
    , ("^", AssocR)
    , (":if:else:", AssocR)
    , ("if:then:else:", AssocR)
    , ("try:catch:", AssocR)
    , ("try:", AssocR)
    , (":catch:", AssocR)
    , ("~:", AssocR)
    , (":!", AssocR)
    , ("[:]!", AssocN)
    , ("<[:]>", AssocN)
    , ("<[:]>:", AssocR)
    , (":<[:]>", AssocL)
    , (":<[:]>:", AssocR)
    , ("<[!]>:", AssocR)
    , (":<[!]>", AssocL)
    , (":<[!]>:", AssocR)
    ]

  precChains = PrecChain
    [ PrecEqual [":if:else:", "if:then:else:"]
    , PrecSimilar
      [ PrecChain
        [ PrecEqual ["+", "-"]
        , PrecEqual ["+:", "-:"]
        , PrecEqual ["*", "/"]
        , PrecEqual ["^"]
        ]
      , PrecChain
        [ PrecEqual ["<[:]>:", ":<[:]>", "<[!]>:", ":<[!]>"]
        , PrecEqual [":<[:]>:", ":<[!]>:"]
        ]
      ]
    , PrecEqual [" "]
    , PrecSimilar ["~:", ":!"]
    ]

precTable :: PrecFrozen
precTable = snd $ buildPrecTable precInfo

parseSentence :: P.SourceName -> Text -> Either Text CST
parseSentence filename contents = do
  let lexed = runIdentity (P.runPT (L.lex <* P.eof) L.WHITESPACE filename contents)
  case lexed of
    Left err -> Left $ T.pack $ show err
    Right r -> do
      -- TIO.putStrLn $ reshow r
      let tokenized = runIdentity (P.runPT (L.tokenize <* P.eof) Nothing filename r)
      case tokenized of
        Left err -> Left $ T.pack $ show err
        Right ts -> do
          let parsed = Happy.parseExpr ts
          case parsed of
            Left err -> do
              Left $ T.pack $ "Error at " <> err
            Right cst ->
              Right cst

phrase :: Text -> CST
phrase contents =
  case parseSentence "<phrase>" contents of
    Left err -> error $ T.unpack err
    Right sentence -> extract $ phraseologize precTable sentence

delab :: CST -> Text
delab cst = Delab.format Delab.PlainText $
  Delab.printCST cst Delab.atTop

display :: forall r t. Show t => t -> Test r ()
display = liftIO . print

testDelab :: HasCallStack => Text -> Text -> Test r ()
testDelab input output = testCase ("Phrase: " <> T.unpack input) do
  let phrased = phrase input
  let delabed = delab phrased
  -- when (delabed /= output) do display phrased
  expectEq delabed output

testEquiv :: HasCallStack => Text -> Text -> Test r ()
testEquiv input output = testCase ("Phrase: " <> T.unpack input) do
  let phrased0 = phrase input
  let phrased1 = phrase output
  expectEq (delab phrased0) (delab phrased1)
  expectEq phrased0 phrased1

badPhrase :: HasCallStack => Text -> Test r ()
badPhrase input = testCase ("Bad phrase: " <> T.unpack input) do
  expectFail do
    liftIO $ evaluate $ force $ phrase input


surfaceTest :: TestSuite
surfaceTest = TestSuite "SurfaceTest" do
  testDelab "x + y * z" "(:+:) x ((:*:) y z)"
  testDelab "x + y + z" "(:+:) ((:+:) x y) z"
  testDelab "x * y + z" "(:+:) ((:*:) x y) z"
  testDelab "x * y * z" "(:*:) ((:*:) x y) z"
  testDelab "x + y - z" "(:-:) ((:+:) x y) z"
  testDelab "x + - y" "(:+:) x ((-:) y)"
  testEquiv "x + - y" "x + (-y)"
  -- Implicits
  testDelab "x * @{T} y + @{R} z" "((:+:) @{R} ((:*:) @{T} x y) z)"
  testDelab "x + @{M} y - @{N} z" "((:-:) @{N} ((:+:) @{M} x y) z)"
  testDelab "x + @{X} - @{Y} y" "((:+:) @{X} x ((-:) @{Y} y))"
  -- Implicits do not serve as operands
  badPhrase "+ @{T}"
  badPhrase "+ x - @{T}"
  badPhrase "x + @{T}"

  testDelab "+x^2" "(+:) ((:^:) x 2)"
  testDelab "-x^2^2" "(-:) ((:^:) x ((:^:) 2 2))"
  testDelab "+x^2 - 5*x" "(:-:) ((+:) ((:^:) x 2)) ((:*:) 5 x)"
  testDelab "+x^2 + 5*x" "(:+:) ((+:) ((:^:) x 2)) ((:*:) 5 x)"
  testDelab "x^2 - 5*x + 12*10^2"
    "(:+:) ((:-:) ((:^:) x 2) ((:*:) 5 x)) ((:*:) 12 ((:^:) 10 2))"
  testDelab "+x^2 + 12*10^2"
    "(:+:) ((+:) ((:^:) x 2)) ((:*:) 12 ((:^:) 10 2))"
  testDelab "+x^2 - 5*x + 12*10^2"
    "(:+:) ((:-:) ((+:) ((:^:) x 2)) ((:*:) 5 x)) ((:*:) 12 ((:^:) 10 2))"

  testDelab
    "x * y * z :if: cond x y z :else: m o + n o"
    "(:if:else:) ((:*:) ((:*:) x y) z) (cond x y z) ((:+:) (m o) (n o))"
  testDelab
    "if: cond x y :then: x :else: y"
    "(if:then:else:) (cond x y) x y"
  testDelab
    "if: cond x y :then: x :else: if: cond y z :then: y :else: z"
    "(if:then:else:) (cond x y) x ((if:then:else:) (cond y z) y z)"
  -- testDelab
  --   "if: cond x y :then: if: cond y z :then: z :else: y :else: z"
  --   "(if:then:else:) (cond x y) x ((if:then:else:) (cond y z) y z)"

  badPhrase "x :if: y :then: z :else: fail"
  badPhrase "x if: y :else: z"
  badPhrase "if: b :else: y"

  testDelab "[5]! + 6" "(:+:) (([:]!) 5) 6"
  testDelab "[5]!" "([:]!) 5"
  testDelab "[5 + 7]! h * 2" "(:*:) (([:]!) ((:+:) 5 7) h) 2"
  testEquiv "f [5 + 7]! y + 4" "f ([5+7]!) y + 4"
  testDelab
    "f @{X} [5 + 7]! @{Y} y + @{T} 4"
    "((:+:) @{T} (f @{X} (([:]!) ((:+:) 5 7)) @{Y} y) 4)"

  testDelab "<[x + y]>" "(<[:]>) ((:+:) x y)"
  testDelab "<[x + y]> q" "(<[:]>:) ((:+:) x y) q"
  testDelab "p <[x + y]>" "(:<[:]>) p ((:+:) x y)"
  testDelab "p <[x + y]> q" "(:<[:]>:) p ((:+:) x y) q"
  testDelab "p <[x + y]> q <[!]> r" "(:<[:]>:) p ((:+:) x y) ((:<[!]>:) q r)"
  testDelab "p <[x + y]> q <[!]>" "(:<[!]>) ((:<[:]>:) p ((:+:) x y) q)"
  testDelab "<[!]> p <[x + y]> q" "(<[!]>:) ((:<[:]>:) p ((:+:) x y) q)"
  testDelab "p <[x + y]> q <[!]> r <[!]>" "(:<[!]>) ((:<[:]>:) p ((:+:) x y) ((:<[!]>:) q r))"
  testDelab "<[!]> p <[x + y]> q <[!]> r" "(<[!]>:) ((:<[:]>:) p ((:+:) x y) ((:<[!]>:) q r))"

  testDelab
    "<[!]> @{m} p <[x + y]> @{n} q <[!]> @{o} r"
    "((<[!]>:) @{m} ((:<[:]>:) @{n} p ((:+:) x y) ((:<[!]>:) @{o} q r)))"

  -- An implicit does not count as an operand
  badPhrase "<[ @{T} ]>"
  badPhrase "<[!]> @{T}"
  badPhrase "@{T} <[!]>"

  -- High precedence prefix operator
  testDelab "~n z" "(~:) n z"
  testDelab "n ~z" "n ((~:) z)"
  testDelab "cond x ~y z" "cond x ((~:) y) z"
  -- testDelab "cond x ~[y]! z" "cond x ((~:) (([:]!) y)) z" -- FIXME
  -- testDelab "cond x ~<[y]> z" "cond x ((~:) ((<[:]>) y)) z" -- FIXME
  -- testDelab "~f m!" "(~:) f ((:!) m)" -- FIXME

  -- FIXME: high precedence operator phrases

  -- Prefix and postfix precedence
  badPhrase "~w!" -- uncomparable
  testDelab "+w !" "(+:) ((:!) w)"
  testDelab "+ ~w" "(+:) ((~:) w)"
