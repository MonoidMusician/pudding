{- HLINT ignore "Use list comprehension" -}
module Pudding.Surface.DSLs where

import Prelude
import qualified Pudding.Surface.Lexer as L
import Data.Text (Text)
import qualified Pudding.Semantics.Universes.Consistency as Solver

import Data.Map (Map)
import Data.Text (Text)
import qualified Data.Map as Map
import qualified Pudding.Surface.Lexer as L
import Pudding.Semantics.Universes.Consistency ( PartialComparison(..), Lattice, Solver, lattice )
import qualified Pudding.Semantics.Universes.Consistency as Solver
import Data.Set (Set)
import qualified Data.Set as Set

import Data.IntSet (IntSet)
import Data.IntMap.Monoidal.Strict (MonoidalIntMap)
import Data.Semigroup (First (First))
import qualified Data.IntMap.Monoidal.Strict as MIM
import Control.DeepSeq (NFData)
import GHC.Generics (Generic)
import Data.Function ((&))
import Data.String (IsString (fromString))
import qualified Data.Text as T


data PrecDesc = NamedPrec Text (Maybe Bool) | OpPrec L.NameForm
  deriving (Eq, Ord, Generic, NFData)

instance IsString PrecDesc where
  fromString " " = NamedPrec " " Nothing
  fromString "( )" = NamedPrec " " Nothing
  fromString "(: :)" = NamedPrec " " Nothing
  fromString str = case L.parseNameForm (T.pack str) of
    Left _ ->
      case L.parseNameForm ("(" <> T.pack str <> ")") of
        Left err -> error $ T.unpack err
        Right op -> OpPrec op
    Right (L.PlainName qual text) -> NamedPrec text Nothing
    Right op -> OpPrec op

data PrecedenceDSL
  = PrecNested Text PrecedenceDSL
  | PrecChain   [PrecedenceDSL]
  | PrecSimilar [PrecedenceDSL]
  | PrecEqual   [PrecDesc]

instance IsString PrecedenceDSL where
  fromString = PrecEqual . pure . fromString @PrecDesc

pattern PrecNamed :: Text -> PrecedenceDSL
pattern PrecNamed name = PrecEqual [NamedPrec name Nothing]

pattern PrecChain2 :: PrecedenceDSL -> PrecedenceDSL -> PrecedenceDSL
pattern PrecChain2 x y = PrecChain [x, y]

pattern PrecSimilar2 :: PrecedenceDSL -> PrecedenceDSL -> PrecedenceDSL
pattern PrecSimilar2 x y = PrecSimilar [x, y]

pattern PrecEqual2 :: PrecDesc -> PrecDesc -> PrecedenceDSL
pattern PrecEqual2 x y = PrecEqual [x, y]

(#~~) :: Text -> PrecedenceDSL -> PrecedenceDSL
(#~~) = PrecNested

infixr 2 #~~

(<~<) :: PrecedenceDSL -> PrecedenceDSL -> PrecedenceDSL
(<~<) = PrecChain2

infixr 3 <~<

(~~~) :: PrecedenceDSL -> PrecedenceDSL -> PrecedenceDSL
(~~~) = PrecChain2

infixr 4 ~~~

(=~=) :: PrecedenceDSL -> PrecedenceDSL -> PrecedenceDSL
(=~=) = PrecChain2

infixr 5 =~=

(#~) :: Text -> PrecedenceDSL -> PrecedenceDSL
(#~) = PrecNested

infixr 6 #~

-- | The `PrecedenceDSL` is interpreted into a list of relations
-- | (between precedence descriptors) with lower and upper bounds for the
-- | group of them.
type Preccing =
  (Set PrecDesc, [(PrecDesc, Solver.Relation, PrecDesc)], Set PrecDesc)

expandPrecedence :: PrecedenceDSL -> [(PrecDesc, Solver.Relation, PrecDesc)]
expandPrecedence = (\(_, rels, _) -> rels) . interpret
  where
  interpret :: PrecedenceDSL -> Preccing
  interpret (PrecNested name inner) =
    interpret $ PrecChain
      [ PrecEqual [NamedPrec name (Just False)]
      , inner
      , PrecEqual [NamedPrec name (Just True)]
      ]
  interpret (PrecChain []) = mempty
  interpret (PrecChain [x]) = interpret x
  interpret (PrecChain (x : ys)) =
    chain (interpret x) (interpret (PrecChain ys))
  interpret (PrecEqual []) = mempty
  interpret (PrecEqual (x : ys)) =
    (Set.singleton x, (x, Solver.Equal,) <$> ys, Set.singleton x)
  interpret (PrecSimilar inner) = foldMap interpret inner

  chain :: Preccing -> Preccing -> Preccing
  chain (lo, rels0, midlo) (midhi, rels1, hi) =
    (lo, rels0 <> mids <> rels1, hi)
    where
    mids = midlo & foldMap \lower ->
      midhi & foldMap \upper ->
        if lower == upper then [] else
          [(lower, Solver.LessThan, upper)]
