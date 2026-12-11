-- | This is an API and datatype for snoc stacks. Contexts of local variables
-- | in dependent type theory are specifically left associative, and converting
-- | between de Bruijn indices and de Bruijn levels requires knowing the size
-- | of the context, so it makes sense to have a dedicated type.
-- |
-- | There is also a `Ctx` type that includes binders on each variable in
-- | context and includes global definitions (in the core types module).
{-# LANGUAGE QuantifiedConstraints #-}
module Pudding.Types.Stack where

import Control.DeepSeq (NFData)
import Control.Exception (assert)
import Control.Lens (Iso, iso, withIso, review)
import qualified Data.RAList as RAL
import Data.RAList (RAList)
import GHC.Generics (Generic)
import Prettyprinter (Pretty)
import Data.Monoid (Dual(Dual, getDual))
import Control.Applicative.Backwards (Backwards(Backwards, forwards))
import Data.Foldable (foldl', foldr', toList)
import qualified Data.Vector as Vector
import qualified Data.Aeson as AE
import qualified Prettyprinter as Doc
import Data.Text (Text)
import GHC.Stack (HasCallStack)
import qualified Control.Lens as Lens

-- | Finite mapping of indices `i` to elements `Elem`
class StackLike c where
  type Elem c

  infixr 8 @@
  (@@) :: HasCallStack => ToIndex i => c -> i -> Elem c

  size :: c -> Int

  nil :: c
  push' :: c -> Elem c -> c
  pop :: c -> Maybe (c, Elem c)

class (Traversable f, forall t. StackLike (f t)) => StackFunctor f where
  mapWithLevel :: ((Level, Index) -> x -> y) -> (f x -> f y)
  toLevels :: f x -> f Level
  toLevels = mapWithLevel \(lvl, _) _ -> lvl
  toIndices :: f x -> f Index
  toIndices = mapWithLevel \(_, idx) _ -> idx

push :: StackLike c => Elem c -> c -> (Level, c)
push e c = (Level (size c), push' c e)

infixl 5 :>
pattern (:>) :: StackLike c => c -> Elem c -> c
pattern (:>) xs x <- (pop -> Just (xs, x)) where
  (:>) xs x = push' xs x

pattern Nil :: StackLike c => c
pattern Nil <- (pop -> Nothing) where
  Nil = nil

{-# COMPLETE (:>), Nil #-}

infixr 8 @@?
(@@?) :: StackLike c => ToIndex i => c -> i -> Maybe (Elem c)
s @@? (index s -> Index i) =
  if 0 <= i && i < size s then Just (s @@ Index i) else Nothing

-- Slightly silly instance for when we only care about the term depth
instance StackLike Int where
  type Elem Int = ()
  _ @@ _ = ()
  size = id
  nil = 0
  push' i _ = i + 1
  pop 0 = Nothing
  pop n = Just (n - 1, ())

instance StackLike (Vector.Vector t) where
  type Elem (Vector.Vector t) = t
  v @@ i = v Vector.! case level v (index v i) of Level lvl -> lvl
  size = Vector.length
  nil = Vector.empty
  push' = Vector.snoc
  pop = Vector.unsnoc

instance StackFunctor Vector.Vector where
  mapWithLevel f v = Vector.imap (\i -> f (Level i, index v (Level i))) v

-- DeBruijn index: 0 is the most recently bound variable (inner scope). Useful
-- for syntax manipulation: closed terms have well-defined semantics with
-- `Index`.
newtype Index = Index Int
  deriving (Eq, Ord, Show, Generic)
  deriving newtype (Pretty, NFData, AE.ToJSON, AE.FromJSON)

class ToIndex i where
  index :: HasCallStack => StackLike c => c -> i -> Index

instance ToIndex Index where
  index c ix@(Index i) = assert (0 <= i && i < size c) ix

instance ToIndex Int where
  index c i = assert (0 <= i && i < size c) (Index i)

instance ToIndex Word where
  index c = index c . fromIntegral @Word @Int

instance ToIndex Level where
  index c (Level lvl) = index c ((size c - 1) - lvl)

-- DeBruijn level: 0 is the first bound variable (outer scope). Used for
-- evaluation because they behave like variable names (they do not change once
-- introduced, unlike indices which would require shifting).
newtype Level = Level Int
  deriving (Eq, Ord, Show, Generic)
  deriving newtype (Pretty, NFData, AE.ToJSON, AE.FromJSON)

class ToLevel l where
  level :: HasCallStack => StackLike c => c -> l -> Level

instance ToLevel Level where
  level c lv@(Level l) = assert (0 <= l && l < size c) lv

instance ToLevel Int where
  level c l = assert (0 <= l && l < size c) (Level l)

instance ToLevel Word where
  level c = level c . fromIntegral @Word @Int

instance ToLevel Index where
  level c (Index idx) = level c ((size c - 1) - idx)

-- | A stack-shaped context. New elements, corresponding to inner binders, are
-- | added on the right. DeBruijn indicies index from the right; levels index
-- | from the left. The internal representation is stored right-to-left to allow
-- | snoc semantics.
data Stack a = Stack !Int !(RAList a)
  deriving (Functor, Generic, NFData)

instance AE.ToJSON a => AE.ToJSON (Stack a) where
  toJSON = AE.toJSON . Lens.view (Lens.from stack)
instance AE.FromJSON a => AE.FromJSON (Stack a) where
  parseJSON = fmap (Lens.view stack) . AE.parseJSON

instance Foldable Stack where
  foldMap :: Monoid m => (a -> m) -> Stack a -> m
  foldMap f (Stack _ items) = getDual $ foldMap (Dual . f) items

  length = size
  null = (== 0) . size
  toList = review stack

  foldl f b (Stack _ items) = foldr (flip f) b items
  foldr f b (Stack _ items) = foldl (flip f) b items

  foldl' f b (Stack _ items) = foldr' (flip f) b items
  foldr' f b (Stack _ items) = foldl' (flip f) b items

instance Traversable Stack where
  traverse :: Applicative f => (a -> f b) -> Stack a -> f (Stack b)
  traverse f (Stack sz items) = Stack sz <$> forwards (traverse (Backwards . f) items)

instance StackLike (Stack a) where
  type Elem (Stack a) = a

  s@(Stack sz elems) @@ ix = case index s ix of
    Index i -> assert (0 <= i && i < sz) (elems RAL.! i)

  size (Stack sz _) = sz

  nil = Stack 0 RAL.empty

  push' (Stack sz elems) x = Stack (1 + sz) (RAL.cons x elems)

  pop (Stack sz elems) = do
    (x, xs) <- RAL.uncons elems
    return (Stack (sz - 1) xs, x)

instance StackFunctor Stack where
  mapWithLevel f (Stack sz elems) = Stack sz
    (RAL.imap (\i -> f (level sz (Index i), Index i)) elems)

-- | Construct a stack, `head` being the outermost binder
stack :: Iso [a] [b] (Stack a) (Stack b)
stack = withIso rstack \fl tl -> iso (fl . reverse) (reverse . tl)
  -- `reversed . rstack` is morally correct but the monomorphization of the
  -- underlying `reverse` breaks heterogeneous optics.

-- | Construct a stack, `head` being the innermost binder
rstack :: Iso [a] [b] (Stack a) (Stack b)
rstack = iso
  (\xs -> let elems = RAL.fromList xs in Stack (RAL.length elems) elems)
  (\(Stack _ elems) -> RAL.toList elems)

fromFoldable :: Foldable f => f a -> Stack a
fromFoldable = foldl' (:>) Nil


-- | Either a de Bruijn Level or Index
data VariableDB
  = PlainVar
  | DBIndex !Word
  | DBLevel !Word
  deriving (Eq, Ord, Show, Generic, NFData, AE.ToJSON, AE.FromJSON)

instance Doc.Pretty VariableDB where
  pretty = \case
    PlainVar -> mempty
    DBIndex i -> Doc.pretty @Text "@^" <> Doc.pretty i
    DBLevel l -> Doc.pretty @Text "@_" <> Doc.pretty l

instance ToIndex VariableDB where
  index c PlainVar = index c $ Index 0
  index c (DBIndex i) = index c i
  index c (DBLevel l) = index c $ level c l
instance ToLevel VariableDB where
  level c PlainVar = level c $ Index 0
  level c (DBIndex i) = level c $ index c i
  level c (DBLevel l) = level c l
