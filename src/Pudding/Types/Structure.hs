-- | Functors that are mainly for parse tree structure.
module Pudding.Types.Structure
  ( module Pudding.Types.Structure
  , module Data.Bifunctor
  , module Data.Bitraversable
  , module Data.Bifoldable
  ) where

import Prelude
import Data.Bifunctor (Bifunctor (bimap, first, second))
import Data.Bitraversable (Bitraversable (bitraverse))
import Data.Bifoldable (Bifoldable (bifoldMap, bifoldr))
import GHC.Generics (Generic)
import Control.DeepSeq (NFData)
import Data.Functor.Classes (Eq1, Eq2 (liftEq2), Ord1, Ord2 (liftCompare2))
import Data.Data (Data)
import Data.Foldable1 (Foldable1 (foldMap1))
import qualified Data.Aeson.Types as AE
import Data.Bifoldable1 (Bifoldable1 (bifoldMap1))


data InterList x y
  = InterEnd x
  | InterCons x y (InterList x y)
  deriving (Functor, Foldable, Traversable, Eq, Ord, Eq1, Ord1, Generic, NFData, Data, Show, AE.ToJSON, AE.FromJSON)

data InterList1 x y
  = InterCons1 x y (InterList x y)
  deriving (Functor, Foldable, Traversable, Eq, Ord, Eq1, Ord1, Generic, NFData, Data, Show, AE.ToJSON, AE.FromJSON)

un1InterList :: InterList1 x y -> InterList x y
un1InterList (InterCons1 x y z) = InterCons x y z

data Surround x y = Surround x y x
  deriving (Functor, Foldable, Traversable, Eq, Ord, Eq1, Ord1, Generic, NFData, Data, Show, AE.ToJSON, AE.FromJSON)





instance Monoid x => Monoid (InterList x y) where
  mempty = InterEnd mempty
instance Semigroup x => Semigroup (InterList x y) where
  InterEnd xL <> InterEnd xR = InterEnd (xL <> xR)
  InterEnd xL <> InterCons xR y z = InterCons (xL <> xR) y z
  InterCons x y zL <> zR = InterCons x y (zL <> zR)

instance Bifunctor InterList where
  bimap f g = \case
    InterEnd x -> InterEnd (f x)
    InterCons x y z -> InterCons (f x) (g y) (bimap f g z)

instance Bifoldable InterList where
  bifoldMap f g = \case
    InterEnd x -> f x
    InterCons x y z -> f x <> g y <> bifoldMap f g z
  bifoldr f g e = \case
    InterEnd x -> f x e
    InterCons x y z -> f x (g y (bifoldr f g e z))

instance Bitraversable InterList where
  bitraverse f g = \case
    InterEnd x -> InterEnd <$> f x
    InterCons x y z -> InterCons <$> f x <*> g y <*> bitraverse f g z

instance Eq2 InterList where
  liftEq2 f _ (InterEnd xL) (InterEnd xR) = f xL xR
  liftEq2 f g (InterCons xL yL zL) (InterCons xR yR zR) =
    f xL xR && g yL yR && liftEq2 f g zL zR
  liftEq2 _ _ _ _ = False

instance Ord2 InterList where
  liftCompare2 f _ (InterEnd xL) (InterEnd xR) = f xL xR
  liftCompare2 f g (InterCons xL yL zL) (InterCons xR yR zR) =
    f xL xR <> g yL yR <> liftCompare2 f g zL zR
  liftCompare2 _ _ (InterEnd _) _ = LT
  liftCompare2 _ _ _ (InterEnd _) = GT


instance Semigroup x => Semigroup (InterList1 x y) where
  InterCons1 x y zL <> InterCons1 zR m n = InterCons1 x y (zL <> InterCons zR m n)

instance Bifunctor InterList1 where
  bimap f g = \case
    InterCons1 x y z -> InterCons1 (f x) (g y) (bimap f g z)

instance Bifoldable InterList1 where
  bifoldMap f g = \case
    InterCons1 x y z -> f x <> g y <> bifoldMap f g z
  bifoldr f g e = \case
    InterCons1 x y z -> f x (g y (bifoldr f g e z))

instance Bifoldable1 InterList1 where
  bifoldMap1 f g = \case
    InterCons1 x y (InterEnd z) -> f x <> g y <> f z
    InterCons1 x y (InterCons z m n) -> f x <> g y <> bifoldMap1 f g (InterCons1 z m n)

instance Bitraversable InterList1 where
  bitraverse f g = \case
    InterCons1 x y z -> InterCons1 <$> f x <*> g y <*> bitraverse f g z

instance Eq2 InterList1 where
  liftEq2 f g (InterCons1 xL yL zL) (InterCons1 xR yR zR) =
    f xL xR && g yL yR && liftEq2 f g zL zR

instance Ord2 InterList1 where
  liftCompare2 f g (InterCons1 xL yL zL) (InterCons1 xR yR zR) =
    f xL xR <> g yL yR <> liftCompare2 f g zL zR


instance Bifunctor Surround where
  bimap f g (Surround x y z) = Surround (f x) (g y) (f z)

instance Bifoldable Surround where
  bifoldMap f g (Surround x y z) = f x <> g y <> f z
  bifoldr f g e (Surround x y z) = f x (g y (f z e))

instance Bitraversable Surround where
  bitraverse f g (Surround x y z) =
    Surround <$> f x <*> g y <*> f z

instance Eq2 Surround where
  liftEq2 f g (Surround xL yL zL) (Surround xR yR zR) =
    f xL xR && g yL yR && f zL zR

instance Ord2 Surround where
  liftCompare2 f g (Surround xL yL zL) (Surround xR yR zR) =
    f xL xR <> g yL yR <> f zL zR

instance Foldable1 (Surround x) where
  foldMap1 f (Surround _ y _) = f y

