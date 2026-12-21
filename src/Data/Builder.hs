{-# LANGUAGE AllowAmbiguousTypes, UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}
module Data.Builder where

import Prelude

import Control.Concurrent (newMVar, readMVar, putMVar, takeMVar, MVar)
import GHC.IO.Unsafe (unsafePerformIO, unsafeDupablePerformIO)
import GHC.IO (evaluate)
import Data.Function (on)
import Data.Monoid (Endo(..))
import Data.String (IsString (fromString))
import GHC.IsList (IsList (Item, fromListN, fromList, toList))
import qualified Data.Text.Internal.StrictBuilder as T (toText, fromText, StrictTextBuilder)
import qualified Data.Text.Internal.Builder as T (LazyTextBuilder, toLazyText, fromLazyText)
import qualified Data.Text as T (StrictText)
import qualified Data.Text.Lazy as T (LazyText)
import Data.Bitraversable (bisequence)

-- | This stores a builder `b` that is lazily materialized into a result `r` and
-- | cached. Then a new builder will be produced from `r` if needed.
-- |
-- | This allows doing inspection on `r` at points throughout the builder tree
-- | while still getting fast appends for intermediate results.
data Builder b r = NoBuild | JustBuilt r | MayBuild (MVar (Either b r))

-- | The class that powers the conversions between the builder `b` and the result `r`.
-- |
-- | This should be a section-retract pair: `build . built = id` and `build mempty = noBuild`.
class Monoid b => Builds b r | b -> r where
  build :: b -> r
  built :: r -> b
  -- shared value for `build mempty`
  noBuild :: r
  noBuild = build @b mempty
  -- potentially detect empty values, to send them to `NoBuild`
  cheaplyEmpty :: Either b r -> Bool
  cheaplyEmpty = const False



{-# COMPLETE Built #-}
-- | Pattern synonym for `r` within `Builder r` (materializes when forced).
pattern Built :: forall b r. Builds b r => r -> Builder b r
pattern Built r <- (materialize -> r) where
  Built r = mkBuilder r

{-# COMPLETE Builder #-}
-- | Pattern synonym for `b` within `Builder b`.
pattern Builder :: forall b r. Builds b r => b -> Builder b r
pattern Builder b <- (stayBuilding -> b) where
  Builder b = mayKeepBuilding b


mkBuilder :: forall b r. Builds b r => r -> Builder b r
mkBuilder r
  | cheaplyEmpty (Right r :: Either b r) = NoBuild
  | otherwise = JustBuilt r

mayKeepBuilding :: forall b r. Builds b r => b -> Builder b r
mayKeepBuilding b
  | cheaplyEmpty (Left b) = NoBuild
  | otherwise = keepBuilding b

-- | This constructor always creates an `MVar`.
keepBuilding :: forall b r. b -> Builder b r
keepBuilding b = MayBuild $ unsafeDupablePerformIO $ newMVar $ Left b

stayBuilding :: forall b r. Builds b r => Builder b r -> b
stayBuilding NoBuild = mempty
stayBuilding (JustBuilt r) = built r
stayBuilding (MayBuild v) = unsafePerformIO do
  either id built <$> readMVar v

{-# NOINLINE materialize #-}
materialize :: forall b r. Builds b r => Builder b r -> r
materialize NoBuild = noBuild @b
materialize (JustBuilt r) = r
materialize (MayBuild v) = unsafePerformIO do
  current <- takeMVar v
  r <- case current of
    Right r -> pure r
    Left b -> evaluate $ build b
  r <$ putMVar v (Right r)

unsafeMaterial :: forall b r. Builder b r -> Either b (Maybe r)
unsafeMaterial (MayBuild v) = unsafeDupablePerformIO do
  fmap Just <$> readMVar v
unsafeMaterial NoBuild = Right Nothing
unsafeMaterial (JustBuilt r) = Right (Just r)

unsafeIsBuilt :: forall b r. Builder b r -> Bool
unsafeIsBuilt (MayBuild v) = unsafeDupablePerformIO do
  either (const @_ @b False) (const @_ @r True) <$> readMVar v
unsafeIsBuilt _ = True

buildsNothing :: forall b r. Builds b r => Eq r => Builder b r -> Bool
buildsNothing NoBuild = True
buildsNothing b = noBuild @b == materialize b


instance Builds b r => Monoid (Builder b r) where
  mempty = NoBuild

instance Builds b r => Semigroup (Builder b r) where
  (<>) = mayAppend


mayAppend :: forall b r. Builds b r => Builder b r -> Builder b r -> Builder b r
mayAppend NoBuild m = m
mayAppend m NoBuild = m
mayAppend x y = append x y

{-# NOINLINE append #-}
append :: forall b r. Builds b r => Builder b r -> Builder b r -> Builder b r
append NoBuild m = m
append m NoBuild = m
append x y = MayBuild $! unsafePerformIO do
  newMVar $ Left $ stayBuilding x <> stayBuilding y


instance Builds b r => Builds (Builder b r) r where
  build = materialize
  built = mkBuilder
  noBuild = noBuild @b @r
  cheaplyEmpty = cheaplyEmpty

instance Builds b r => Builds (Maybe b) (Maybe r) where
  build = fmap build
  built = fmap built
  noBuild = Nothing
  cheaplyEmpty = maybe True cheaplyEmpty . bisequence

instance IsString b => IsString (Builder b r) where
  fromString [] = NoBuild
  fromString cs = keepBuilding (fromString cs)

instance (Builds b r, IsList r) => IsList (Builder b r) where
  type Item (Builder b r) = Item r
  fromList = mkBuilder . fromList
  fromListN sz = mkBuilder . fromListN sz
  toList = toList . materialize


instance (Eq r, Builds b r) => Eq (Builder b r) where
  NoBuild == NoBuild = True
  x == y = ((==) `on` materialize) x y
instance (Ord r, Builds b r) => Ord (Builder b r) where
  compare NoBuild NoBuild = EQ
  compare x y = (compare `on` materialize) x y


instance IsString T.StrictTextBuilder where
  fromString = T.fromText . fromString



type TextBuilder = StrictTextBuilder
type StrictTextBuilder = Builder T.StrictTextBuilder T.StrictText
instance Builds T.StrictTextBuilder T.StrictText where
  build = T.toText
  built = T.fromText
  noBuild = mempty
  cheaplyEmpty (Left _) = False
  cheaplyEmpty (Right t) = t == ""

type LazyTextBuilder = Builder T.LazyTextBuilder T.LazyText
instance Builds T.LazyTextBuilder T.LazyText where
  build = T.toLazyText
  built = T.fromLazyText
  noBuild = mempty
  cheaplyEmpty (Left _) = False
  cheaplyEmpty (Right t) = t == ""

type DiffList t = Builder (Endo [t]) [t]
-- | This generalizes the diff list construction (Cayley representation).
instance Monoid m => Builds (Endo m) m where
  build (Endo f) = f mempty
  built m = Endo (m <>)
  noBuild = mempty @m
  cheaplyEmpty _ = False
