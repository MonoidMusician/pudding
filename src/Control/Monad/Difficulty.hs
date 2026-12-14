module Control.Monad.Difficulty where

import Data.Bifunctor (Bifunctor(..))
import Data.Functor ((<&>))
import Data.Void (Void, absurd)

data Difficulty e t = Now t | Later (Difficulty e t) | Shorted e
  deriving (Functor)
data SynChk t r = Generate (t -> r) | Confirm t r
  deriving (Functor)

asNeeded :: Difficulty Void t -> t
asNeeded (Now t) = t
asNeeded (Later t) = asNeeded t
asNeeded (Shorted e) = absurd e

calculable :: Difficulty e t -> Either e t
calculable (Shorted e) = Left e
calculable (Now t) = Right t
calculable (Later t) = calculable t

type ScanningFor e t = SynChk t (Maybe t) -> Difficulty e (Maybe t)

byDifficulty :: [ScanningFor e t] -> ScanningFor e t
byDifficulty = go []
  where
  go []  [] (Confirm _ r) = Now r
  go []  [] (Generate _) = Now Nothing
  go acc [] m = byDifficulty (reverse acc) m
  go acc (hd : tl) m = case hd m of
    Shorted e -> Shorted e
    Now Nothing -> go acc tl m
    Now (Just t) -> go acc tl case m of
      Confirm _ _ -> m
      Generate k -> Confirm t (k t)
    Later deferred -> go (const deferred : acc) tl m

instance Applicative (Difficulty e) where
  pure = Now

  liftA2 f ml mr = case ml of
    Shorted e -> Shorted e
    Now l -> f l <$> mr
    Later l -> case mr of
      Shorted e -> Shorted e
      Now r -> Later (l <&> (`f` r))
      Later r -> Later (liftA2 f l r)

instance Bifunctor Difficulty where
  bimap f _ (Shorted e) = Shorted (f e)
  bimap _ g (Now t) = Now (g t)
  bimap f g (Later t) = Later (bimap f g t)
