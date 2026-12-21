module Control.Monad.Priority where

import Prelude

import Pudding.Types.Base (type (@::))
import Data.List.NonEmpty (NonEmpty((:|)))
import qualified Data.Set as Set
import Data.Function ((&), on)
import Data.Functor ((<&>))
import Data.Foldable as TF (Foldable(sum, toList))
import Data.Vector (Vector)
import qualified Data.Vector as Vector
import Control.Monad (join)
import qualified Data.List.NonEmpty as NonEmpty
import Data.Coerce (coerce)
import Control.Monad.State.Class (get, put)
import Control.Monad.Trans.State.Strict (evalStateT)
import Control.Monad.Trans (lift)
import qualified Data.List as List
import Control.Applicative (Alternative(..))
import Witherable (Filterable (mapMaybe))

-- Prioritized options
newtype PrioOpts t = PrioOpts [NonEmpty t]
  deriving (Functor)
-- Convolved priority
newtype ConvPrio t = ConvPrio [NonEmpty t]
  deriving (Functor)

instance Show t => Show (PrioOpts t) where
  show (PrioOpts levels) = "PrioOpts (" <> List.intercalate " >> " levels' <> ")"
    where
    levels' = show . toList <$> levels

instance Show t => Show (ConvPrio t) where
  show (ConvPrio levels) = "ConvPrio (" <> List.intercalate " >> " levels' <> ")"
    where
    levels' = show . toList <$> levels

instance Ord t => Eq (PrioOpts t) where x == y = compare x y == EQ
instance Ord t => Eq (ConvPrio t) where x == y = compare x y == EQ

deriving instance Ord t => Ord (PrioOpts t)
-- instance Ord t => Ord (PrioOpts t) where
--   compare = compare `on` (fmap (Set.fromList . toList) . runPrioOpts)
instance Ord t => Ord (ConvPrio t) where
  compare = compare `on` (fmap (Set.fromList . toList) . runConvPrio)

instance Filterable PrioOpts where
  mapMaybe f (PrioOpts t) = PrioOpts $
    mapMaybe (NonEmpty.nonEmpty . mapMaybe f . toList) t
instance Filterable ConvPrio where
  mapMaybe f (ConvPrio t) = ConvPrio $
    mapMaybe (NonEmpty.nonEmpty . mapMaybe f . toList) t


-- the head has total priority over the tail
mkPrios :: [PrioOpts t] -> PrioOpts t
mkPrios prios = PrioOpts $ prios >>= runPrioOpts

-- zip by priority
mkOpts :: [PrioOpts t] -> PrioOpts t
mkOpts = PrioOpts . go . fmap runPrioOpts
  where
  go :: [[NonEmpty t]] -> [NonEmpty t]
  go [] = []
  go opts =
    let
      -- gather the highest priority and the remaining priorities
      -- of each option (dropping if empty)
      (levelOpts, opts') = unzip $ mapMaybe List.uncons $ opts
      -- flatten the gathered options
      level = join <$> NonEmpty.nonEmpty levelOpts
    in maybe id (:) level $ go opts'

knockouts :: forall t s.
  -- "transitively" @:: Bool ->
  "summarize" @:: (t -> s) ->
  ("wins" @:: (t, s) -> "loses" @:: (t, s) -> Bool) ->
  PrioOpts t -> PrioOpts t
knockouts summ cmp = PrioOpts . fmap (knockout summ cmp) . runPrioOpts

knockout :: forall t s.
  -- "transitively" @:: Bool ->
  "summarize" @:: (t -> s) ->
  ("wins" @:: (t, s) -> "loses" @:: (t, s) -> Bool) ->
  NonEmpty t -> NonEmpty t
knockout summ cmp = fmap fst . knockknock . fmap \t -> (t, summ t)
  where
  knockknock :: NonEmpty (t, s) -> NonEmpty (t, s)
  knockknock single@(_ :| []) = single
  knockknock (hd :| tl@(tlhd : tltl)) =
    if any (`cmp` hd) tl
      then knockknock (tlhd :| tltl)
      else hd :| knock (List.filter (not . cmp hd) tl)
  knock :: [(t, s)] -> [(t, s)]
  knock [] = []
  knock single@[_] = single
  knock (hd : tl) = toList $ knockknock (hd :| tl)

knockout_ :: forall t s.
  -- "transitively" @:: Bool ->
  "summarize" @:: (t -> s) ->
  ("wins" @:: (t, s) -> "loses" @:: (t, s) -> Bool) ->
  [t] -> [t]
knockout_ _ _ [] = []
knockout_ summ cmp (t : ts) = toList $ knockout summ cmp (t :| ts)


-- Get the top priority options
topPriority :: PrioOpts t -> [t]
topPriority (PrioOpts (topLevel : _)) = toList topLevel
topPriority _ = []

runPrioOpts :: PrioOpts t -> [NonEmpty t]
runPrioOpts = coerce

runConvPrio :: ConvPrio t -> [NonEmpty t]
runConvPrio = coerce


-- Lexicographic priority: prefer the first priority on the left
instance Applicative PrioOpts where
  pure = PrioOpts . pure . pure
  liftA2 f xs ys = do
    x <- xs
    f x <$> ys
instance Monad PrioOpts where
  (>>=) :: forall i o. PrioOpts i -> (i -> PrioOpts o) -> PrioOpts o
  (PrioOpts levels) >>= f = PrioOpts do
    options <- levels
    -- Each option at this level gives rise to their own priority computation,
    -- which are given equally weighted priority (not lexicographic!), with the
    -- ordinary ordering of options also kept.
    runPrioOpts $ mkOpts $ toList $ f <$> options
instance Alternative PrioOpts where
  empty = mkOpts []
  x <|> y = mkOpts [x, y]

-- Convolved priority: weight all priorities in a computation equally
instance Applicative ConvPrio where
  pure = ConvPrio . pure . pure

  liftA2 f (ConvPrio xss) (ConvPrio yss) =
    convolve (liftA2 f) (Vector.fromList xss) (Vector.fromList yss)

-- f (xs ! i) (ys ! j) \subseteq (convolve f xs ys) ! (i + j)
convolve :: (x -> y -> NonEmpty z) -> Vector x -> Vector y -> ConvPrio z
convolve _ xs ys | null xs || null ys = ConvPrio []
convolve f xs ys = ConvPrio $ [0 .. (length xs + length ys - 2)] <&>
  NonEmpty.fromList . \s -> do
    let lower = max 0 (s - (length ys - 1))
    let upper = min s (length xs - 1)
    i <- [lower .. upper]
    j <- [s - i]
    -- i + j == s
    toList $ f (xs Vector.! i) (ys Vector.! j)

convolves ::
  ("items" @:: Vector x -> "options" @:: NonEmpty y) ->
  ("items" @:: Vector) (("prios" @:: Vector) x) ->
  "prios" @:: ["options" @:: NonEmpty y]
convolves _ tss | any null tss = []
convolves f tss = do
  -- sum of lengths
  let lengths = TF.sum (length <$> tss)
  -- maximum sum of indices
  let maxsum = lengths - length tss
  total <- [0 .. maxsum]
  pure do
    ixes <- (total, maxsum) & evalStateT do
      tss & Vector.imapM \_ ts -> do
        -- desired sum, maximum sum that can be produced
        (ds, ms) <- get
        let
          -- maximal index for this item
          !ms0 = length ts - 1
          -- maximum sum the *tail* can produce
          !ms' = ms - ms0
          -- minimum value for `j`
          !lower = max 0 (ds - ms')
          -- maximum value for `j`
          !upper = min ds ms0
        !j <- lift $ NonEmpty.fromList [lower .. upper]
        let !ds' = ds - j
        put (ds', ms')
        pure j
    f (Vector.zipWith (Vector.!) tss ixes)
