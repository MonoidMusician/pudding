module Pudding.Surface.Operators where

import Prelude

import Pudding.Surface.Parser (CST(..), PartOfSpeech(..))
import Pudding.Types.Base (type (@::))
import Pudding.Core.Types (Plicit(..), Fresh)
import Data.List.NonEmpty (NonEmpty((:|)))
import Data.Map (Map)
import Data.Text (Text)
import qualified Data.Map as Map
import qualified Pudding.Surface.Lexer as L
import Pudding.Semantics.Universes.Consistency
import Pudding.Semantics.Universes.Consistency as Solver
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Function ((&), on)
import Data.Functor ((<&>))
import Data.Foldable as TF
import Data.Vector (Vector)
import Data.Pair (Pair)
import Data.Maybe (fromMaybe, mapMaybe, maybeToList)
import qualified Data.Vector as Vector
import Control.Monad (join, ap, guard)
import qualified Data.List.NonEmpty as NonEmpty
import Data.Coerce (coerce)
import Control.Monad.Trans.State.Strict (StateT(runStateT), get, put, evalStateT)
import Control.Monad.Trans (lift)
import Data.Traversable (for)
import qualified Data.List as List
import qualified Control.DeepSeq as DeepSeq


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

knockout :: forall t.
  -- "transitively" @:: Bool ->
  ("wins" @:: t -> "loses" @:: t -> Bool) ->
  PrioOpts t -> PrioOpts t
knockout cmp = PrioOpts . fmap knockknock . runPrioOpts
  where
  knockknock :: NonEmpty t -> NonEmpty t
  knockknock single@(_ :| []) = single
  knockknock (hd :| tl@(tlhd : tltl)) =
    if any (`cmp` hd) tl
      then knockknock (tlhd :| tltl)
      else hd :| knock (List.filter (not . cmp hd) tl)
  knock :: [t] -> [t]
  knock [] = []
  knock single@[_] = single
  knock (hd : tl) = NonEmpty.toList $ knockknock (hd :| tl)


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
    --
    -- It is pretty standard to have some kind of traversal operation to act
    -- as a "distributive law" for monads.
    -- if False then do
    --   let ConvPrio levels' = traverse (coerce . f) options
    --   join <$> levels'
    -- else do
    --   let continuations = Vector.fromList (Vector.fromList . runPrioOpts . f <$> toList options)
    --   convolves (join . NonEmpty.fromList . toList) continuations
    runPrioOpts $ mkOpts $ toList $ f <$> options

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
    NonEmpty.toList $ f (xs Vector.! i) (ys Vector.! j)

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





-- Minimal and maximal elements for a subset of a poset.
type PBounds prec = ("lower" @:: Set prec, "upper" @:: Set prec)
type FBounds = PBounds Fresh
type LBounds = PBounds Lattice

pbound :: prec -> PBounds prec
pbound p = (Set.singleton p, Set.singleton p)

pbounds :: Ord prec => (prec -> prec -> PartialComparison) -> PBounds prec -> PBounds prec -> PBounds prec
pbounds cmp (lowerL, upperL) (lowerR, upperR) = (lowerU, upperU)
  where
  lowerU = trim (Set.union lowerL lowerR) \o s -> cmp o s == PosetLE
  upperU = trim (Set.union upperL upperR) \o s -> cmp o s == PosetGE

  trim es p = es & Set.filter \e0 ->
    es & TF.any \e1 -> p e1 e0

lbounds :: LBounds -> LBounds -> LBounds
lbounds = pbounds lattice


lble :: LBounds -> LBounds -> Bool
lble (_, upper) (lower, _) =
  upper & TF.all \b0 ->
  lower & TF.all \b1 ->
    lattice b0 b1 == PosetLE

lbcmp :: LBounds -> LBounds -> PartialComparison
lbcmp x y = case (lble x y, lble y x) of
  (True, True)   -> PosetEQ -- ??
  (False, False) -> PosetUN -- ??
  (True, False)  -> PosetLE
  (False, True)  -> PosetGE

bubble :: [LBounds] -> LBounds -> [LBounds]
bubble [] bd = [bd]
bubble (bd0 : bds) new =
  case (lble new bd0, lble bd0 new) of
    -- new <= bd0 <= bds...
    (True, False) -> new : bd0 : bds
    -- bd0 <= new && bd0 <= bds...
    (False, True) -> bd0 : bubble bds new
    -- merge at least these bubbles, plus others they are not ordered against
    _ -> bubble bds (lbounds bd0 new)

-- Organize into bubbles, a chain of precedence groups from low to high
bubbles :: Foldable f => f LBounds -> [LBounds]
bubbles = foldl' bubble []

-- precondition: prec belongs to a bubble in tiers.
-- then, find the bubble it belongs to (the first bubble that dominates it)
precTier :: [LBounds] -> LBounds -> Maybe Int
precTier tiers (_, precs)
  | Set.null precs = Nothing
  | prec <- Set.findMin precs =
    tiers & List.findIndex \(_, tier) ->
      any (\t -> lattice prec t `elem` [PosetLE, PosetEQ]) tier



data PrecTable prec = PrecTable
  { ptSolver :: Solver
  , ptTable :: Map L.NameForm prec
  , ptBounds :: Map Text (PBounds prec)
  , ptFixity :: ("prefix" @:: Set Text, "infix" @:: Set Text, "postfix" @:: Set Text)
  }

type PrecLive = PrecTable Fresh
type PrecFrozen = PrecTable Lattice

precFreeze :: PrecLive -> PrecFrozen
precFreeze pt@(PrecTable { ptSolver = solver }) = PrecTable
  { ptSolver = solver
  , ptTable = frz <$> ptTable pt
  , ptBounds = pbounds lattice mempty . pb <$> ptBounds pt
  , ptFixity = ptFixity pt
  }
  where
  frz v = Solver.lookup v solver
    & fromMaybe (error "Missing from solver")
  pb (x, y) = (Set.map frz x, Set.map frz y)


data AppTree t = AppTree t [(Plicit, AppTree t)]

-- Implicits either become directly attached, to a function or operator, or
-- become like ordinary application nodes

{-
chooseFixity
  organizeImplicits
  addFunApps
  tiers
gatherPhrases
phrasePreference
discountBadPrec
-}



data Fixity = Prefix | Infix | Postfix

data Thingy
  = Op Fixity L.OpForm
  | Gathered CST [(Plicit, CST)]

classifyOp :: PrecFrozen -> L.OpForm -> PrioOpts Fixity
classifyOp _  (L.DistPrefix _ _)  = pure Prefix
classifyOp _  (L.DistInfix _ _)   = pure Infix
classifyOp _  (L.DistPostfix _ _) = pure Postfix
-- TODO: narrow if qualified
-- TODO: check phrases and see if other operators occur
classifyOp pt (L.PlainOp qual name) = join $ PrioOpts
  [ mk inf Infix, mk pref Prefix <> mk postf Postfix ]
  where
  mk names v = pure @NonEmpty
    if Set.member name names
      then pure v
      else PrioOpts []
  (pref, inf, postf) = ptFixity pt

-- chooseFixity :: PrecFrozen -> [PartOfSpeech CST] -> [[Thingy]]
-- chooseFixity pt = traverse \case
--   SOp





-- resolvePrec :: PrecFrozen -> Vector (PartOfSpeech CST) -> AppTree CST
-- resolvePrec table sentence = do
--   _
--   where
--   tiers :: Pair Int -> _
--   tiers (start, stop) = Vector.slice

