{-# LANGUAGE RecordWildCards #-}
module Pudding.Surface.Operators where

import Prelude

import Pudding.Surface.Parser (CST(..), PartOfSpeech(..))
import Pudding.Types.Base (Plicit(..), Fresh (Fresh), type (@::), Assoc(..), Fixity(..))
import Data.List.NonEmpty (NonEmpty((:|)))
import Data.Map (Map)
import Data.Text (Text)
import qualified Data.Map as Map
import qualified Pudding.Surface.Lexer as L
import Pudding.Semantics.Universes.Consistency ( PartialComparison(..), Lattice, Solver, lattice )
import qualified Pudding.Semantics.Universes.Consistency as Solver
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Function ((&), on)
import Data.Functor ((<&>))
import Data.Foldable as TF
import Data.Vector (Vector)
import Data.Maybe (fromMaybe, mapMaybe, maybeToList)
import qualified Data.Vector as Vector
import Control.Monad (join, ap, guard)
import qualified Data.List.NonEmpty as NonEmpty
import Data.Coerce (coerce)
import Control.Monad.State.Class (get, put)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, modify', execState, evalState)
import Control.Monad.Trans (lift)
import Data.Traversable (for)
import qualified Data.List as List
import Control.Arrow (Arrow(first, second))
import qualified Data.IntMap.Monoidal.Strict as MonIntMap
import qualified Data.IntSet as IntSet
import Control.Applicative (Alternative(..))
import Data.Bifunctor (Bifunctor(bimap))
import Pudding.Types.Monads (evalFreshT, FreshT, FreshM, Freshener (freshen), evalFreshM)
import Control.Monad.Trans.Reader (ReaderT(runReaderT), ask)
import Pudding.Core.Types (Stack, pattern Nil, pattern (:>), stack)
import Data.IntSet (IntSet)
import Data.IntMap.Monoidal.Strict (MonoidalIntMap)
import Data.Semigroup (First (First))
import qualified Data.IntMap.Monoidal.Strict as MIM
import Control.Lens (review)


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

knockout :: forall t s.
  -- "transitively" @:: Bool ->
  "summarize" @:: (t -> s) ->
  ("wins" @:: (t, s) -> "loses" @:: (t, s) -> Bool) ->
  PrioOpts t -> PrioOpts t
knockout summ cmp = PrioOpts . fmap (fmap fst . knockknock . fmap \t -> (t, summ t)) . runPrioOpts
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






-- A basic way to initialize precedence information
type PrecInfo =
  ( "operators" @:: [(L.NameForm, Assoc)]
  , ["prec chain" @:: [Either Text L.NameForm]]
  )

-- | A table of all the precedence information required for efficient operator parsing.
data PrecTable prec = PrecTable
  -- A poset solver for precedences
  { ptSolver :: Solver
  -- Precedence and associativity of each operator
  , ptTable :: Map L.NameForm (prec, Assoc)
  -- Named precedence levels
  , ptNamed :: Map Text prec
  -- Precedence bounds for each individual operator
  , ptBounds :: Map Text (PBounds prec)
  -- Fixity for each individual operator
  , ptFixity :: ("prefix" @:: Set Text, "infix" @:: Set Text, "postfix" @:: Set Text)
  -- A Trie of all phrases
  , ptPhrases :: PhraseTrie prec
  }
-- TODO: need an efficient way to combine this all to handle import resolution

-- Live precedence (subject to change)
type PrecLive = PrecTable Fresh
-- Frozen precedence (can be compared without lookups)
type PrecFrozen = PrecTable Lattice

buildPrecTable :: PrecInfo -> (PrecLive, PrecFrozen)
buildPrecTable (operators, chains) = (liveTable, precFreeze liveTable)
  where
  liveTable :: PrecLive
  liveTable = evalFreshM $ (Solver.base, Map.empty) & evalStateT building

  building :: StateT (Solver, Map Text Fresh) FreshM PrecLive
  building = do
    -- First assign a Fresh to each operator
    -- TODO: validate that they are unique?
    !ptTable <- Map.fromList <$> for operators \(name, fixity) -> do
      which <- freshen
      pure (name, (which, fixity))
    -- Provide this table; add each relation to the solver
    runReaderT (for_ chains addChain) ptTable
    -- Now the solver is finalized
    (!ptSolver, !ptNamed) <- get
    let
      -- Build the trie (straightforward)
      ptPhrases = buildTrie $ Map.toList ptTable
      -- Record the possible fixity of each individual operator
      ptFixity = operators & TF.foldMap \(op, _) ->
        phrasing op & TF.foldMap \case
          (part, Prefix) -> (Set.singleton part, Set.empty, Set.empty)
          (part, Infix) -> (Set.empty, Set.singleton part, Set.empty)
          (part, Postfix) -> (Set.empty, Set.empty, Set.singleton part)
      -- Track lower and upper bounds for each individual operator
      ptBounds = Map.empty & execState do
        for_ (Map.toList ptTable) \(op, (which, _)) ->
          for_ (phrasing op) \(part, _) ->
            modify' $ Map.insertWith (pbounds cmp) part (pbound which)
      cmp x y = case Solver.compareIn (x, y) ptSolver of
        Just (_, rel, _) -> rel
        Nothing -> PosetUN
    pure $ PrecTable {..}

  addChain (x : y : zs) = do
    x' <- lookupLevel x
    y' <- lookupLevel y
    (solver, named) <- get
    solver' <- case Solver.relate (x', Solver.LessThanEqual, y') solver of
      Nothing -> error "solver failed"
      Just !s -> pure s
    put (solver', named)
    addChain (y : zs)
  addChain _ = pure ()

  lookupLevel (Left name) = do
    (solver, named) <- get
    case Map.lookup name named of
      Just v -> pure v
      Nothing -> do
        v <- freshen
        v <$ put (solver, Map.insert name v named)
  lookupLevel (Right op) = do
    tbl <- ask
    pure $ fst $ tbl Map.! op

-- Freeze precedence levels, looking up their current `Lattice` value
-- for quick comparisons
precFreeze :: PrecLive -> PrecFrozen
precFreeze pt@(PrecTable { ptSolver = solver }) = PrecTable
  { ptSolver = solver
  , ptTable = first frz <$> ptTable pt
  , ptNamed = frz <$> ptNamed pt
  , ptBounds = pbounds lattice mempty . pb <$> ptBounds pt
  , ptFixity = ptFixity pt
  , ptPhrases = freezeTrie $ ptPhrases pt
  }
  where
  frz v = Solver.lookup v solver
    & fromMaybe (error "Missing from solver")
  pb (x, y) = (Set.map frz x, Set.map frz y)

  freezeTrie :: PhraseTrie Fresh -> PhraseTrie Lattice
  freezeTrie = fmap (fmap (second (first frz)))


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

-- | A basic trie, with an ID for each node, a possibly a value at each location,
-- | and more tries nested below each key.
data Trie k v = Trie !Fresh (Map k (Maybe v, Trie k v))
  deriving (Functor)

-- | This is the info that we get about the phrase: the fully resolved name,
-- | its actual precedence (in the partial order/lattice), and its associativity.
type PhraseInfo = (L.NameForm, (Lattice, Assoc))
-- | The trie for phrases, with that info at each leaf, indexed by operator
-- | text and fixity (yes, fixity is decided ahead of time).
type PhraseTrie prec = Trie (Text, Fixity) [(L.NameForm, (prec, Assoc))]

-- | Build a trie from the basic table of the operators.
buildTrie ::
  [(L.NameForm, (prec, Assoc))] ->
  PhraseTrie prec
buildTrie operators = snd $ foldr addToTrie
  (1, Trie (Fresh 0) Map.empty) operators

-- | Extract the individual operators from a phrase, with their position
-- | (prefix, infix, or postfix).
phrasing :: L.NameForm -> [(Text, Fixity)]
phrasing = \case
  L.PlainName _ _ -> []
  L.CompoundName _ _ -> []
  L.OperatorName _qual pre mid aft ->
    (toList pre <&> (, Prefix)) <> (mid <&> (, Infix)) <> (toList aft <&> (, Postfix))
  L.DistfixPhrase _qual pre mid aft ->
    (toList pre <&> (, Prefix)) <> (mid <&> (, Infix)) <> (toList aft <&> (, Postfix))

addToTrie :: (L.NameForm, (prec, Assoc)) -> (Int, PhraseTrie prec) -> (Int, PhraseTrie prec)
addToTrie info@(phrase, _) (z, trie) =
  (z + length parts, go (zip [z..] parts) trie)
  where
  parts :: [(Text, Fixity)]
  parts = phrasing phrase

  ensure :: forall t. t -> (t -> t) -> Maybe t -> Maybe t
  ensure v f = Just . f . fromMaybe v

  insert (i, k) f (Trie x spots) = Trie x $ spots
    & Map.alter (ensure (Nothing, Trie (Fresh i) Map.empty) f) k

  go [] = id
  go [k]      = insert k $ first (ensure [] (info :))
  go (k : ks) = insert k $ second (go ks)



type Prior = Stack (Opts Phrased)
type Fragment = Sequ (Opts Phrased)
-- | A fully resolved phrase, with a resolved operator, a list of all of the
-- | positions of operators, and children indexed by the position that they start at.
data Phrased = Phrased
  ("phrase info" @:: (L.NameForm, (Lattice, Assoc)))
  ("op positions" @:: IntSet)
  ("children" @:: Map Int Fragment)
-- | A phrase in progress
data Phrasing = Phrasing
  -- it has some items accumulated prior to it
  { phrPrior :: Prior
  -- a suspended phrase (the parent of this one), with its position in the trie saved
  -- (that is, the operators that it can continue with)
  , phrSuspended :: !(Maybe (Phrasings, PhraseTrie Lattice))
  -- positions of the operators that this phrase includes directly
  , phrPositions :: !IntSet
  -- children, indexed by the position that they start at
  , phrChildren :: !(Map Int Fragment)
  }
-- Several options for what the phrasing can be
type Phrasings = Opts Phrasing

startPhrase :: Prior -> Phrasing
startPhrase prior = Phrasing
  { phrPrior = prior
  , phrSuspended = Nothing
  , phrPositions = IntSet.empty
  , phrChildren = Map.empty
  }

-- | Close a phrase off by saying what operator it has resolved to. If
-- | `phrSuspended` is empty, it resolves to a `Prior` (a `Fragment` being
-- | built as a snoc list), else it becomes a child of an active phrasing
-- | at another point in the trie.
-- |
-- | Call `continuePhrase` first.
closePhrase :: Phrasings -> Opts PhraseInfo ->
  Opts (Either Prior (Phrasings, PhraseTrie Lattice))
closePhrase _ [] = []
closePhrase phrs infos = phrs <&> \(Phrasing {..}) ->
  let
    i = maybe (error "empty set") fst $ IntSet.minView phrPositions
    theseOptions = infos <&> \info -> Phrased info phrPositions phrChildren
    thisFragment = phrPrior :> theseOptions
  in case phrSuspended of
    Nothing -> Left thisFragment
    Just (options, savedTrie) ->
      Right
        ( options <&> \nextLevel@(Phrasing { phrChildren = opportunity }) ->
            nextLevel
              { phrChildren = Map.insert i (toList thisFragment) opportunity }
        , savedTrie
        )

-- | Add the location to the phrase.
continuePhrase :: Phrasings -> Int -> Phrasings
continuePhrase phrs loc = phrs <&>
  \phr -> phr { phrPositions = IntSet.insert loc $ phrPositions phr }

-- | Suspend a phrasing, starting a child node (which will need to have higher
-- | precedence in the end, but it is not worth it to determine that up front).
suspendPhrase :: Phrasings -> PhraseTrie Lattice -> Phrasing
suspendPhrase suspend saveTrie = Phrasing
  { phrPrior = Nil
  , phrSuspended = Just (suspend, saveTrie)
  , phrPositions = IntSet.empty
  , phrChildren = Map.empty
  }





type Opts = []
type Sequ = []

gatherPhrases ::
  PhraseTrie Lattice ->
  "to parse" @:: [(Text, Fixity)] ->
  Sequ (Opts Fragment)
gatherPhrases root@(Trie (Fresh i) _) toParse =
  gatheringPhrases root 0 (MIM.singleton i ([startPhrase Nil], First root)) toParse

-- We see a bunch of operators at precedence level that we cannot distinguish
-- off the bat. This gathers mixfix/distfix operators into their resolved
-- forms, covering all possibilities that will cover the given operators.
gatheringPhrases ::
  -- the root Trie
  "root" @:: PhraseTrie Lattice ->
  Int ->
  -- a map from position in the Trie, as marked by its Fresh id,
  -- to progress in a phrase (all that are stopped at that point),
  -- so that each trie is only tried once (heh heh)
  MonoidalIntMap (Phrasings, First (PhraseTrie Lattice)) ->
  -- this is the operators to parse
  "to parse" @:: [(Text, Fixity)] ->
  Sequ (Opts Fragment)
gatheringPhrases _ !_ progress _ | null progress = [[]]
gatheringPhrases _ !_ _ _EOF@[] = []
gatheringPhrases root !loc progress (thisOp : more) = do
  let
    fromRoot phrs = fromTrie phrs root
    fromTrie (phrs :: Phrasings) trie@(Trie (Fresh i) _) =
      -- index by the id of the Trie
      MIM.singleton i (phrs, First trie)
    fromTrieAndRoot (phrs :: Phrasings) trie =
      fromTrie phrs trie <> fromRoot [suspendPhrase phrs trie]
    -- We accumulate in two categories: finished phrases and
    (stopped, progressed) = progress & foldMap \(prePhr, First (Trie _ dict)) ->
      -- Look up this operator part in the trie ...
      case Map.lookup (thisOp :: (Text, Fixity)) dict of
        Nothing -> mempty
        -- ... which gives us a list of matching operators,
        Just (couldStop, keepGoing) -> TF.fold
          let phr = continuePhrase prePhr loc in
          [ closePhrase phr (fromMaybe [] couldStop) & foldMap \case
              -- Stopping here finishes all pending phrases
              Left ejected -> ([ejected], mempty)
              -- We finish a subphrase and continue, either with another child or with the parent
              Right (continuing, fromWhere) ->
                (mempty, fromTrieAndRoot continuing fromWhere)
          -- We can continue the current phrase, or we can suspend it and start a child phrase
          , ([], fromTrieAndRoot phr keepGoing)
          ]
  if null progressed
    then
      -- If everything has resolved so far, then we can segment it as its own
      -- prefix on the sequence: ambiguity can be resolved independently
      (stopped <&> toList) :
        gatheringPhrases root (loc+1) (fromRoot [startPhrase Nil]) more
    else
      gatheringPhrases root (loc+1) (progressed <> fromRoot (stopped <&> startPhrase)) more

-- phrasePreference


-- resolvePrec :: PrecFrozen -> Vector (PartOfSpeech CST) -> AppTree CST
-- resolvePrec table sentence = do
--   _
--   where
--   tiers :: Pair Int -> _
--   tiers (start, stop) = Vector.slice

