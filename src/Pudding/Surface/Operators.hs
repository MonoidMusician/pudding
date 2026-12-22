-- | This module is responsible for turning user-defined mixfix and distfix
-- | operators into disambiguated forms.
{-# LANGUAGE RecordWildCards, PartialTypeSignatures, MultiWayIf #-}
module Pudding.Surface.Operators
  ( module Pudding.Surface.Operators
  , module ReExports
  ) where

import Prelude

import Pudding.Surface.Types (CST(..), PartOfSpeech(..), cSentence, onelayerCST, phrasesParts, joinBracketed, rebracketizePhrase, rephrase, bracketAsOp)
import Pudding.Types.Base (Plicit(..), Fresh(..), type (@::), Assoc(..), Fixity(..))
import Data.List.NonEmpty (NonEmpty((:|)))
import Data.Map (Map)
import Data.Text (Text)
import qualified Data.Map as Map
import qualified Pudding.Surface.Lexer as L
import Pudding.Semantics.Universes.Consistency ( PartialComparison(..), Lattice, Solver, lattice )
import qualified Pudding.Semantics.Universes.Consistency as Solver
import Pudding.Semantics.Universes.PBounds
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Function ((&))
import Data.Functor ((<&>))
import Data.Foldable as TF
import Data.Vector (Vector)
import Data.Maybe (fromMaybe, mapMaybe, isNothing)
import qualified Data.Vector as Vector
import Control.Monad (guard, when, (<=<))
import qualified Data.List.NonEmpty as NonEmpty
import Control.Monad.State.Class (get, put)
import Control.Monad.Trans.State.Strict (StateT, evalStateT, modify', execState, evalState)
import Control.Monad.Trans (lift)
import Data.Traversable (for)
import Witherable (catMaybes)
import qualified Data.List as List
import Control.Arrow (Arrow(first, second))
import qualified Data.IntSet as IntSet
import Control.Applicative (Alternative(..))
import Pudding.Types.Monads (FreshM, Freshener (freshen), evalFreshM)
import Control.Monad.Trans.Reader (ReaderT(runReaderT), ask)
import Pudding.Core.Types (Stack, pattern Nil, pattern (:>))
import Data.IntSet (IntSet)
import Data.IntMap.Monoidal.Strict (MonoidalIntMap)
import Data.Semigroup (First (First))
import qualified Data.IntMap.Monoidal.Strict as MIM
import Data.Functor.Identity (Identity(..))
import Control.Monad.Trans.Writer.Strict (WriterT (runWriterT), tell)
import qualified Data.Maybe as Maybe
import Data.Conserve (Conserve(Conserved, Altered), ConserveT (ConserveT), runConserveT, conserve', reconserve)
import Control.Comonad (Comonad(extract))
import Pudding.Surface.DSLs (PrecedenceDSL(..), PrecDesc(..), expandPrecedence)
import qualified Pudding.Surface.DSLs as ReExports (PrecedenceDSL(..), PrecDesc(..))
import Control.Monad.Priority
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.Map.Monoidal.Strict (MonoidalMap)
import qualified Data.Map.Monoidal.Strict as MonMap
import Data.Coerce (coerce)


might :: forall f t. Alternative f => Maybe t -> f t
might Nothing = empty
might (Just t) = pure t



-- | A basic way to initialize precedence information
type PrecInfo =
  ( "operators" @:: [(L.NameForm, Assoc)]
  , "relations" @:: PrecedenceDSL
  )

-- | A table of all the precedence information required for efficient operator parsing.
data PrecTable prec = PrecTable
  -- A poset solver for precedences
  { ptSolver :: Solver
  -- Precedence of function application
  , precApp :: prec
  -- Precedence and associativity of each operator
  , ptTable :: Map L.NameForm (prec, Assoc)
  -- Named precedence levels
  , ptNamed :: Map (Text, Maybe Bool) prec
  -- Precedence bounds for each individual operator
  , ptBounds :: Map Text (PBounds prec)
  -- Fixity for each individual operator
  , ptFixity :: ("prefix" @:: Set Text, "infix" @:: Set Text, "postfix" @:: Set Text)
  , ptBrackety :: MonoidalMap Text (Set (Maybe Fixity))
  -- A Trie of all phrases
  , ptPhrases :: PhraseTrie prec
  }
-- TODO: need an efficient way to combine this all to handle import resolution

-- | Live precedence (subject to change)
type PrecLive = PrecTable Fresh
-- | Frozen precedence (can be compared without lookups)
type PrecFrozen = PrecTable Lattice

buildPrecTable :: PrecInfo -> (PrecLive, PrecFrozen)
buildPrecTable (assocOperators, precedences) = (liveTable, precFreeze liveTable)
  where
  liveTable :: PrecLive
  liveTable = evalFreshM $ (Solver.base, Map.empty) & evalStateT building

  building :: StateT (Solver, Map (Text, Maybe Bool) Fresh) FreshM PrecLive
  building = do
    let
      chains = expandPrecedence precedences
      nonAssocOps = List.filter (`notElem` Set.fromList (fst <$> assocOperators)) $
        List.nub $ chains >>= \case
          (OpPrec x, _, OpPrec y) -> [x, y]
          (OpPrec x, _, _) -> [x]
          (_, _, OpPrec y) -> [y]
          _ -> []
      operators = assocOperators <> fmap (, AssocN) nonAssocOps
    -- Function application is a little special
    precApp <- do
      which <- freshen
      (solver, named) <- get
      solver' <- case Solver.relate (which, Solver.Equal, which) solver of
        Nothing -> error "solver failed"
        Just !s -> pure s
      put (solver', named)
      pure which
    -- Assign a Fresh to each operator
    opList <- for operators \(name, fixity) ->
      freshen <&> \which -> (name, (which, fixity))
    let !ptTable = opList & Map.fromListWithKey
          \k _ _ -> error $ "Duplicate operator name " <> show k
    -- Provide this table; add each relation to the solver
    ptTable & runReaderT (for_ chains addChain)
    -- Now the solver is finalized
    (!ptSolver, !ptNamed) <- get
    let
      -- Build the trie (straightforward)
      ptPhrases = buildTrie $ Map.toList ptTable
      -- Record the possible fixity of each individual operator
      ptFixity = operators & TF.foldMap \(op, _) ->
        phrasesParts op & TF.foldMap \case
          (part, Prefix) -> (Set.singleton part, Set.empty, Set.empty)
          (part, Infix) -> (Set.empty, Set.singleton part, Set.empty)
          (part, Postfix) -> (Set.empty, Set.empty, Set.singleton part)
      ptBrackety = operators & TF.foldMap \(op, _) ->
        case op of
          L.OperatorName qual pre mid aft ->
            case rebracketizePhrase (pre, mid, aft) of
              Left Nothing -> mempty
              Left (Just (pre', mid', aft')) ->
                MonMap.singleton (joinBracketed (pre' :| mid' <> [aft'])) $ Set.singleton Nothing
              Right (pre', mid', aft') ->
                (toList pre' <&> (, Prefix)) <> (mid' <&> (, Infix)) <> (toList aft' <&> (, Postfix))
                  & TF.foldMap \(part, fix) ->
                      MonMap.singleton (joinBracketed part) $ Set.singleton $ Just fix
          _ -> mempty
      -- Track lower and upper bounds for each individual operator
      -- for sorting it into tiers
      ptBounds = Map.empty & execState do
        for_ (Map.toList ptTable) \(op, (which, _)) ->
          for_ (phrasesParts op) \(part, _) ->
            modify' $ Map.insertWith (pbounds cmp) part (pbound which)
      cmp x y = case Solver.compareIn (x, y) ptSolver of
        Just (_, rel, _) -> rel
        Nothing -> PosetUN
    pure $ PrecTable {..}

  addChain (x, rel, y) = do
    x' <- lookupLevel x
    y' <- lookupLevel y
    (solver, named) <- get
    solver' <- case Solver.relate (x', rel, y') solver of
      Nothing -> error "solver failed"
      Just !s -> pure s
    put (solver', named)

  lookupLevel (NamedPrec " " Nothing) = pure $ Fresh 0
  lookupLevel (NamedPrec name side) = do
    (solver, named) <- get
    case Map.lookup (name, side) named of
      Just v -> pure v
      Nothing -> do
        v <- freshen
        v <$ put (solver, Map.insert (name, side) v named)
  lookupLevel (OpPrec op) = do
    tbl <- ask
    pure $ fst $ tbl Map.! op

-- Freeze precedence levels, looking up their current `Lattice` value
-- for quick comparisons
precFreeze :: PrecLive -> PrecFrozen
precFreeze pt@(PrecTable { ptSolver = solver }) = PrecTable
  { ptSolver = solver
  , precApp = frz (precApp pt)
  , ptTable = first frz <$> ptTable pt
  , ptNamed = frz <$> ptNamed pt
  , ptBounds = pbounds lattice mempty . pb <$> ptBounds pt
  , ptFixity = ptFixity pt
  , ptBrackety = ptBrackety pt
  , ptPhrases = freezeTrie $ ptPhrases pt
  }
  where
  frz v = Solver.lookup v solver
    & fromMaybe (error "Missing from solver")
  pb (x, y) = (Set.map frz x, Set.map frz y)

  freezeTrie :: PhraseTrie Fresh -> PhraseTrie Lattice
  freezeTrie = fmap (fmap (second (first frz)))


{-
chooseFixity
  organizeImplicits
  addFunApps
  tiers
gatherPhrases
phrasePreference
discountBadPrec
-}


-- | Each operator is classified as prefix, infix, or postfix up front -- or the
-- | wildcard of not-an-operator.
-- |
-- | Infix takes priority because `(x + y)` has to naturally mean that, while
-- | `(+ y)` or `(x +)` can be disambiguated with parentheses.
-- |
-- | Bracketed operators can be classified as circumfix and not counted as
-- | operators, just wrapped one or more expressions.
classifyOp :: PrecTable t -> L.OpForm -> ConvPrio (Maybe Fixity)
classifyOp _  (L.DistPrefix _ _)  = pure $ Just Prefix
classifyOp _  (L.DistInfix _ _)   = pure $ Just Infix
classifyOp _  (L.DistPostfix _ _) = pure $ Just Postfix
-- TODO: narrow if qualified
-- TODO: check phrases and see if other operators occur
classifyOp pt (L.PlainOp qual name) = catMaybes $ ConvPrio
  [ mk inf Infix, mk pref Prefix <> mk postf Postfix ]
  where
  mk names v = pure @NonEmpty
    if Set.member name names
      then Just $ Just v
      else Nothing
  (pref, inf, postf) = ptFixity pt
classifyOp pt (L.BracketOp qual names) = do
  case MonMap.lookup (joinBracketed names) (ptBrackety pt) of
    Nothing -> ConvPrio []
    Just fixities -> do
      let
        mk v = pure @NonEmpty
          if Set.member v fixities
            then Just v
            else Nothing
      catMaybes $ ConvPrio
        [ mk (Just Infix), mk (Just Prefix) <> mk (Just Postfix), mk Nothing ]

-- Keep the position of the previous prefix/infix operator in state to
-- immediately discard nonsensical sequences of fixity.
checkFixity :: (Int -> Int -> Bool) -> [(Int, Maybe Fixity)] -> StateT (Maybe Int) PrioOpts ()
checkFixity hasSubexprBtwn = traverse_ \(i, fixity) -> do
  prev <- get
  concerning <- case prev of
    Just j ->
      case fixity of
        Just Prefix -> pure False
        Nothing -> pure False
        -- Cannot have two infix operators in a row, or prefix
        -- followed by postfix, and so on
        Just Infix -> pure True
        Just Postfix -> pure True
    _ -> pure False
  case (concerning, prev) of
    (True, Just j) | not (hasSubexprBtwn (j+1) i) ->
      lift empty
    _ -> pure ()
  fixity <$ put (i <$ guard (fixity == Just Prefix || fixity == Just Infix))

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

lookupTrie :: Ord k => [k] -> Trie k v -> Maybe v
lookupTrie = go Nothing where
  go r [] _ = r
  go _ (k : ks) (Trie _ dict) = do
    (r, t) <- Map.lookup k dict
    go r ks t



addToTrie :: (L.NameForm, (prec, Assoc)) -> (Int, PhraseTrie prec) -> (Int, PhraseTrie prec)
addToTrie info@(phrase, _) (z, trie) =
  (z + length parts, go (zip [z..] parts) trie)
  where
  parts :: [(Text, Fixity)]
  parts = phrasesParts phrase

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
-- |
-- | Parents are mixfix/distfix phrases that surround another operator: like
-- | `if: !p :then: x + y :else: z` is a tree `(if:then:else:) [ (!:), (:+:) ]`.
-- | with children `(!:)` and `(:+:)` (the operands are not in this tree).
data Phrased = Phrased
  { phrInfo :: (L.NameForm, (Lattice, Assoc))
  , phrLocations :: !IntSet
  , phrChildren :: !(IntMap Fragment)
  }
  deriving (Show)

phrName :: Phrased -> L.NameForm
phrName (Phrased { phrInfo = (name, _) }) = name
phrPrec :: Phrased -> Lattice
phrPrec (Phrased { phrInfo = (_, (prec, _)) }) = prec
phrAssoc :: Phrased -> Assoc
phrAssoc (Phrased { phrInfo = (_, (_, assoc)) }) = assoc
phrPresoc :: Phrased -> (Lattice, Assoc)
phrPresoc (Phrased { phrInfo = (_, presoc) }) = presoc

phrFixity :: Phrased -> Int -> Fixity
phrFixity phr = (Map.!) $ Map.fromList $ List.zip
  (IntSet.toAscList (phrLocations phr))
  (snd <$> phrasesParts (phrName phr))


-- | A phrase in progress
data Phrasing = Phrasing
  -- it has some items accumulated prior to it
  -- TODO: keep track of prior paths by an ID?
  { phrPrior :: Prior
  -- a suspended phrase (the parent of this one), with its position in the trie saved
  -- (that is, the operators that it can continue with)
  , phrSuspended :: !(Maybe (Phrasings, PhraseTrie Lattice))
  -- positions of the operators that this phrase includes directly
  , phrLocationsSoFar :: !IntSet
  -- children, indexed by the position that they start at
  , phrChildrenSoFar :: !(IntMap Fragment)
  }
-- Several options for what the phrasesParts can be
type Phrasings = Opts Phrasing

startPhrase :: Prior -> Phrasing
startPhrase prior = Phrasing
  { phrPrior = prior
  , phrSuspended = Nothing
  , phrLocationsSoFar = IntSet.empty
  , phrChildrenSoFar = IntMap.empty
  }

-- | Close a phrase off by saying what operator it has resolved to. If
-- | `phrSuspended` is empty, it resolves to a `Prior` (a `Fragment` being
-- | built as a snoc list), else it becomes a child of an active phrasesParts
-- | at another point in the trie.
-- |
-- | Call `continuePhrase` first.
closePhrase :: Phrasings -> Maybe (Opts PhraseInfo) ->
  Maybe (Opts (Either Prior (Phrasings, PhraseTrie Lattice)))
closePhrase _ Nothing = Nothing
closePhrase phrs (Just infos) = Just $ phrs <&> \(Phrasing {..}) ->
  let
    i = IntSet.findMin phrLocationsSoFar
      & maybe id (min . fst) (IntMap.lookupMin phrChildrenSoFar)
    theseOptions = infos <&> \info -> Phrased info phrLocationsSoFar phrChildrenSoFar
    thisFragment = phrPrior :> theseOptions
  in case phrSuspended of
    Nothing -> Left thisFragment
    Just (options, savedTrie) ->
      Right
        ( options <&> withChildAt i (toList thisFragment)
        , savedTrie
        )

withChildAt :: Int -> Fragment -> Phrasing -> Phrasing
withChildAt i childFragment parent =
  parent { phrChildrenSoFar = IntMap.insert i childFragment $ phrChildrenSoFar parent }

associate :: Assoc -> "left" @:: Phrased -> "right" @:: Phrased -> Phrased
associate assoc l r = parent
  { phrChildren =
    phrChildren parent
      & IntMap.insert i [pure @NonEmpty child]
  }
  where
  (parent, child) = case assoc of
    AssocN -> error "Missing associativity"
    AssocR -> (l, r)
    AssocL -> (r, l)
  i = IntSet.findMin (phrLocations child)
    & maybe id (min . fst) (IntMap.lookupMin (phrChildren child))

-- | Add the location to the phrase.
continuePhrase :: Phrasings -> Int -> Phrasings
continuePhrase phrs loc = phrs <&>
  \phr -> phr { phrLocationsSoFar = IntSet.insert loc $ phrLocationsSoFar phr }

-- | Suspend a phrasesParts, starting a child node (which will need to have higher
-- | precedence in the end, but it is not worth it to determine that up front).
suspendPhrase :: Phrasings -> PhraseTrie Lattice -> Phrasing
suspendPhrase suspend saveTrie = Phrasing
  { phrPrior = Nil
  , phrSuspended = Just (suspend, saveTrie)
  , phrLocationsSoFar = IntSet.empty
  , phrChildrenSoFar = IntMap.empty
  }

-- | This maps operator locations to the set of mixfix phrases they are found in,
-- | so that more expansive phrases (supersets) can be preferred over narrow
-- | ones (subsets, which can always be grouped with parentheses to otherwise
-- | disambiguate them -- the same reason that infix operators are preferred
-- | over postfix operators).
-- |
-- | Example: if `(:@:)` and `(:@:@:)` are both operators, then `x @ y @ z`
-- | must mean `(:@:@:) x y z`, not `(:@:) x ((:@:) y z)` nor `(:@:) ((:@:) x y) z`.
type Umbrellae =
  MonoidalIntMap (Set IntSet)
  -- umbrella & (all . all) \(phrase :: IntSet) ->
  --   -- at each location, the phrase appears there too
  --   phrase & all (\loc -> lookup loc umbrella & any (member phrase)))

-- | Each point gets mapped to `(Set IntSet)`, a singleton of the set we find here.
-- | (It would be enough to keep track of maximal sets.)
umbrella :: IntSet -> Umbrellae
umbrella phrase = MIM.fromSet (const (Set.singleton phrase)) phrase



type Opts = NonEmpty
type Sequ = []

gatherPhrases ::
  PhraseTrie Lattice ->
  "to parse" @:: [(Int, (Text, Fixity))] ->
  Maybe (Sequ (Opts Fragment), Umbrellae)
gatherPhrases root@(Trie (Fresh i) _) toParse =
  -- Start with the empty phrase preceding the root Trie
  let fromRoot = MIM.singleton i (pure @NonEmpty (startPhrase Nil), First root) in
  runWriterT $ gatheringPhrases root fromRoot toParse

-- We see a bunch of operators at precedence level that we cannot distinguish
-- off the bat. This gathers mixfix/distfix operators into their resolved
-- forms, covering all possibilities that will cover the given operators.
--
-- The algorithm processes each input character once, moving a map of all
-- possible points of progression forward in lockstep, since multiple of them
-- may be traversing the same part of the trie (especially the root), as well as
-- to deduplicate the parse forest, keeping options shared locally instead of
-- being expanded as a Cartesian product, whenever possible.
gatheringPhrases ::
  -- the root Trie
  "root" @:: PhraseTrie Lattice ->
  -- a map from position in the Trie, as marked by its Fresh id,
  -- to progress in a phrase (all that are stopped at that point),
  -- so that each trie is only tried once (heh heh)
  MonoidalIntMap (Phrasings, First (PhraseTrie Lattice)) ->
  -- this is the operators to parse, bundled with their location
  -- (note that operands are not included!)
  "to parse" @:: [(Int, (Text, Fixity))] ->
  -- keep track of the umbrellae, just to save a traversal later
  WriterT Umbrellae
    -- and only return if at least one option (for the whole sentence)
    -- has been generated (necessary especially because `Opts` is `NonEmpty`)
    Maybe (Sequ (Opts Fragment))
-- finish with an empty segment
-- drop anything still in progress: these variants did not finish in time
gatheringPhrases _ _ _EOF@[] = lift (Just ([] :: Sequ (Opts Fragment)))
-- nothing is being worked on: all branches failed to produce a continuation
-- but there are characters left to parse!
gatheringPhrases _ progress (_ : _) | null progress = lift Nothing
gatheringPhrases root progress ((!loc, thisOp) : more) = do
  let
    fromRoot phrs = fromTrie phrs root
    fromTrie (phrs :: Phrasings) trie@(Trie (Fresh i) _) =
      -- index by the id of the Trie
      MIM.singleton i (phrs, First trie)
    fromTrieAndRoot (phrs :: Phrasings) trie =
      fromTrie phrs trie <> fromRoot (pure @NonEmpty (suspendPhrase phrs trie))

    -- We accumulate in two categories: finished phrases and ongoing phrases,
    -- with one last accumulator for `Umbrellae`
    (stopped, progressed, acc) = progress & foldMap \(prePhr, First (Trie _ dict)) ->
      -- Look up this operator part in the trie ...
      case Map.lookup (thisOp :: (Text, Fixity)) dict of
        Nothing -> mempty
        -- ... which gives us a list of matching operators,
        Just (couldStop, keepGoing) -> TF.fold
          -- always add the location of this operator
          let phr = continuePhrase prePhr loc in
          -- the location of each operator is mapped to the set of locations
          -- for the whole phrase (only for completed phrases, of course)
          let posIdx = foldMap (umbrella . phrLocationsSoFar) phr in
          let wouldStop = NonEmpty.nonEmpty =<< couldStop in

          [ closePhrase phr wouldStop & (foldMap . foldMap) \case
              -- All pending phrases are finished, if we stop here
              Left ejected -> ([ejected], mempty, posIdx)
              -- We finish a subphrase and continue, either with the parent or with another child
              Right (continuing, fromWhere) ->
                ([], fromTrieAndRoot continuing fromWhere, posIdx)
          -- We can continue the current phrase, or we can suspend it to start a child phrase
          , ([], fromTrieAndRoot phr keepGoing, mempty)
          ]

  -- shunt the umbrellae into the monad
  tell acc
  -- and decide how to construct the result
  case NonEmpty.nonEmpty stopped of
    Just segment | null progressed || null more ->
      -- If everything has resolved so far, then we can segment it as its own
      -- prefix on the sequence: ambiguity in that segment can be resolved
      -- independently of later segments
      ((segment <&> toList) :) <$>
        gatheringPhrases root (fromRoot (pure @NonEmpty (startPhrase Nil))) more
    mstopped ->
      -- Otherwise the stopped items need to be restarted from the root,
      -- and given individual sibling elements
      let fromStopped = maybe mempty (fromRoot . fmap startPhrase) mstopped in
      gatheringPhrases root (progressed <> fromStopped) more


cmpIntSet :: IntSet -> IntSet -> PartialComparison
cmpIntSet x y =
  case (IntSet.isSubsetOf x y, IntSet.isSubsetOf y x) of
    (True, False) -> PosetLE
    (True, True) -> PosetEQ
    (False, True) -> PosetGE
    (False, False) -> PosetUN


-- | Filter map a whole `Phrased` tree, given a predicate to prune any as it
-- | sees fit.
filterPhrased :: (Maybe Lattice -> Phrased -> Bool) -> Sequ (Opts Fragment) -> Maybe (Sequ (Opts Fragment))
filterPhrased pPhrased = extract . runConserveT . traverse (filterMapNE (fFragment Nothing))
  where
  mapConserveMaybe :: forall t. (t -> ConserveT Maybe t) -> [t] -> Conserve [t]
  mapConserveMaybe f = fmap Maybe.catMaybes . traverse (runConserveT . f)

  filterMapNE :: forall t. (t -> ConserveT Maybe t) -> NonEmpty t -> ConserveT Maybe (NonEmpty t)
  filterMapNE f ts = case mapConserveMaybe f (toList ts) of
    Conserved _ -> pure ts
    Altered ts' -> ConserveT $ Altered $ NonEmpty.nonEmpty ts'

  fFragment :: Maybe Lattice -> Fragment -> ConserveT Maybe Fragment
  fFragment prec = traverse (fPhraseds prec)

  fPhraseds :: Maybe Lattice -> Opts Phrased -> ConserveT Maybe (Opts Phrased)
  fPhraseds prec = filterMapNE (fPhrased prec)

  fPhrased :: Maybe Lattice -> Phrased -> ConserveT Maybe Phrased
  fPhrased parent phr@(Phrased { phrInfo = (_, (self, _)) })
    -- check the predicate first: this is the only place that
    -- `Altered` is introduced (although it is explicitly preserved above)
    | not $ pPhrased parent phr = ConserveT $ Altered Nothing
    -- traverse the children, providing the precedence of this node:
    -- it will return Nothing if it runs out of options for any child fragment
    | otherwise =
        traverse (fFragment (Just self)) (phrChildren phr)
          <&> \children -> phr { phrChildren = children }


-- | We can rule out a `Phrased` if its precedence is not higher than its parent,
-- | or if its operators are a subset of another possible phrase.
-- |
-- | There are more conditions on precedence, because some phrases are parsed
-- | as siblings, but that is too complicated to track here.
viablePhrase :: Umbrellae -> Maybe Lattice -> Phrased -> Bool
viablePhrase umbrellae parent (Phrased { phrInfo = (_, (self, _)), phrLocations = locs }) =
  viablePrec && not shadowed
  where
  -- Check precedence of this phrase against its parent (if it has one)
  viablePrec = case parent <&> (`Solver.lattice` self) of
    Nothing -> True -- no parent
    Just PosetLE -> True -- parent with lower precedence
    _ -> False
  -- We can pick any index in locs and look it up: if any set is a superset,
  -- it will show up at any index.
  shadowed = (any . any) (locs `IntSet.isProperSubsetOf`) $
    MIM.lookup (IntSet.findMin locs) umbrellae


-- | Trim unviable branches of the forest.
trimPhraseTree :: Umbrellae -> Sequ (Opts Fragment) -> Maybe (Sequ (Opts Fragment))
trimPhraseTree = filterPhrased . viablePhrase


type PrecLadder = [Phrased]

-- | Insert an expression into the right part of the ladder, or `Nothing`
-- | if it is not comparable to the precedences in the ladder.
climbLadder :: PrecLadder -> Phrased -> Maybe PrecLadder
climbLadder [] phr = Just [phr]
climbLadder (test : more) phr = case sibAssoc test phr of
  -- Associativity
  AssocL -> Just [associate AssocL (foldLadder (test : more)) phr]
  -- Fail if uncomparable
  AssocN -> Nothing
  -- Keep looking
  AssocR -> (test :) <$> climbLadder more phr

-- | Turn a ladder into an expression, if it is no longer accepting sibling
-- | operators.
foldLadder :: PrecLadder -> Phrased
foldLadder = foldr1 (associate AssocR)


-- | Choose a resolved tree.
linearize :: Sequ (Opts Fragment) -> [] Phrased
linearize = finish <=< proceedTop []
  where
  finish :: PrecLadder -> [] Phrased
  finish [] = []
  finish ladder = [foldLadder ladder]

  proceedTop :: PrecLadder -> Sequ (Opts Fragment) -> [] PrecLadder
  proceedTop prior (firstOptions : more) = do
    soFar <- toList firstOptions >>= go prior
    proceedTop soFar more
  proceedTop prior [] = pure prior

  go :: PrecLadder -> Sequ (Opts Phrased) -> [] PrecLadder
  go prior (firstOptions : more) = do
    phr <- toList firstOptions
    soFar <- phrased prior phr
    go soFar more
  go prior [] = pure prior

  goAtom :: Sequ (Opts Phrased) -> [] Phrased
  goAtom = fmap foldLadder . go []

  unc :: PrecLadder -> Phrased -> Bool
  unc ladder phr = ladder & any \item -> sibAssoc item phr == AssocN

  phrased :: PrecLadder -> Phrased -> [] PrecLadder
  phrased prior phr
    -- Check if sibling precedence fails (is uncomparable) first
    | unc prior phr = []
    | otherwise = mapMaybe (climbLadder prior) do
      -- precedence of children relative to parent has already been checked
      -- but we need to pick an option for each
      children <- traverse
        (fmap (\child -> [pure @NonEmpty child]) . goAtom)
        (phrChildren phr)
      pure $ phr { phrChildren = children }

sibAssoc :: Phrased -> Phrased -> Assoc
sibAssoc exprL exprR = associativity (phrPresoc exprL) (phrPresoc exprR)

-- Associativity rules: comparable precedence or same precedence and associativity.
associativity :: (Lattice, Assoc) -> (Lattice, Assoc) -> Assoc
associativity (precL, assocL) (precR, assocR) =
  case lattice precL precR of
    PosetEQ -> case (assocL, assocR) of
      (AssocL, AssocL) -> AssocL
      (AssocR, AssocR) -> AssocR
      _ -> AssocN
    PosetLE -> AssocR
    PosetGE -> AssocL
    PosetUN -> AssocN



makeAndChoosePhrases :: PrecFrozen -> [(Int, (Text, Fixity))] -> PrioOpts Phrased
makeAndChoosePhrases precTable toParse = do
  (segments, umbrellae) <- might $ gatherPhrases (ptPhrases precTable) toParse
  segments' <- might $ trimPhraseTree umbrellae segments
  mkOpts $ pure <$> linearize segments'


-- | Turn a sentence into a resolved tree.
phraseology :: PrecFrozen -> Vector (PartOfSpeech CST) -> CST
phraseology table sentence = uniqueParse $ topPriority $ phraseologies table sentence
  where
  uniqueParse :: [] t -> t
  uniqueParse opts = case opts of
    [] -> error "Operator parse failed"
    [!o] -> o
    _ -> error "Operator parse ambiguity"

-- | Recursively resolve sentences in a Concrete Syntax Tree. This is only
-- | really useful for testing, since it ignores operators that can be
-- | introduced (with precedence!) in inner scopes.
phraseologize :: PrecFrozen -> CST -> Conserve CST
phraseologize table = reconserve go
  where
  go (CSentence parts)
    | all notOp parts = CSentence <$> traverse (traverse go) parts
  go (CSentence parts) = Altered $
    phraseology table $ Vector.fromList $ toList $
      fmap (extract . go) <$> parts
  go layer = conserve' layer (onelayerCST go)

  notOp = \case
    SOperator _ -> False
    SBracketed _ _ -> False
    _ -> True


-- | Return all of the ways (in priority order) that a sentence can be
-- | turned into a resolved tree.
phraseologies :: PrecFrozen -> Vector (PartOfSpeech CST) -> PrioOpts CST
phraseologies table sentence = do
  selectedOps <- coerce @(ConvPrio _) @(PrioOpts _) do
    for bareOps \(i, op, name) ->
      classifyOp table op <&> \fixity -> (i, (name,) <$> fixity)
  Nothing & evalStateT do
    let
      isSubexpr = \case
        Subexpr _ -> True
        _ -> False
      hasSubexprBtwn i j = [i..(j-1)] & any \k ->
        isSubexpr $ sentence Vector.! k
    checkFixity hasSubexprBtwn $ [(-1, Just Prefix)] <> fmap (second (fmap snd)) selectedOps <> [(length sentence, Just Postfix)]
  let ignored = IntSet.fromList [ i | (i, Nothing) <- selectedOps ]
  chosenPhraseTree <- makeAndChoosePhrases table $ Maybe.mapMaybe sequence selectedOps
  pure $ reassemble table sentence ignored chosenPhraseTree
  where
  -- tiers :: Pair Int -> _
  -- tiers (start, stop) = Vector.slice

  bareOps :: [(Int, L.OpForm, Text)]
  bareOps = toList $ sentence & Vector.imapMaybe \i -> \case
    SOperator op -> Just (i, op, opName op)
    SBracketed qual parts ->
      let (ops, name) = bracketAsOp parts in
      Just (i, L.BracketOp qual ops, name)
    _ -> Nothing
  -- TODO: qualifier
  opName = \case
    L.DistPrefix qual name -> name
    L.DistInfix qual name -> name
    L.DistPostfix qual name -> name
    L.PlainOp qual name -> name
    L.BracketOp _ _ -> error "unexpected BracketOp from parser"

-- The `Phrased` data structure provides a blueprint for assembling the
-- tree, adding the operands to the chosen tree of operators, but there are still
-- details with making sure the operands belong to the right node and
-- assembling implicit arguments and function arguments.
reassemble :: PrecFrozen -> Vector (PartOfSpeech CST) -> IntSet -> Phrased -> CST
reassemble table sentence ignored chosenPhraseTree =
  (0, mempty) & evalState do
    result <- if Solver.lattice (precApp table) (phrPrec chosenPhraseTree) == PosetLE
      then do
        before <- consumeArgsBelow chosenPhraseTree
        middle <- assemble chosenPhraseTree
        after  <- consumeArgsBelow chosenPhraseTree
        pure case (before, middle, after) of
          ([], _, []) -> middle
          -- TODO: CApps
          ([], _, _)  -> cSentence (Subexpr middle :| after)
          (fun : prior, _, _) -> cSentence (fun :| prior <> [Subexpr middle] <> after)
      else do assemble chosenPhraseTree
    (i, _) <- get
    when (i /= length sentence) do
      error $ "Did not consume full sentence (" <> show i <> " out of " <> show (length sentence) <> ") with phrase " <> show chosenPhraseTree <> " producing " <> show result
    pure result
  where
  -- Precedence already tighter than function application
  narrowPrec phr = Solver.lattice (precApp table) (phrPrec phr) == PosetLE

  -- Grab the name of the operator to start the sentence.
  startAppTree :: Phrased -> [PartOfSpeech CST] -> CST
  startAppTree phr = cSentence . (Subexpr (CVar (Just $ phrName phr) L.PlainVar) :|)

  assemble :: Phrased -> StateT (Int, IntSet) Identity CST
  assemble phr = do
    -- Grab implicit arguments that follow the first operator in the phrase
    let
      grabImplicits taken i = do
        case sentence Vector.!? i of
          Just imps@(SImplicits _) -> do
            (imps :) <$> grabImplicits (IntSet.insert i taken) (i+1)
          _ -> [] <$ do modify' $ second (<> taken)
    grabbed <- grabImplicits mempty $
      1 + IntSet.findMin (phrLocations phr)
    scanned <- scan phr
    pure $ startAppTree phr (grabbed <> scanned)

  -- Scan a particular phrase.
  scan :: Phrased -> StateT ("pointer" @:: Int, "taken" @:: IntSet) Identity [PartOfSpeech CST]
  scan phr = do
    (i, taken) <- get
    let
      adv = put (i + 1, taken)
      -- the location of the next operator
      nextOp = IntSet.lookupGE i (phrLocations phr)
      -- the start of the next child
      nextCh = IntMap.lookupGE i (phrChildren phr) <&> fst
      -- lazy!
      nextChild = case nextCh >>= (`IntMap.lookup` phrChildren phr) of
        Just [childPhrase :| []] -> childPhrase
        Just _ -> error "Child phrase not disambiguated/associated"
        Nothing -> error "Child phrase not found"
      belongsToChild =
        case IntMap.lookupGE i (phrChildren phr) of
          Just (j, [x :| []])
            | nextCh < nextOp || isNothing nextOp
            , phrFixity (drillOpAt j x) j /= Prefix -> True
          _ -> False

    case sentence Vector.!? i of
      Just (SOperator _)
        -- operator belongs to this phrase
        | Just i == nextOp -> adv *> scan phr
        -- prefix operator belonging to child
        | Just i == nextCh -> do
            child <- assemble nextChild
            (Subexpr child :) <$> scan phr
        -- lower precedence postfix operator
        | otherwise -> pure []
      Just (SBracketed qual components)
        -- this is a circumfix operator, so it is treated as an operand
        | IntSet.member i ignored -> adv *> do
            -- `cSentence` handles this case exactly
            let expr = cSentence $ SBracketed qual components :| []
            mayAddArgsBelow phr (Subexpr expr)
        -- operator belongs to this phrase: grab its bracketed arguments
        | Just i == nextOp -> adv *> do
            (toList (Subexpr <$> components) <>) <$> scan phr
        -- prefix operator belonging to child
        | Just i == nextCh -> do
            child <- assemble nextChild
            (Subexpr child :) <$> scan phr
        -- lower precedence postfix operator
        | otherwise -> pure []
      Just (SImplicits _)
        -- implicit argument already taken
        | IntSet.member i taken -> adv *> scan phr
        -- well it should have been
        | otherwise -> error "Unexpected implicit after argument"
      Just expr@(Subexpr _)
        -- expression belongs to child, so start parsing that
        | belongsToChild -> do
            child <- assemble nextChild
            (Subexpr child :) <$> scan phr
        | otherwise -> adv *> do
            -- all ours: parse it as function application as long as
            -- precedence is not already tighter than function application
            mayAddArgsBelow phr expr
      -- all done!
      Nothing -> pure []

  mayAddArgsBelow phr expr = do
    (i, _) <- get
    if narrowPrec phr
      -- precedence is already tighter than function application
      then
        if isNothing (IntSet.lookupGE i (phrLocations phr))
        && isNothing (IntMap.lookupGE i (phrChildren phr))
          -- phrase is totally completed
          then pure [expr]
          -- keep going (postfix)
          -- FIXME: high precedence operator phrases
          else (expr :) <$> scan phr
      -- all ours: parse it as function application
      else do
        args <- consumeArgsBelow phr
        let
          applied = case args of
            [] -> expr
            _ -> Subexpr (cSentence (expr :| args))
        (applied :) <$> scan phr

  -- Consume function arguments, implicit and explicit.
  consumeArgsBelow :: Phrased -> StateT (Int, IntSet) Identity [PartOfSpeech CST]
  consumeArgsBelow phr = do
    (i, taken) <- get
    let
      adv = put (i + 1, taken)
      isOperatorAt pos = case sentence Vector.!? pos of
        Just (SOperator _) -> True
        Just (SBracketed _ _) ->
          not (IntSet.member pos ignored)
        _ -> False
      -- look ahead one
      tightPostfixPrec =
        isOperatorAt (i+1) &&
          let found = drillOpAt (i+1) phr in
          Solver.lattice (precApp table) (phrPrec found) == PosetLE
            && phrFixity found (i+1) /= Prefix
    case sentence Vector.!? i of
      Just imps@(SImplicits _)
        -- skip it
        | IntSet.member i taken -> adv *> consumeArgsBelow phr
        -- include it
        | otherwise -> adv *> do
            (imps :) <$> consumeArgsBelow phr
      Just arg@(Subexpr _)
        -- the postfix operator is the direct argument,
        -- this expression is just an argument to it
        | tightPostfixPrec -> pure []
        -- a regular argument
        | otherwise -> adv *> do
            (arg :) <$> consumeArgsBelow phr
      Just (SBracketed qual components)
        -- this is a circumfix operator, so it is treated as an operand
        | IntSet.member i ignored -> adv *> do
            -- `cSentence` handles this case exactly
            let expr = cSentence $ SBracketed qual components :| []
            (Subexpr expr :) <$> consumeArgsBelow phr
      _ -> pure []

-- Find the exact child phrase that includes the operator at index `i`.
drillOpAt :: Int -> Phrased -> Phrased
drillOpAt i phr
  | IntSet.member i (phrLocations phr) = phr
  -- FIXME?
  | otherwise = drillOpAt i case IntMap.lookupLE i $ phrChildren phr of
      Just (_, [childPhrase :| []]) -> childPhrase
      _ -> error "Child phrase not disambiguated/associated"
