module Pudding.Types.Rich where

import Prelude

import qualified Prettyprinter as Doc
import qualified Prettyprinter.Render.Text as DocText
import Data.Builder (LazyTextBuilder, buildsNothing, Builds(..), keepBuilding)
import Data.String (IsString)
import qualified Prettyprinter.Render.Terminal as Ansi
import Pudding.Core.Types (Globals, freshGlobals)
import qualified Data.Text.Lazy as TL
import qualified Data.Text.Lazy.Builder as TLB
import qualified Data.Text as T
import qualified Data.Map as Map
import Data.Maybe (fromMaybe)
import Data.Foldable (fold, toList)
import Data.Function ((&))
import Data.List.NonEmpty (NonEmpty(..))
import qualified Data.Char as Char
import Data.Map.Monoidal.Strict (MonoidalMap)
import qualified Data.Map.Monoidal.Strict as MonMap
import Data.Monoid (Ap(Ap, getAp))
import Data.Semigroup.Foldable (intercalateMap1)

type RichText = Doc.Doc Ganache

type Printer ctx = PrinterState ctx -> RichText

data PrinterState ctx = PS
  { psRainbow :: !Int
  , psDepth :: !Int
  , psGlobals :: Globals
  , psCtx :: ctx
  }

ps0 :: ctx -> PrinterState ctx
ps0 = PS 0 0 freshGlobals

psU :: PrinterState ()
psU = ps0 ()

data OutputStyle = PlainText | AsAnsi | AsHTML

format :: OutputStyle -> RichText -> T.Text
format PlainText = DocText.renderStrict . Doc.layoutSmart Doc.defaultLayoutOptions
format AsAnsi = Ansi.renderStrict . Doc.reAnnotateS ganAnsi . Doc.layoutSmart Doc.defaultLayoutOptions
format AsHTML = TL.toStrict . renderHTML . Doc.layoutSmart Doc.defaultLayoutOptions


_rainbow :: Int -> RichText -> RichText
_rainbow i = Doc.annotate $ mempty
  { ganAnsi = Ansi.color $ colors !! (i `mod` 6)
  , ganClasses = rendered !! (i `mod` 6)
  }
  where
  colors = [Ansi.Red, Ansi.Green, Ansi.Yellow, Ansi.Blue, Ansi.Magenta, Ansi.Cyan]
  rendered = ["rainbow0", "rainbow1", "rainbow2", "rainbow3", "rainbow4", "rainbow5"]

rainbow :: Printer ctx -> Printer ctx
rainbow f c = _rainbow (psRainbow c) (f c)

color :: Ansi.Color -> Printer ctx -> Printer ctx
color c = fmap $ Doc.annotate $ mempty
  { ganAnsi = Ansi.color c
  , ganClasses = Classy $ "ansi-color-" <> keepBuilding (TLB.fromString $ Char.toLower <$> show c)
  }

bold :: Printer ctx -> Printer ctx
bold = fmap $ Doc.annotate $ mempty
  { ganAnsi = Ansi.bold
  , ganClasses = "ansi-bold"
  }

italic :: Printer ctx -> Printer ctx
italic = fmap $ Doc.annotate $ mempty
  { ganAnsi = Ansi.italicized
  , ganClasses = "ansi-italic"
  }

ansi :: Ansi.AnsiStyle -> Printer ctx -> Printer ctx
ansi s = fmap $ Doc.annotate $ mempty { ganAnsi = s }

wrapRainbow :: RichText -> RichText -> Printer ctx -> Printer ctx
wrapRainbow l r inner = fold
  [ rainbow (const l)
  , inner . (\ps -> ps { psRainbow = psRainbow ps + 1 })
  , rainbow (const r)
  ]

parens :: Printer ctx -> Printer ctx
parens = wrapRainbow "(" ")"

braces :: Printer ctx -> Printer ctx
braces = wrapRainbow "(" ")"

brackets :: Printer ctx -> Printer ctx
brackets = wrapRainbow "[" "]"


withClass :: Classy -> Printer ctx -> Printer ctx
withClass cls = fmap $ Doc.annotate $ mempty { ganClasses = cls }

withStyle :: Stylish -> Printer ctx -> Printer ctx
withStyle style = fmap $ Doc.annotate $ mempty { ganStyles = style }

dataAttr :: T.Text -> LazyTextBuilder -> Printer ctx -> Printer ctx
dataAttr k v = fmap $ Doc.annotate $ mempty { ganData = MonMap.singleton k v }

tooltip :: LazyTextBuilder -> Printer ctx -> Printer ctx
tooltip t = fmap $ Doc.annotate $ mempty { ganTooltip = [t] }

renderHTML :: Doc.SimpleDocStream Ganache -> TL.LazyText
renderHTML = build . go [mempty]
  where
  go :: [TLB.Builder] -> Doc.SimpleDocStream Ganache -> TLB.Builder
  go stack sds = case sds of
    Doc.SFail -> error "Doc.SFail"
    Doc.SEmpty -> mempty
    Doc.SChar c rest -> TLB.singleton c <> go stack rest
    Doc.SText _ t rest -> TLB.fromLazyText (xmlEscape $ TL.fromStrict t) <> go stack rest
    Doc.SLine i rest -> TLB.singleton '\n' <> TLB.fromText (T.replicate i " ") <> go stack rest
    Doc.SAnnPush outer (Doc.SAnnPush inner rest) ->
      go stack $ Doc.SAnnPush (outer <> inner) rest
    Doc.SAnnPush style rest ->
      case frost style of
        Nothing -> go ("" : stack) rest
        Just attrs ->
          "<span" <> attrs <> ">" <> go ("</span>" : stack) rest
    Doc.SAnnPop rest ->
      case stack of
        [] -> error "Doc.SAnnPop"
        trailer : stack' -> trailer <> go stack' rest




-- | Attributes added to the pretty printer tree, for rending to ANSI terminal
-- | output or to HTML.
data Ganache = Ganache
  { ganAnsi :: !Ansi.AnsiStyle
  , ganClasses :: Classy
  , ganStyles :: Stylish
  -- | `data-` attributes
  , ganData :: MonoidalMap T.Text LazyTextBuilder
  -- | tooltip(s)
  , ganTooltip :: [LazyTextBuilder]
  -- wrapper element?
  }

instance Monoid Ganache where
  mempty = Ganache mempty mempty mempty mempty mempty
instance Semigroup Ganache where
  x <> y = Ganache
    { ganClasses = ganClasses x <> ganClasses y
    , ganStyles = ganStyles x <> ganStyles y
    , ganAnsi = ganAnsi x <> ganAnsi y
    , ganData = ganData x <> ganData y
    , ganTooltip = ganTooltip x <> ganTooltip y
    }

ganache :: (Ganache -> Ganache) -> Ganache
ganache f = f mempty

-- | HTML `class` attribute, concatenated with spaces.
newtype Classy = Classy LazyTextBuilder
  deriving newtype (Eq, Ord, IsString)
-- | HTML CSS `style` attribute, concatenated with semicolons.
newtype Stylish = Stylish LazyTextBuilder
  deriving newtype (Eq, Ord, IsString)

instance Monoid Classy where mempty = Classy mempty
instance Monoid Stylish where mempty = Stylish mempty

instance Semigroup Classy where
  Classy x <> Classy y = Classy
    case (buildsNothing x, buildsNothing y) of
      (True, _) -> y
      (_, True) -> x
      _ -> x <> " " <> y
instance Semigroup Stylish where
  Stylish x <> Stylish y = Stylish
    case (buildsNothing x, buildsNothing y) of
      (True, _) -> y
      (_, True) -> x
      _ -> x <> ";" <> y

frost :: Ganache -> Maybe TLB.LazyTextBuilder
frost gan@(Ganache { ganAnsi = _, ganClasses = Classy cls, ganStyles = Stylish styl }) = fold
  [ case build cls of
      "" -> mempty
      c -> Just $ mkAttr "class" (xmlEscape c)
  , case build styl of
      "" -> mempty
      s -> Just $ mkAttr "style" (xmlEscape s)
  , MonMap.mapWithKey (,) (ganData gan) & foldMap \(k, v) -> Just $
      mkAttr ("data-" <> TL.fromStrict k) (build v)
  -- FIXME: multiple tooltips
  , ganTooltip gan & foldMap \v -> Just $
      mkAttr "data-tooltip" (build v)
  ]

mkAttr :: TL.Text -> TL.Text -> TLB.LazyTextBuilder
mkAttr k v = " " <> TLB.fromLazyText k <> "=" <> "\"" <> TLB.fromLazyText (xmlEscape v) <> "\""

xmlEscape :: TL.Text -> TL.Text
xmlEscape s
  | all (\c -> not (TL.elem c s)) [ '"', '&', '<', '>' ] = s
xmlEscape s = TL.pack . (esc =<<) . TL.unpack $ s
  where
  esc c =
    fromMaybe [c] $ Map.lookup c ents
  ents = Map.fromList
    [ ('"', "&quot;")
    , ('&', "&amp;")
    , ('<', "&lt;")
    , ('>', "&gt;")
    ]




pretty :: forall a m ann. Doc.Pretty a => Applicative m => a -> m (Doc.Doc ann)
pretty = pure . Doc.pretty

lit :: forall m ann. Applicative m => T.Text -> m (Doc.Doc ann)
lit = pretty @T.Text

spaced :: forall f ctx. Foldable f => f (Printer ctx) -> Printer ctx
spaced = sepBy (pure Doc.softline)

sepBy :: forall f ctx. Foldable f => Printer ctx -> f (Printer ctx) -> Printer ctx
sepBy s ds0 = case toList ds0 of
  [] -> pure mempty
  (d : ds) -> getAp $ intercalateMap1 (Ap s) Ap (d :| ds)

commas :: forall f ctx. Foldable f => f (Printer ctx) -> Printer ctx
commas = sepBy (pure Doc.comma)

juxt :: forall f ctx. Foldable f => f (Printer ctx) -> Printer ctx
juxt = fold


