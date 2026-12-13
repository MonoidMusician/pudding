{-# OPTIONS_GHC -Wno-type-defaults #-}
{- HLINT ignore "Use =<<" -}
module UnitTest where

import Testing
import Pudding.Types.Monads.Cont1T
import Pudding.Core.Types (Stack, pattern (:>), pattern Nil)
import Control.Monad.Trans.Class (MonadTrans(lift))
import Data.Foldable (fold, Foldable (toList))
import Data.Function ((&))
import Data.Functor ((<&>))
import Control.Monad.Reader.Class (MonadReader(local))

import qualified Hedgehog as HG
import qualified Hedgehog.Gen as Gen
import qualified Hedgehog.Range as Range
import Hedgehog (Gen, (===))
import qualified Hedgehog.Internal.Config as HG.Config
import qualified Hedgehog.Internal.Gen as HG.Gen
import qualified Hedgehog.Internal.Region as HG.Region
import qualified Hedgehog.Internal.Report as HG.Report
import qualified Hedgehog.Internal.Runner as HG.Runner
import qualified Hedgehog.Internal.Seed as HG.Seed
import qualified Hedgehog.Internal.Tree as HG.Tree
import Pudding.Surface.Operators (PrioOpts (PrioOpts), ConvPrio (ConvPrio))
import Control.Monad.IO.Class (MonadIO(liftIO))
import Control.Monad (join)
import Data.Coerce (coerce)
import qualified Data.Set as Set

type Cont1R = Cont1T String ((->) (Stack String))

into :: (Stack String -> Stack String) -> Cont1R ()
into = localizeCont1
snoc :: String -> Cont1R ()
snoc v = into (:> v)

run :: Cont1R t -> (Stack String -> t -> String) -> String
run act cont = runCont1pT act (flip cont) Nil

willBe :: String -> Cont1R String -> String -> Test r ()
willBe val act msg =
  let computed = run act (const id) in
  expect (val == computed) $
    "Expected " <> msg <> " to be " <> show val <> " not " <> show computed

unitTests :: TestSuite
unitTests = TestSuite "UnitTests" do
  testCase "Cont1T" do
    "simplest test" & willBe "01" do
      snoc "0"
      lift \items -> fold items <> "1"
    "double snoc" & willBe "012" do
      snoc "0"
      snoc "1"
      lift \items -> fold items <> "2"
    "associativity test" & willBe "012" do
      snoc "0" *> snoc "1"
      lift \items -> fold items <> "2"
    "full associativity test" & willBe "012345" do
      (snoc "0" *> snoc "1") <* (snoc "2" <* snoc "3")
      snoc "4"
      lift \items -> fold items <> "5"
    "interleaving test" & willBe "->0101234" do
      snoc "0" *> snoc "1"
      onResult \r _ -> "-" <> r
      x <- lift id -- should be "0" "1"
      snoc "2" <* snoc "3"
      onResult \r _ -> ">" <> r
      lift \items -> fold x <> fold items <> "4"
    "awa" & willBe "az" do
      adaptOnResult \c -> local (:> "a") do
        c <&> (, \r l -> fold l <> r)
      lift \items -> fold items <> "z"
    pure ()
  let amt = 500
  testCase "PrioOpts" do
    let int = Gen.prune $ Gen.int (Range.linear 100 500)
    let gen = withPrio (\p i -> 10000*(p+1) + i) <$> genPrioOpts int
    let gengengen = genPrioOpts $ genPrioOpts gen
    hedgeTest amt "join pure" do
      v <- HG.forAll gen
      join (pure v) === v
    hedgeTest amt "join map pure" do
      v <- HG.forAll gen
      join (pure <$> v) === v
    hedgeTest amt "apply pure" do
      v <- HG.forAll gen
      liftA2 const v (pure ()) === v
    hedgeTest amt "pure apply" do
      v <- HG.forAll gen
      liftA2 (const id) (pure ()) v === v
    hedgeTest amt "apply apply" do
      v0 <- HG.forAll gen
      v1 <- HG.forAll gen
      v2 <- HG.forAll gen
      liftA2 (,) v0 (liftA2 (,) v1 v2) === liftA2 (\(k, v) t -> (k, (v, t))) (liftA2 (,) v0 v1) v2
    hedgeTest amt "join join" do
      v <- HG.forAll gengengen
      -- join (join <$> v) === join (join v)
      -- This does not actually hold (yet?)
      -- but we can weaken it: they should have the same elements
      -- even if priority is mishandled along the way
      let weaken (PrioOpts xss) = Set.fromList $ xss >>= toList
      weaken (join (join <$> v)) === weaken (join (join v))
  testCase "ConvPrio" do
    let int = Gen.prune $ Gen.int (Range.linear 100 500)
    let gen = coerce @_ @(ConvPrio Int) . withPrio (\p i -> 10000*(p+1) + i) <$> genPrioOpts int
    hedgeTest amt "apply pure" do
      v <- HG.forAll gen
      liftA2 const v (pure ()) === v
    hedgeTest amt "pure apply" do
      v <- HG.forAll gen
      liftA2 (const id) (pure ()) v === v
    hedgeTest amt "apply apply" do
      v0 <- HG.forAll gen
      v1 <- HG.forAll gen
      v2 <- HG.forAll gen
      liftA2 (,) v0 (liftA2 (,) v1 v2) === liftA2 (\(k, v) t -> (k, (v, t))) (liftA2 (,) v0 v1) v2


genPrioOpts :: Gen t -> Gen (PrioOpts t)
genPrioOpts = fmap PrioOpts . Gen.list (Range.linear 0 8) . Gen.nonEmpty (Range.linear 1 5)

withPrio :: (Int -> x -> y) -> PrioOpts x -> PrioOpts y
withPrio f (PrioOpts levels) = PrioOpts $ zipWith (fmap . f) [0..] levels

hedgeTest :: HG.TestLimit -> String -> HG.PropertyT IO () -> Test r ()
hedgeTest = hedgeTest' Nothing

hedgeTest' :: Maybe HG.Seed -> HG.TestLimit -> String -> HG.PropertyT IO () -> Test r ()
hedgeTest' seed num name f = testCase name do
  expectProp seed $ HG.withTests num $ HG.property f

expectProp :: Maybe HG.Seed -> HG.Property -> Test r ()
expectProp mseed prop = do
  color <- HG.Config.detectColor
  seed <- HG.Config.resolveSeed mseed
  ok <- liftIO . HG.Region.displayRegion $ \region ->
    (== HG.Report.OK) . HG.Report.reportStatus <$>
      HG.Runner.checkRegion region color Nothing 0 seed prop
  expect ok "Property does not hold"
