module Pudding.Semantics.Universes.PBounds where

import Prelude

import Pudding.Types.Base (type (@::), Fresh)
import Pudding.Semantics.Universes.Consistency (PartialComparison(..), Lattice, lattice)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.Function ((&))
import Data.Foldable as TF (Foldable(foldl'), all, any)
import qualified Data.List as List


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
