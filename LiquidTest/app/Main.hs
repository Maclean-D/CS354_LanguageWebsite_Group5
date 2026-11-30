{-# OPTIONS_GHC -fplugin=LiquidHaskell #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--exactdc" @-}
{-@ LIQUID "--no-termination" @-}

module Main where

import LiquidHaskell
import Language.Haskell.Liquid.ProofCombinators

{-@ type NEList a = {v:[a] | len v > 0} @-}

---------------------------------------------------------------------
-- Sortedness (Proof 2)
---------------------------------------------------------------------

-- A sorted list: every element is <= every element after it
{-@ type IncrList a = [a]<{\xi xj -> xi <= xj}> @-}

-- Joining the sorted halves around the pivot keeps the result sorted,
-- and the result is exactly one element longer than the two halves together.
-- (Replaces `quicksort left ++ [pivot] ++ quicksort right`, because `++`
--  carries no proof that the joined list is sorted.)
{-@ pivotJoin :: p:a
              -> xs:IncrList {v:a | v <= p}
              -> ys:IncrList {v:a | v >  p}
              -> {zs:IncrList a | len zs == len xs + len ys + 1} @-}
pivotJoin :: Ord a => a -> [a] -> [a] -> [a]
pivotJoin p []     ys = p : ys
pivotJoin p (x:xs) ys = x : pivotJoin p xs ys

-- Reflected definition of sortedness (kept from the original file)
{-@ reflect isSorted @-}
isSorted :: [Int] -> Bool
isSorted [] = True
isSorted [_] = True
isSorted (x:y:xs) = x <= y && isSorted (y:xs)

{-@ sortedEmpty :: { isSorted [] } @-}
sortedEmpty :: Proof
sortedEmpty
  =   isSorted []
  ==. True
  *** QED

{-@ sortedSingleton :: x:Int -> { isSorted [x] } @-}
sortedSingleton :: Int -> Proof
sortedSingleton x
  =   isSorted [x]
  ==. True
  *** QED

-- Bridge: any IncrList satisfies isSorted, so every output of
-- quicksort (which is an IncrList) also satisfies isSorted.
{-@ incrIsSorted :: xs:IncrList Int -> { isSorted xs } @-}
incrIsSorted :: [Int] -> Proof
incrIsSorted []  = isSorted [] *** QED
incrIsSorted [x] = isSorted [x] *** QED
incrIsSorted (x:y:ys)
  =   isSorted (x:y:ys)
  ==. (x <= y && isSorted (y:ys))
      ? incrIsSorted (y:ys)
  ==. True
  *** QED

---------------------------------------------------------------------
-- Partition Correctness (Proof 3)
---------------------------------------------------------------------

-- Pulls off the last element as the pivot; the rest is one shorter.
-- (Replaces `last` and `init` so LiquidHaskell can track the length.)
{-@ splitLast :: xs:NEList a -> (a, {ys:[a] | len ys == len xs - 1}) @-}
splitLast :: [a] -> (a, [a])
splitLast (x:xs) = case xs of
    []    -> (x, [])
    (_:_) -> case splitLast xs of
                 (p, ys) -> (p, x : ys)

-- Splits a list around a pivot. Proves:
--   every element of left  is <= pivot
--   every element of right is >  pivot
--   no elements are lost or added
-- (Replaces the two list comprehensions, whose combined length
--  LiquidHaskell cannot see.)
{-@ splitAround :: p:a -> xs:[a]
                -> (ls::[{v:a | v <= p}], {rs:[{v:a | v > p}] | len ls + len rs == len xs}) @-}
splitAround :: Ord a => a -> [a] -> ([a], [a])
splitAround _ [] = ([], [])
splitAround p (x:xs) = case splitAround p xs of
    (ls, rs) | x <= p    -> (x : ls, rs)
             | otherwise -> (ls, x : rs)

-- Partition: pivot is the last element. Returns (pivot, left, right).
-- The pivot comes first because a LiquidHaskell tuple field can only
-- refer to fields BEFORE it, and left/right both depend on pivot.
{-@ partitionLH :: xs:NEList a
                -> (pivot::a,
                    left::[{v:a | v <= pivot}],
                    {right:[{v:a | v > pivot}] | len left + len right == len xs - 1}) @-}
partitionLH :: Ord a => [a] -> (a, [a], [a])
partitionLH xs = case splitLast xs of
    (pivot, front) -> case splitAround pivot front of
        (left, right) -> (pivot, left, right)

---------------------------------------------------------------------
-- Quicksort: Length Preservation (Proof 1) + Sortedness (Proof 2)
---------------------------------------------------------------------

{-@ quicksort :: xs:[a] -> {ys:IncrList a | len ys == len xs} @-}
quicksort :: Ord a => [a] -> [a]
quicksort []  = []
quicksort [x] = [x]
quicksort xs  = case partitionLH xs of
    (pivot, left, right) -> pivotJoin pivot (quicksort left) (quicksort right)

-- Every quicksort output satisfies the reflected isSorted, for ANY input
{-@ quicksortSorted :: xs:[Int] -> {ys:[Int] | isSorted ys && len ys == len xs} @-}
quicksortSorted :: [Int] -> [Int]
quicksortSorted xs = let ys = quicksort xs in ys `withProof` incrIsSorted ys

---------------------------------------------------------------------
-- Basic Test Cases
---------------------------------------------------------------------

main :: IO ()
main = do
    print (quicksort [6, 2, 4, 3, 5, 7, 1 :: Int])
    print (quicksort [10, 7, 8, 9, 1, 5 :: Int])
    print (quicksort [1, 2, 3, 4, 5, 6 :: Int])
    print (quicksort [6, 5, 4, 3, 2, 1 :: Int])
    print (quicksort [4, 1, 4, 2, 4, 3, 4 :: Int])
    print (quicksort ([] :: [Int]))
    print (quicksort [1 :: Int])
