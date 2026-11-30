{-# OPTIONS_GHC -fplugin=LiquidHaskell #-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--exactdc" @-}
{-@ LIQUID "--no-termination" @-}

module Main where

import LiquidHaskell
import Language.Haskell.Liquid.ProofCombinators

{-@ type NEList = {v:[Int] | len v > 0} @-}

-- Partition
{-@
partitionLH :: NEList
          -> ([Int], Int, [Int])
@-}
partitionLH :: [Int] -> ([Int], Int, [Int])
partitionLH xs =
    let pivot  = last xs
        front  = init xs
        left   = [x | x <- front, x <= pivot]
        right  = [x | x <- front, x > pivot]
    in (left, pivot, right)

-- Quicksort implementation
{-@ reflect quicksort @-}
{-@ quicksort :: [Int] -> [Int] @-}
quicksort :: [Int] -> [Int]
quicksort []  = []
quicksort [x] = [x]
quicksort xs =
    let (left, pivot, right) = partitionLH xs
    in quicksort left ++ [pivot] ++ quicksort right

-- Quicksort Proofs
{-@ quicksortNil :: { quicksort [] == [] } @-}
quicksortNil :: Proof
quicksortNil
  = quicksort []
  ==. []
  *** QED

{-@ quicksortSingleton :: x:Int -> { quicksort [x] == [x] } @-}
quicksortSingleton :: Int -> Proof
quicksortSingleton x
  =   quicksort [x]
  ==. [x]
  *** QED

{-@ quicksortIdempotent1 :: x:Int -> { quicksort (quicksort [x]) == quicksort [x] } @-}
quicksortIdempotent1 :: Int -> Proof
quicksortIdempotent1 x
  =   quicksort (quicksort [x])
  ==. quicksort [x]
  *** QED

{-@ quicksortIdempotent2 :: x:Int -> { quicksort (quicksort [x]) == [x] } @-}
quicksortIdempotent2 :: Int -> Proof
quicksortIdempotent2 x
  =   quicksort (quicksort [x])
  ==. quicksort [x]
  ==. [x]
  *** QED

{-@ quicksortLengthEmpty :: { len (quicksort []) == len [] } @-}
quicksortLengthEmpty :: Proof
quicksortLengthEmpty = ()

-- Sortedness Proofs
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

-- Quicksort + Sortedness Proofs
{-@ quicksortSortedEmpty :: { isSorted (quicksort []) } @-}
quicksortSortedEmpty :: Proof
quicksortSortedEmpty
  =   isSorted (quicksort [])
  ==. isSorted []
  ==. True
  *** QED

{-@ quicksortSortedSingleton :: x:Int -> { isSorted (quicksort [x]) } @-}
quicksortSortedSingleton :: Int -> Proof
quicksortSortedSingleton x
  =   isSorted (quicksort [x])
  ==. isSorted [x]
  ==. True
  *** QED

-- Basic Test Cases
main :: IO ()
main = do
    print (quicksort [6, 2, 4, 3, 5, 7, 1])
    print (quicksort [10, 7, 8, 9, 1, 5])
    print (quicksort [1, 2, 3, 4, 5, 6])
    print (quicksort [6, 5, 4, 3, 2, 1])
    print (quicksort [4, 1, 4, 2, 4, 3, 4])
    print (quicksort [])
    print (quicksort [1])