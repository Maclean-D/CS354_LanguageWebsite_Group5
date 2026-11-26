module Main where

import LiquidHaskell

-- Work for Proofers:
-- 1. Length Preservation (always returns a list of the same length) (Modify refinement type of quicksort)
-- 2. Sortedness (the output list is always sorted) (Create new section)
-- 3. Partition Correctness (left >= pivot and right < pivot) (Create new section and modify refinement type of partition)

-- Partition
{-@ partition :: {xs:[Int] | len xs > 0} -> ([Int], Int, [Int]) @-}
partition :: [Int] -> ([Int], Int, [Int])
partition xs =
    let pivot  = last xs
        front  = init xs
        left   = [x | x <- front, x <= pivot]
        right  = [x | x <- front, x > pivot]
    in (left, pivot, right)

-- Quicksort implementation
{-@ quicksort :: [Int] -> [Int] @-}
quicksort :: [Int] -> [Int]
quicksort []  = []
quicksort [x] = [x]
quicksort xs =
    let (left, pivot, right) = partition xs
    in quicksort left ++ [pivot] ++ quicksort right

main :: IO ()
-- Basic Test Cases
main = do
    print (quicksort [6, 2, 4, 3, 5, 7, 1]) 
    print (quicksort [10, 7, 8, 9, 1, 5]) --Different Numbers
    print (quicksort [1, 2, 3, 4, 5, 6]) --Sorted
    print (quicksort [6, 5, 4, 3, 2, 1]) --Reverse
    print (quicksort [4, 1, 4, 2, 4, 3, 4]) --Duplicates
    print (quicksort []) --Empty
    print (quicksort [1]) --Single Element
