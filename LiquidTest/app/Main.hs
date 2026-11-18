module Main where

import LiquidHaskell

{-@ incr :: Int -> Int @-}
incr :: Int -> Int
incr x = x + 1

main :: IO ()
main = print (incr 5)