{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE PatternSynonyms #-}
module Main where

import GHC.Tuple (Unit)
import GHC.Types (List)

-- Draft proposal #473 accepts an existential argument in a pattern synonym
-- type. See NativeExistsPatSynSpineFail for a rejected result.

data T where
  MkT :: (exists a. List a) -> T

pattern Q :: (exists a. List a) -> T
pattern Q xs = MkT xs

size :: T -> Int
size (Q xs) = length xs

main :: IO Unit
main = print (size (Q [True, False]), size (Q "abc"))
