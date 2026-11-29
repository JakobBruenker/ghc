{-# LANGUAGE DependentTypes #-}
{-# OPTIONS_GHC -O0 #-}
module NativeClosedCallPartialTableProv (Nat (..), accPlus (..)) where

data Nat = Zero | Succ Nat

-- At -O0 the table of accPlus has only the Zero equation.
accPlus :: Nat -> Nat -> Nat
accPlus m n = go m n
  where
    go Zero acc = acc
    go (Succ k) acc = go k (Succ acc)
