{-# LANGUAGE DependentTypes #-}
-- An equality context between fields is not supported yet.
module RetainedFieldEqBetweenFail where

data Nat = Z | S Nat

data T (m :: Nat) where
  MkT :: foreach (n :: Nat) -> (m ~ S n) => Int -> T m
