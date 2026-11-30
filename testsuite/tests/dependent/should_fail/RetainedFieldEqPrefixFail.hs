{-# LANGUAGE DependentTypes #-}
-- A context after the fields cannot be combined with a context before them,
-- or with an existential type variable.
module RetainedFieldEqPrefixFail where

data Nat = Z | S Nat

data T a (m :: Nat) where
  MkT :: Show a => foreach (n :: Nat) -> (m ~ S n) => T a m

data U (m :: Nat) where
  MkU :: foreach (n :: Nat) -> (m ~ k) => U m
