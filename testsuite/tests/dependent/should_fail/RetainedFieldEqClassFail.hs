{-# LANGUAGE DependentTypes #-}
-- A context after a retained field can contain only equalities.
module RetainedFieldEqClassFail where

data Nat = Z | S Nat

data T a where
  MkT :: foreach (n :: Nat) -> Show a => T a
