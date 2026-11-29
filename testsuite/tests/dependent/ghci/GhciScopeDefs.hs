{-# LANGUAGE DependentTypes #-}
module GhciScopeDefs where

import Data.Kind (Type)

data Nat = Zero | Succ Nat

data Fin (n :: Nat) where
  FZ :: Fin (Succ n)
  FS :: Fin n -> Fin (Succ n)
