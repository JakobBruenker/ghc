{-# LANGUAGE DependentTypes #-}
module GhciScopeDefs where

import Data.Kind (Type)
import GHC.Tuple (Unit)

data Nat = Zero | Succ Nat

data Fin (n :: Nat) where
  FZ :: Fin (Succ n)
  FS :: Fin n -> Fin (Succ n)

-- A main function in scope must not change the prompt module's exports.
main :: IO Unit
main = pure ()
