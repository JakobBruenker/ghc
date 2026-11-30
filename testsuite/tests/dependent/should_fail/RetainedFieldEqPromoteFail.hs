{-# LANGUAGE DependentTypes #-}
-- A constructor with an equality context after its fields cannot be
-- promoted, because a kind cannot contain constraints.
module RetainedFieldEqPromoteFail where

data Nat = Z | S Nat

plus :: Nat -> Nat -> Nat
plus Z n = n
plus (S m) n = S (plus m n)

data CmpB (m :: Nat) (n :: Nat) where
  LTNatB :: foreach (z :: Nat) -> (n ~ plus m (S z)) => CmpB m n

type X = 'LTNatB 'Z
