{-# LANGUAGE DependentTypes, LinearTypes, ListTuplePuns #-}
-- Linear operands after a retained column need one shared constructor
-- branch, so nested retained patterns cannot come with them.
module NativeNestedRetainedLinearFail where

data Nat = Z | S Nat

data Fin (n :: Nat) where
  FZ :: Fin (S n)
  FS :: Fin n -> Fin (S n)

len :: [a] -> Nat
len [] = Z
len (_ : xs) = S (len xs)

pickTwo :: forall a. foreach (xs :: [a]) -> Fin (len xs) %1 -> a
pickTwo (x : []) FZ = x
pickTwo (_ : (y : _)) (FS FZ) = y
