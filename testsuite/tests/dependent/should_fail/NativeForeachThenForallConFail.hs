{-# LANGUAGE DependentTypes #-}
module NativeForeachThenForallConFail where

import Data.Kind (Type)

data Nat = Z | S Nat

data Vec (a :: Type) (n :: Nat) where
  VNil :: Vec a Z
  VCons :: a -> Vec a n -> Vec a (S n)

-- An erased binder or a context after a foreach field is not supported yet.
data T a where
  MkT :: foreach (n :: Nat) -> forall a. Vec a n -> T a

data U where
  MkU :: Int -> foreach (n :: Nat) -> forall a. Show a => Vec a n -> U
