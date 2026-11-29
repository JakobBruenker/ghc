{-# LANGUAGE DependentTypes #-}

-- A retained constructor field cannot have a newtype domain. A match on
-- the newtype constructor under such a field crashed CorePrep at -O0.
module NativeNewtypeRetainedFieldMatch where

import Data.Proxy (Proxy (Proxy))

data Nat = Zero | Succ Nat

newtype Wrap = MkWrap Nat

data Box where
  MkBox :: foreach (w :: Wrap) -> Proxy w -> Box

toInt :: Nat -> Int
toInt Zero = 0
toInt (Succ k) = 1 + toInt k

useP :: foreach (n :: Nat) -> Proxy ('MkWrap n) -> Int
useP n _ = toInt n

f :: Box -> Int
f (MkBox (MkWrap n) p) = useP n p
