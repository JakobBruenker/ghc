{-# LANGUAGE DependentTypes #-}

-- A signature cannot have a newtype foreach domain. A call with a
-- constructed newtype argument from another module crashed CorePrep at
-- -O0.
module NativeNewtypeRetainedSig where

import Data.Proxy (Proxy (Proxy))

data Nat = Zero | Succ Nat

newtype Wrap = MkWrap Nat

f :: foreach (w :: Wrap) -> Proxy w -> Int
f _ _ = 1
