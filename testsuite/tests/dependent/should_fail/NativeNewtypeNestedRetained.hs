{-# LANGUAGE DependentTypes #-}

-- A newtype nested in a data domain is not a structural index. A match
-- through it in a retained field, or a constructed argument through it, is
-- rejected. The match failed Core Lint before.
module NativeNewtypeNestedRetained where

import Data.Proxy (Proxy (..))

data Nat = Zero | Succ Nat

newtype Wrap = MkWrap Nat

data Pair = MkPair Wrap Nat

data Box where
  MkBox :: foreach (p :: Pair) -> Proxy p -> Box

f :: foreach (p :: Pair) -> Proxy p -> Int
f _ _ = 0

g :: Box -> Int
g (MkBox (MkPair (MkWrap (Succ _)) _) _) = 1
g _ = 0

constructed :: Int
constructed = f (MkPair (MkWrap (Succ Zero)) Zero) Proxy
