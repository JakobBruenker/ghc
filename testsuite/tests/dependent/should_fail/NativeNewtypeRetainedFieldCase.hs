{-# LANGUAGE DependentTypes #-}

-- A retained constructor field cannot have a newtype domain. A nested
-- constructor match under such a field failed Core Lint.
module NativeNewtypeRetainedFieldCase where

import Data.Proxy (Proxy (Proxy))

data Nat = Zero | Succ Nat

newtype Wrap = MkWrap Nat

data Box where
  MkBox :: foreach (w :: Wrap) -> Proxy w -> Box

f :: Box -> Bool
f (MkBox (MkWrap (Succ _)) _) = True
f _ = False
