{-# LANGUAGE DependentTypes #-}
-- Construct and match an imported retained constructor with reordered
-- quantifiers.
module Main where

import NativeRetainedFieldOrderProv

local :: R a e -> Nat
local (MkR v _ _) = S v

main = do
  print (toInt (projR (MkR (S Z) MkP MkP :: R Z (S Z))))
  print (toInt (local (MkR Z MkP MkP :: R (S Z) Z)))
