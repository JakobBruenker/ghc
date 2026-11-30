{-# LANGUAGE DependentTypes #-}
-- A type uses isRed, so GHC checks isRed in an early batch. The body of
-- isRed uses an instance of this module.
module NativeTableLocalInstanceType where

import Data.Type.Equality ((:~:) (..))

data Colour = Red | Green

instance Eq Colour where
  Red   == Red   = True
  Green == Green = True
  _     == _     = False

isRed :: Colour -> Bool
isRed Red = True
isRed c   = c == Red

type Answer = isRed 'Green

redIsRed :: isRed 'Red :~: 'True
redIsRed = Refl
