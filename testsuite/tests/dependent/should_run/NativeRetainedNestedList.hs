{-# LANGUAGE DependentTypes #-}

-- A retained field is the result index of its constructor, and its domain
-- reaches one datatype at two instantiations: List E reaches List T through
-- E and T.
module Main where

import Data.Kind (Type)
import GHC.List (List)
import GHC.Tuple (Unit)

data T = Leaf | Node (List T)

data E = MkE T

type IsT :: List T -> Type
data IsT ts where
  IsT :: foreach (h :: List T) -> IsT h

type IsEs :: List E -> Type
data IsEs es where
  IsEs :: foreach (h :: List E) -> IsEs h

type IsTss :: List (List T) -> Type
data IsTss tss where
  IsTss :: foreach (h :: List (List T)) -> IsTss h

sizeT :: T -> Int
sizeT Leaf = 1
sizeT (Node ts) = 1 + sum (map sizeT ts)

sizeEs :: IsEs h -> Int
sizeEs (IsEs h) = sum [sizeT t | MkE t <- h]

sizeTss :: IsTss h -> Int
sizeTss (IsTss h) = sum (map (sum . map sizeT) h)

known :: IsEs (MkE Leaf : MkE (Node (Leaf : [])) : [])
known = IsEs [MkE Leaf, MkE (Node [Leaf])]

main :: IO Unit
main = do
  print (sizeEs (IsEs [MkE Leaf, MkE (Node [Leaf, Node []])]))
  print (sizeEs known)
  print (sizeTss (IsTss [[Leaf], [Node [Leaf]]]))
