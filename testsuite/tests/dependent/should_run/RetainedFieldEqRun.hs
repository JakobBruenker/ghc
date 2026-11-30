{-# LANGUAGE DependentTypes #-}
-- Build and match constructors with an equality context after the retained
-- field, from another module. The arguments are literals and variables.
module Main where

import RetainedFieldEqLib

describe :: Cmp m n -> String
describe (LTNat z) = "LT " ++ show (natToInt (S z))
describe EQNat     = "EQ"
describe (GTNat z) = "GT " ++ show (natToInt (S z))

-- The client match uses the equalities that the interface supplies.
stretch :: foreach (n :: Nat) -> Vec (S Z) Char -> Vec n Char
stretch n xs = case cmp (S Z) n of
  LTNat z -> vappend xs (vcopies (S z) '-')
  EQNat   -> xs
  GTNat z -> vtake n (S z) xs

-- The match gives n ~ plus (S Z) (S z).
pad :: CmpA (S Z) n -> Vec n Char
pad (LTNatA z) = vappend ('a' :> V0) (vcopies (S z) '+')

-- The interior equality makes the vector non-empty.
frameHead :: Framed n -> Char
frameHead (Framed _ (c :> _)) = c

main = do
  putStrLn (describe (LTNat (S Z) :: Cmp Z (S (S Z))))
  putStrLn (describe (GTNat Z :: Cmp (S Z) Z))
  mapM_ (\(a, b) -> let m = intToNat a
                        n = intToNat b
                    in putStrLn (describe (cmp m n)))
        [(2, 5), (3, 3), (4, 1)]
  let four = intToNat 4 in putStrLn (vstr (procrustes '.' (S (S Z)) four ('a' :> 'b' :> V0)))
  mapM_ (\k -> let n = intToNat k in putStrLn (vstr (stretch n ('a' :> V0)))) [0, 1, 3]
  let two = intToNat 2 in putStrLn (vstr (pad (LTNatA two)))
  putStrLn [frameHead (Framed (S Z) ('x' :> 'y' :> V0))]
