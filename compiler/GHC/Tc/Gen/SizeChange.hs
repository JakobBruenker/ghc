-- | Size-change termination for call graphs.
-- See Note [Size-change termination].
module GHC.Tc.Gen.SizeChange
  ( SctRel (..)
  , SctGraph (..)
  , mkSctGraph
  , composeSct
  , checkSctGraphs
  ) where

import GHC.Prelude

import Data.List (sortBy)
import qualified Data.Set as Set

{- Note [Size-change termination]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Certify termination of self-recursive and mutually recursive nominal
`SourceTable` equations using the Size-Change Termination (SCT) criterion of
Lee, Jones, and Ben-Amram (POPL 2001, Theorem 4):
  1. For each call from function `f` (with pattern row `pats`) to `g` (with
     argument list `args`) in the SCC, build a `SctGraph f g` containing:
       * `i ->_strict j` when `args !! j` syntactically equals `corePatToRhs sub`
         for a strict constructor subpattern `sub` of `pats !! i`;
       * `i ->_eq j` when `args !! j` syntactically equals `corePatToRhs (pats !! i)`.
     Nested recursive calls (such as `ack m (ack (S m) n)`) emit separate
     call graphs for both the inner and outer calls.
     `buildCallSctGraph` in GHC.Tc.Gen.SourceTable builds these graphs.
  2. Compute the transitive closure of the call graphs under edge composition
     (retaining the stronger `SctStrict` bound when two paths connect `(i, k)`),
     bounded at 512 graphs so pathological specifications fail closed cleanly.
  3. Accept iff every idempotent self-loop graph `G` (`G ; G == G`) in the
     closure contains at least one strict diagonal edge `(i, i) -> SctStrict`.
-}

-- | The size relation of one edge: the argument is equal to, or strictly
-- smaller than, the parameter.
data SctRel = SctEq | SctStrict
  deriving (Eq, Ord)

-- | A size-change graph from the parameters of one function to the
-- arguments of a call to another. See Note [Size-change termination].
data SctGraph = SctGraph !Int !Int ![((Int, Int), SctRel)]
  deriving (Eq, Ord)

-- | Build a graph, keeping the stronger relation for each pair of positions.
mkSctGraph :: Int -> Int -> [((Int, Int), SctRel)] -> SctGraph
mkSctGraph src dst raw =
  SctGraph src dst (foldr insertEdge [] (sortBy (\(k1, _) (k2, _) -> compare k1 k2) raw))
  where
    insertEdge (k, r) ((k', r') : rest) | k == k' = (k, max r r') : rest
    insertEdge e rest                             = e : rest

-- | Compose two graphs when the target of the first is the source of the second.
composeSct :: SctGraph -> SctGraph -> Maybe SctGraph
composeSct (SctGraph f1 g1 es1) (SctGraph g2 h2 es2)
  | g1 /= g2  = Nothing
  | otherwise = Just $ mkSctGraph f1 h2
      [ ((i, k), comp r1 r2)
      | ((i, j1), r1) <- es1
      , ((j2, k), r2) <- es2
      , j1 == j2 ]
  where
    comp SctStrict _       = SctStrict
    comp _       SctStrict = SctStrict
    comp SctEq   SctEq     = SctEq

-- | The size-change termination test. See Note [Size-change termination].
checkSctGraphs :: [SctGraph] -> Bool
checkSctGraphs [] = True
checkSctGraphs initial = case closeSet (Set.fromList initial) of
    Nothing      -> False
    Just closure -> all validIdempotent (Set.toList closure)
  where
    maxGraphs = 512
    closeSet cur
      | Set.size cur > maxGraphs = Nothing
      | otherwise =
          let gs   = Set.toList cur
              more = Set.fromList [ g' | g1 <- gs, g2 <- gs, Just g' <- [composeSct g1 g2] ]
              next = Set.union cur more
          in if Set.size next == Set.size cur then Just cur else closeSet next
    validIdempotent g@(SctGraph f h es)
      | f == h, composeSct g g == Just g = any (\((i, j), r) -> i == j && r == SctStrict) es
      | otherwise                        = True
