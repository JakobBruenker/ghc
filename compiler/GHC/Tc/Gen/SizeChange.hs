-- | Size-change termination for call graphs.
-- See Note [Size-change termination].
module GHC.Tc.Gen.SizeChange
  ( SctRel (..)
  , SctGraph (..)
  , mkSctGraph
  , composeSct
  , SizePat (..)
  , SizeArg (..)
  , sizeRel
  , callGraph
  , SctVerdict (..)
  , sizeChange
  , checkSctGraphs
  ) where

import GHC.Prelude

import GHC.Core.DataCon (DataCon)
import GHC.Core.TyCo.Compare (eqTypes)
import GHC.Core.TyCo.Rep (Type)
import GHC.Types.Id (Id)
import GHC.Utils.Misc (equalLength)

import Data.List (sortBy)
import qualified Data.Map.Strict as Map

{- Note [Size-change termination]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Certify termination of self-recursive and mutually recursive nominal
`SourceTable` equations using the Size-Change Termination (SCT) criterion of
Lee, Jones, and Ben-Amram (POPL 2001, Theorem 4):
  1. For each call from function `f` (with pattern row `pats`) to `g` (with
     argument list `args`) in the SCC, build a `SctGraph f g` (`callGraph`)
     containing:
       * `i ->_strict j` when `args !! j` syntactically equals a strict
         constructor subpattern of `pats !! i`;
       * `i ->_eq j` when `args !! j` syntactically equals `pats !! i`.
     `sizeRel` compares one argument with one pattern.
     Nested recursive calls (such as `ack m (ack (S m) n)`) emit separate
     call graphs for both the inner and outer calls.
  2. Compute the transitive closure of the call graphs under edge composition
     (retaining the stronger `SctStrict` bound when two paths connect `(i, k)`),
     bounded at 512 graphs so pathological specifications fail closed cleanly.
  3. Accept iff every idempotent self-loop graph `G` (`G ; G == G`) in the
     closure contains at least one strict diagonal edge `(i, i) -> SctStrict`.

The closure uses a worklist: it composes each new graph only with the
generators, that is the graphs of step 1. Composition is associative, so
every composite is a composite of generators, and this gives the same closure
as composing all pairs. The closure fails at the same size as before. For a
failure, `sizeChange` returns the idempotent graph and the generators that
compose it, so that a message can name the calls.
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

-- | The pattern of one parameter in a row.
data SizePat = SizeVar !Id | SizeCon !DataCon ![Type] ![SizePat]

-- | An argument of a call, as far as a pattern can describe it.
data SizeArg
  = ArgVar !Id
  | ArgCon !DataCon ![Type] ![SizeArg]
  | ArgOther

patArg :: SizePat -> SizeArg
patArg (SizeVar v)        = ArgVar v
patArg (SizeCon dc ts ps) = ArgCon dc ts (map patArg ps)

strictSubPats :: SizePat -> [SizePat]
strictSubPats (SizeVar _)      = []
strictSubPats (SizeCon _ _ ps) = ps ++ concatMap strictSubPats ps

sameArg :: SizeArg -> SizeArg -> Bool
sameArg (ArgVar a) (ArgVar b) = a == b
sameArg (ArgCon dc1 ts1 as1) (ArgCon dc2 ts2 as2) =
  dc1 == dc2 && equalLength ts1 ts2 && eqTypes ts1 ts2 &&
  equalLength as1 as2 && and (zipWith sameArg as1 as2)
sameArg _ _ = False

-- | Compare an argument with the pattern of a parameter.
-- See Note [Size-change termination].
sizeRel :: SizePat -> SizeArg -> Maybe SctRel
sizeRel pat arg
  | any (sameArg arg . patArg) (strictSubPats pat) = Just SctStrict
  | sameArg arg (patArg pat)                        = Just SctEq
  | otherwise                                       = Nothing

-- | The graph of one call from function @src@, in a row with the parameter
-- patterns @pats@, to function @dst@ with the arguments @args@.
callGraph :: Int -> [SizePat] -> Int -> [SizeArg] -> SctGraph
callGraph src pats dst args = mkSctGraph src dst
  [ ((i, j), rel)
  | (i, pat_i) <- zip [0 ..] pats
  , (j, arg_j) <- zip [0 ..] args
  , Just rel <- [sizeRel pat_i arg_j] ]

-- | The result of the size-change test.
data SctVerdict
  = SctTerminates
  | SctNoDecrease !SctGraph ![Int]
    -- ^ An idempotent self-loop without a strict diagonal edge, and the
    -- indices of the generators whose composition gives it
  | SctTooLarge
    -- ^ The closure has more than 512 graphs

-- | The size-change termination test. A witness names generators by their
-- index in the argument list. See Note [Size-change termination].
sizeChange :: [SctGraph] -> SctVerdict
sizeChange initial = go closure0 (Map.toList closure0)
  where
    maxGraphs = 512
    gens      = zip [0 :: Int ..] initial
    closure0  = Map.fromListWith (\_new old -> old) [ (g, [i]) | (i, g) <- gens ]

    go closure _
      | Map.size closure > maxGraphs = SctTooLarge
    go closure [] = check closure
    go closure ((g, path) : todo) =
      let step (m, acc) (i, h) = case composeSct g h of
            Just g' | not (g' `Map.member` m) ->
              let path' = path ++ [i] in (Map.insert g' path' m, (g', path') : acc)
            _ -> (m, acc)
          (closure', new) = foldl' step (closure, []) gens
      in go closure' (todo ++ reverse new)

    check closure = case [ kv | kv@(g, _) <- Map.toList closure, noDecrease g ] of
      (g, path) : _ -> SctNoDecrease g path
      []            -> SctTerminates

    noDecrease g@(SctGraph f h es) =
      f == h && composeSct g g == Just g &&
      not (any (\((i, j), r) -> i == j && r == SctStrict) es)

-- | Does the size-change test accept the graphs?
checkSctGraphs :: [SctGraph] -> Bool
checkSctGraphs gs = case sizeChange gs of
  SctTerminates -> True
  _             -> False
