-- | Size-change termination for call graphs.
-- See Note [Size-change termination].
module GHC.Tc.Gen.SizeChange
  ( SctRel (..)
  , SctGraph (..)
  , Shape (..)
  , mkSctGraph
  , composeSct
  , SizePat (..)
  , SizeArg (..)
  , SctOptions (..)
  , basicSct
  , extendedSct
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
import GHC.Types.Name (getName, stableNameCmp)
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

Two options make the test stronger (`extendedSct`). The source tables use
`basicSct`, so the set of tables that GHC certifies does not depend on them.

* The extended order. An argument `c ts` is smaller than the pattern `c ps`
  when each `t` is smaller than or equal to its `p` and one is smaller. This
  takes the size of a value, not its height (Agda, `compareConArgs` in
  Agda.Termination.TermCheck). An application `f a` of a variable `f` has
  the relation of `f` itself (Abel and Altenkirch, JFP 2002, axiom (2) and
  rule (Rapp)).

* Call contexts. A graph also records the constructor shape of each
  parameter in the calling row, and the shape of each argument when it is
  known. `composeSct` composes two graphs only when the argument shapes of
  the first unify with the parameter shapes of the second. Otherwise no run
  can make the second call right after the first. This is the calling-context
  refinement of Manolios and Vroon (CAV 2006), with constructor patterns as
  the contexts. Omitted compositions describe no run, so the test stays
  sound. A graph is part of the key of the closure with its shapes. So when
  a run repeats a composite graph, its shapes are compatible with
  themselves, and the idempotence test still finds it.

With both options, the test accepts every function that item 7 of
Note [Indexed GADT decision-tree and continuation compilation] in
GHC.Tc.Gen.SourceClosure accepts. There, every scrutinised parameter is
equal to or smaller than its pattern at every call, and one parameter is
smaller. The parameter at the root of the decision tree has a constructor
pattern in every row, so it has a `SctEq` or `SctStrict` diagonal edge in
every graph. A feasible chain in which it stays equal stays in one root
branch, so the argument repeats for the next parameter of that branch. At a
leaf every scrutinised parameter is equal, which contradicts the strict
decrease of that row's call.
-}

-- | The size relation of one edge: the argument is equal to, or strictly
-- smaller than, the parameter.
data SctRel = SctEq | SctStrict
  deriving (Eq, Ord)

-- | The constructor shape of a value, as far as it is known.
data Shape = ShapeAny | ShapeCon !DataCon ![Shape]

instance Eq Shape where
  a == b = compare a b == EQ

-- | A deterministic order, so that the closure and its witness do not
-- depend on uniques.
instance Ord Shape where
  compare ShapeAny ShapeAny = EQ
  compare ShapeAny ShapeCon{} = LT
  compare ShapeCon{} ShapeAny = GT
  compare (ShapeCon c1 s1) (ShapeCon c2 s2) =
    case stableNameCmp (getName c1) (getName c2) of
      EQ  -> compare s1 s2
      ord -> ord

-- | Can two shapes describe the same value?
unifyShape :: Shape -> Shape -> Bool
unifyShape ShapeAny _ = True
unifyShape _ ShapeAny = True
unifyShape (ShapeCon c1 s1) (ShapeCon c2 s2) =
  c1 == c2 && equalLength s1 s2 && and (zipWith unifyShape s1 s2)

-- | A size-change graph from the parameters of one function to the
-- arguments of a call to another. The two shape lists are the call context;
-- they are empty when the context is not tracked.
-- See Note [Size-change termination].
data SctGraph = SctGraph
  { sg_src        :: !Int
  , sg_dst        :: !Int
  , sg_src_shapes :: ![Shape]
  , sg_dst_shapes :: ![Shape]
  , sg_edges      :: ![((Int, Int), SctRel)]
  }
  deriving (Eq, Ord)

-- | Build a graph, keeping the stronger relation for each pair of positions.
mkSctGraph :: Int -> [Shape] -> Int -> [Shape] -> [((Int, Int), SctRel)] -> SctGraph
mkSctGraph src src_shapes dst dst_shapes raw =
  SctGraph src dst src_shapes dst_shapes
    (foldr insertEdge [] (sortBy (\(k1, _) (k2, _) -> compare k1 k2) raw))
  where
    insertEdge (k, r) ((k', r') : rest) | k == k' = (k, max r r') : rest
    insertEdge e rest                             = e : rest

-- | Compose two graphs when the target of the first is the source of the
-- second and their call contexts are compatible.
composeSct :: SctGraph -> SctGraph -> Maybe SctGraph
composeSct (SctGraph f1 g1 s1 d1 es1) (SctGraph g2 h2 s2 d2 es2)
  | g1 /= g2                             = Nothing
  | not (and (zipWith unifyShape d1 s2)) = Nothing
  | otherwise = Just $ mkSctGraph f1 s1 h2 d2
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
  | ArgApp !Id         -- ^ A variable applied to arguments
  | ArgOther

-- | How to compare arguments with patterns, and whether to record call
-- contexts. See Note [Size-change termination].
data SctOptions = SctOptions
  { sct_extended_order :: !Bool
  , sct_contexts       :: !Bool
  }

-- | The order and the graphs of the source tables.
basicSct :: SctOptions
basicSct = SctOptions { sct_extended_order = False, sct_contexts = False }

-- | The extended order, with call contexts.
extendedSct :: SctOptions
extendedSct = SctOptions { sct_extended_order = True, sct_contexts = True }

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
sizeRel :: SctOptions -> SizePat -> SizeArg -> Maybe SctRel
sizeRel opts pat arg
  | any (sameArg arg . patArg) (strictSubPats pat) = Just SctStrict
  | sameArg arg (patArg pat)                        = Just SctEq
  | sct_extended_order opts                         = extended
  | otherwise                                       = Nothing
  where
    extended = case (arg, pat) of
      (ArgApp f, _) -> sizeRel opts pat (ArgVar f)
      (ArgCon dc ts as, SizeCon dc' ts' ps)
        | dc == dc', equalLength ts ts', eqTypes ts ts', equalLength as ps
        , Just rels <- sequence (zipWith (sizeRel opts) ps as)
        -> Just (if SctStrict `elem` rels then SctStrict else SctEq)
      _ -> Nothing

patShape :: SizePat -> Shape
patShape (SizeVar _)       = ShapeAny
patShape (SizeCon dc _ ps) = ShapeCon dc (map patShape ps)

-- | The shape of an argument: the shape of the pattern it equals, or of its
-- constructor.
argShape :: [SizePat] -> SizeArg -> Shape
argShape pats arg
  | p : _ <- [ p | p <- pats, sameArg arg (patArg p) ] = patShape p
  | ArgCon dc _ as <- arg = ShapeCon dc (map (argShape pats) as)
  | otherwise = ShapeAny

-- | The graph of one call from function @src@, in a row with the parameter
-- patterns @pats@, to function @dst@ with the arguments @args@.
callGraph :: SctOptions -> Int -> [SizePat] -> Int -> [SizeArg] -> SctGraph
callGraph opts src pats dst args =
  mkSctGraph src src_shapes dst dst_shapes
    [ ((i, j), rel)
    | (i, pat_i) <- zip [0 ..] pats
    , (j, arg_j) <- zip [0 ..] args
    , Just rel <- [sizeRel opts pat_i arg_j] ]
  where
    (src_shapes, dst_shapes)
      | sct_contexts opts = (map patShape pats, map (argShape pats) args)
      | otherwise         = ([], [])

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

    noDecrease g@(SctGraph f h _ _ es) =
      f == h && composeSct g g == Just g &&
      not (any (\((i, j), r) -> i == j && r == SctStrict) es)

-- | Does the size-change test accept the graphs?
checkSctGraphs :: [SctGraph] -> Bool
checkSctGraphs gs = case sizeChange gs of
  SctTerminates -> True
  _             -> False
