-- | Totality and strict positivity checks for top-level bindings and
-- algebraic datatypes.
-- See Note [Advisory totality report].
module GHC.Tc.Gen.Totality
  ( TotalityStatus (..)
  , TotalityReason (..)
  , checkModuleTotality
  , setTotalityVerdicts
  , copyTotalityVerdicts
  ) where

import GHC.Prelude

import GHC.Builtin.KnownKeys
  ( patErrorIdKey, recConErrorIdKey, recSelErrorIdKey, typeErrorIdKey, unpackCStringAppendIdKey
  , unpackCStringAppendUtf8IdKey, unpackCStringFoldrIdKey, unpackCStringFoldrUtf8IdKey
  , unpackCStringIdKey, unpackCStringUtf8IdKey, cstringLengthIdKey
  , unsafeCoercePrimIdKey, unsafeEqualityProofIdKey, withDictClassKey
  , cONSTRAINTTyConKey, tYPETyConKey )
import GHC.Builtin.PrimOps (primOpOkForSpeculation)
import GHC.Core (Alt (..), AltCon (..), Bind (..), CoreExpr, CoreProgram, Expr (..), bindersOfBinds, collectArgs, isValArg)
import GHC.Core.Class (classKey)
import GHC.Core.Coercion (coercionLKind, coercionRKind)
import GHC.Core.Coercion.Axiom (CoAxBranch, coAxBranchRHS, coAxiomBranches, fromBranches)
import GHC.Core.DataCon (DataCon, dataConFullSig, dataConOrigArgTys, dataConUnivTyVars, dataConTyCon, eqSpecPreds)
import GHC.Core.FamInstEnv (FamInstEnvs, normaliseTypeWithFuel)
import GHC.Core.FVs (exprSomeFreeVarsList)
import GHC.Core.Multiplicity (scaledThing)
import GHC.Core.Predicate (Pred (..), classifyPredType, isEqualityClass)
import GHC.Core.Reduction (reductionReducedType)
import GHC.Core.Rules (RuleEnv (..), emptyRuleEnv, getRules)
import GHC.Core.Rules.Trust (bootRuleUnit, trustedClosedRule)
import GHC.Core.SimpleOpt (simpleOptExpr)
import GHC.Core.Dependent (hasExistentialExpr, hasNativeDependentExpr)
import GHC.Core.TyCo.Compare (eqTypes)
import GHC.Core.TyCo.FVs (tyCoVarsOfType, tyConsOfType)
import GHC.Core.TyCo.Rep (Coercion, Kind, Type (..))
import GHC.Core.TyCon
  ( TyCon
  , closedFamilyTyConCoAxiom_maybe
  , isAbstractTyCon
  , isAlgTyCon
  , isClassTyCon
  , isFamilyTyCon
  , tyConDataCons
  , tyConName
  , tyConResKind
  , tyConTyVars
  )
import GHC.Core.Type (coreFullView, expandTypeSynonyms, getTyVar_maybe, mkTyVarTys, splitAppTys, substTyWithUnchecked, tcIsLiftedTypeKind, tyConAppTyCon_maybe)
import GHC.Data.Bag (bagToList)
import GHC.Data.Graph.Directed
  ( Node (..)
  , SCC (..)
  , flattenSCC
  , stronglyConnCompFromEdgedVerticesUniq
  )
import GHC.Data.OrdList (fromOL)
import GHC.Driver.Config (initSimpleOpts)
import GHC.Driver.Config.Diagnostic (initDiagOpts)
import GHC.Driver.DynFlags
  ( DumpFlag (Opt_D_dump_totality)
  , DynFlags
  , GeneralFlag (Opt_Hpc, Opt_WriteTotality)
  , WarningFlag (..)
  , gopt
  , gopt_unset
  , initPromotionTickContext
  , wopt
  , wopt_set
  )
import GHC.Driver.Env (HscEnv (..), hscEPS, hscUpdateFlags, hsc_home_unit, hsc_unit_env, hsc_units, hugRulesBelow)
import GHC.Hs
import GHC.HsToCore.Binds (dsTopLHsBinds)
import GHC.HsToCore.Errors.Types (DsMessage (..))
import GHC.HsToCore.Monad (initDs)
import GHC.HsToCore.Pmc.Ppr (pprUncovered)
import GHC.HsToCore.Pmc.Utils (isMatchContextPmChecked)
import GHC.HsToCore.Types (DsGblEnv (..))
import GHC.Tc.Gen.SourceTable (sourceRuleOwners)
import GHC.Tc.Gen.SizeChange
  ( SctVerdict (..), SizeArg (..), SizePat (..), callGraph, extendedSct, sizeChange )
import GHC.Tc.Types (TcGblEnv (..), tcVisibleOrphanMods)
import GHC.Tc.Types.Evidence (HsWrapper, TcEvBinds)
import GHC.Tc.Utils.Monad (updGblEnv)
import GHC.Types.Error
  ( Messages
  , MsgEnvelope (..)
  , addMessage
  , emptyMessages
  , getErrorMessages
  , getWarningMessages
  )
import GHC.Types.Id
  ( Id, idDetails, idInfo, idMult, idName, idType, modifyIdInfo, isClassOpId_maybe, isDFunId, isDataConWorkId_maybe
  , isDataConWrapId_maybe, isDeadEndId, isFCallId, isJoinId, isPrimOpId_maybe )
import GHC.Types.Name
  ( Name
  , getOccName
  , isDefaultMethodOcc
  , isDerivedOccName
  , isExternalName
  , nameModule_maybe
  , nameSrcSpan
  , stableNameCmp
  )
import GHC.Types.Name.Env (NameEnv, emptyNameEnv, extendNameEnvList, isEmptyNameEnv, lookupNameEnv, mkNameEnv, nonDetNameEnvElts)
import GHC.Types.Name.Ppr (mkNamePprCtx)
import GHC.Types.Name.Set (NameSet, elemNameSet, emptyNameSet, extendNameSet, extendNameSetList, mkNameSet, unitNameSet)
import GHC.Types.SrcLoc
  ( GenLocated (..)
  , SrcSpan (..)
  , isGeneratedSrcSpan
  , leftmost_smallest
  , srcSpanStartCol
  , srcSpanStartLine
  , unLoc
  )
import GHC.Types.Totality (ReasonKind (..), TotalityInfo (..), TotalityVerdict (..))
import GHC.Types.TyThing (TyThing (..))
import GHC.Types.TypeEnv (TypeEnv, extendTypeEnv, lookupTypeEnv)
import GHC.Types.Unique (hasKey)
import GHC.Types.Unique.Set (nonDetEltsUniqSet)
import GHC.Types.Var (Var, binderType, binderVar, isId, isInvisibleFunArg, tyVarKind, varType)
import GHC.Types.Var.Env (VarEnv, delVarEnvList, emptyVarEnv, extendVarEnv, lookupVarEnv, mkVarEnv)
import GHC.Types.Var.Set
  ( VarSet
  , delVarSet
  , elemVarSet
  , emptyVarSet
  , extendVarSet
  , extendVarSetList
  , intersectVarSet
  , isEmptyVarSet
  , mkVarSet
  )
import GHC.Unit.External (ExternalPackageState (..))
import GHC.Unit.Home (homeUnitId)
import GHC.Unit.Module (Module, mkModule, moduleName, moduleUnit, moduleUnitId)
import GHC.Unit.Module.Deps (ImportAvails (..))
import GHC.Unit.Module.Env (lookupInstalledModuleEnv)
import GHC.Unit.Types (GenWithIsBoot (..), IsBootInterface (..))
import GHC.Utils.Error (mkMsgEnvelope)
import GHC.Utils.Logger (DumpFormat (FormatText), logHasDumpFlag, putDumpFileMaybe')
import GHC.Types.Id.Info (IdDetails (..), setTotalityInfo, totalityInfo)
import GHC.Utils.Misc (equalLength)
import GHC.Utils.Panic (GhcException)
import GHC.Utils.Outputable

import Control.DeepSeq (rnf)
import Control.Exception (catch, evaluate)
import Control.Monad (mfilter)
import Data.Data (Data, cast, gmapQ)
import Data.IORef (readIORef)
import Data.List (sortBy)
import qualified Data.List as List
import Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import Data.Ord (comparing)
import qualified Data.Semigroup as Semi

{- Note [Advisory totality report]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
GHC Proposal #378 (Section 4.10) keeps Haskell partial by default. Type
conversion, proof erasure, and module interfaces do not assume termination.
At the same time, authors of proofs and indexed programs want local feedback
on strict positivity and whether a function is total; see GHC Proposal #378
(§4.13) and Casinghino, Sjöberg and Weirich (POPL 2014).

These opt-in controls drive checkModuleTotality (none enabled by -Wall or
-XDependentTypes):
  1. -ddump-totality dumps one line per user binding (plus any non-positive
     local datatypes) through GHC's standard dump logger. It never fails
     compilation, even under -Werror.
  2. -Wnon-positive-datatypes emits DsNonPositiveDatatype warnings on user
     data and newtype declarations that contain a non-strictly-positive
     recursive occurrence (including mutual recursion, type families and
     expanded synonyms).
  3. -Wnon-total-bindings emits DsNonTotalBinding warnings on user top-level
     bindings that are not verified as total.
  4. The warning group -Wtotality enables both -Wnon-positive-datatypes and
     -Wnon-total-bindings, so -Werror=totality rejects both as compile errors.

None of these flags alter Core conversion, simplifier rules, or .hi files.
-fwrite-totality records the verdicts in the interface; see
Note [Totality verdicts in interfaces].

A binding is total when, for all finite total arguments, its evaluation to
weak head normal form terminates without an exception and gives a total
value. A function argument is total when it maps total inputs to total
outputs (Danielsson, Hughes, Jansson and Gibbons, "Fast and Loose Reasoning
is Morally Correct", POPL 2006). So `apply f x = f x` is total relative to
`f`. The check does not check productivity: `ones = 1 : ones` is not total.

A binding is `total` when it is covered, its desugared Core meets the
obligations of Note [Totality of desugared Core], and its recursion passes
the size-change test. Otherwise it is `unknown`, with one primary reason
('TotalityReason'). The reasons have a fixed precedence ('reasonRank'), and
among reasons of the same rank the first one in Core order wins, so the
report is deterministic.

The checker classifies every binding of the module, including generated
ones such as record selectors, because user bindings call them. It reports
only user-written bindings.

Why recompute the call graph?
Type inference breaks binding cycles at explicit type signatures (see
Note [Polymorphic recursion] in GHC.Hs.Binds). A signed function in the
zonked AST therefore sits in its own singleton AbsBinds even when it calls
or is called by another top-level function. checkModuleTotality takes the
callees of each binding from the free variables of its desugared Core and
recomputes strongly connected components across all top-level bindings.

Why run pattern-match coverage privately?
In default compilations without -Wincomplete-patterns, the desugarer skips
exhaustiveness warnings in GHC.HsToCore.Pmc.reportWarnings. Conversely,
enabling -Wincomplete-patterns globally would fail under -Werror. Function
desugarBinding runs GHC's pattern-match checker on each binding in a private
DsM state with incomplete-pattern flags enabled and inspects the resulting
DsMessages in memory without emitting warnings. The same run gives the Core
that the classifier inspects.

The private check enables every exhaustiveness flag that GHC has for a match
context ('exhaustiveWarningFlag' in GHC.HsToCore.Pmc.Utils), including
-Wincomplete-patterns-rec-upd for record updates. It also removes the
COMPLETE sets of the module and of its imports ('ds_complete_matches'). GHC
does not verify a COMPLETE pragma, so the pragma is not evidence: with
`{-# COMPLETE A #-}` on `data T = A | B`, `f A = Zero` fails on `B`. The
check still knows the constructors of every data type
('vanillaCompleteMatchTC' in GHC.HsToCore.Pmc.Solver). A match on a pattern
synonym is then always incomplete.

When the check covers a binding, the `patError` calls in its Core are
unreachable, but only if the checker ran on every match of the binding
('allMatchesChecked'): it skips generated matches and some contexts.
Otherwise `patError` is an ordinary bottoming call.
-}

{- Note [Totality of desugared Core]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The classifier works on the desugared Core of each top-level binding, after
the simple optimiser ('totalitySimpleOpt'). Core is small and has no
syntactic sugar: guards, `where` and `let` helpers, `if`, multi-way `if`,
literals, records and `seq` are all ordinary Core. Agda, foetus and Rocq
also check elaborated core terms rather than source syntax.

Units and nodes. A unit is one strongly connected component of the
top-level bindings. Its nodes are the top-level members and every local
`let`, `letrec` or join point binding in them. A node that is bound to a
lambda has the lambda's value binders (dictionary and coercion binders
included) as its own parameters, also when casts separate the lambdas
('splitNodeRhs'). Another `let`-bound value is part of the node that binds
it, but a `letrec`-bound value is a node with no own parameter. A top-level
binding that is only a cast of another one, such as `f = f_inner |> co`
from the desugarer, stands for that one: a call of `f` is a call of
`f_inner`.

Lambda lifting. A local node that is defined inside node N takes the
parameters of N, as they are at the definition, before its own parameters.
A call of the local node passes these parameters unchanged. This is how
Agda gets where-functions: they are module-level functions with the module
parameters. So a helper that passes a captured subterm back to the enclosing
function, as in
    f (Succ n) acc = go acc where go a = f n (Succ a)
gives the call `go -> f` with `n` smaller than the parameter of `f`.

Patterns. Each node keeps one 'SizePat' for each of its parameters. A `case`
on a parameter, or on a variable inside a parameter's pattern, refines that
pattern in the alternative, as `bs_pats` does in GHC.Tc.Gen.SourceTable. A
case binder and a `let` of a variable are aliases. A cast does not change a
size.

Obligations. The walk visits every expression of a node and records these
violations:
  * a call of a bottoming identifier ('isDeadEndId', for example `error` and
    `undefined`; `typeError` of a deferred type error; `recConError` of a
    missing record field). `patError` counts only when the coverage check
    did not cover the binding; see Note [Advisory totality report];
  * a match on, or an application of, a constructor of a non-positive
    TyCon (see Note [Positivity through type families and indices]);
  * a cast whose source or target type reaches a non-positive TyCon. A
    newtype has no match or construction in Core, only a cast, so without
    this rule Curry's paradox through a newtype would pass;
  * any occurrence, as a call or as a value, of a binding or an import whose
    status is not total;
  * a foreign call, a primitive operation that can fail
    ('primOpOkForSpeculation'), and `unsafeEqualityProof`, `unsafeCoerce#`
    and the method of `WithDict`;
  * a TERMINATING pragma on the function. The pragma asserts termination,
    and the check does not take an assertion as a proof, also when it could
    prove the function total (see Note [The TERMINATING pragma] in
    GHC.Tc.Gen.SourceTable). A type-valued function with the pragma has a
    certified table without a termination check, so it is not total either;
  * a method selection on a dictionary that the binding does not bind, and
    an occurrence of a dictionary function or of a dictionary that the
    module binds at the top level. Instances are not checked yet. Equality
    evidence is a coercion, so it is total.

A call of a function-typed or dictionary-typed variable (a parameter, a
lambda-bound variable or a constructor field) is allowed: this is the
relative totality of Note [Advisory totality report]. Strict positivity
makes it sound: without it, a total argument is not well defined.

Termination. The walk records every call of a node of the unit, with the
caller's current patterns and the arguments. The nodes form SCCs. For a
cyclic SCC, the calls between its members give the graphs of the
size-change test, with the extended order and call contexts
(see Note [Size-change termination] in GHC.Tc.Gen.SizeChange). A member
that occurs as a value inside its own SCC, for example `size` in
`mapL size ts` inside `size`, escapes the call graph, so the SCC is not
total.

A function whose result is a type (a large elimination) has the runtime Core
`typeError "evaluated type expression"#`: its equations live only in its
source table. Such a function is total when GHC certified its equations as a
source table, because the certification checks that the equations
terminate (see Note [Certifying source equations from Core] in
GHC.Tc.Gen.SourceTable). The walk does not apply to its runtime Core, but
its coverage check does. A type-valued function without a certified table
is not total.
-}

-- | Totality classification for one binding.
-- See Note [Advisory totality report].
data TotalityStatus
  = Total
  | NotTotal !TotalityReason

-- | Why a binding is not verified as total. See Note [Advisory totality report].
data TotalityReason
  = MissingCases !SDoc
    -- ^ The coverage check found an uncovered case
  | PartialSelector !Name
    -- ^ A field selector that some constructors do not have
  | CallsBottom !Name
    -- ^ A call of a function that diverges or raises an exception
  | DeferredTypeError
  | MissingRecordField
  | NonPositiveType !Name
    -- ^ A match, construction or cast at a non-positive datatype
  | EscapingRecursion !Name
    -- ^ A recursive function occurs as a value inside its own recursion
  | NoDecrease ![Name]
    -- ^ The size-change test found a cycle of calls without a decrease
  | TooManyGraphs
  | CallsNotTotal !Name !TotalityReason
    -- ^ A binding of this module that is not total
  | CallsUnclassified !Name
    -- ^ A binding of this module that the checker did not classify
  | CallsImported !Name !ReasonKind !(Maybe Name)
    -- ^ An imported function whose recorded verdict is not total
  | CallsSourceImport !Name
    -- ^ An imported function from a {-# SOURCE #-} import
  | CallsUnchecked !Name
    -- ^ An imported function without a totality verdict
  | CallsInstanceMethod !Name
  | UsesInstance !Type
    -- ^ A dictionary of this class constraint from an instance
  | ForeignCall !Name
  | UnsafePrimOp !Name
  | UnsafeId !Name
  | RuleHead
    -- ^ A rewrite rule of the module can replace the calls of the binding
  | AssertedTermination
    -- ^ A TERMINATING pragma asserts that the binding terminates
  | UncheckedLargeElim
  | UnsupportedBinding

-- | The precedence of the reasons: the lowest rank is reported.
-- See Note [Advisory totality report].
reasonRank :: TotalityReason -> Int
reasonRank r = case r of
  MissingCases {}        -> 1
  PartialSelector {}     -> 1
  CallsBottom {}         -> 2
  DeferredTypeError      -> 2
  MissingRecordField     -> 2
  NonPositiveType {}     -> 3
  EscapingRecursion {}   -> 4
  NoDecrease {}          -> 5
  TooManyGraphs          -> 6
  CallsNotTotal {}       -> 7
  CallsUnclassified {}   -> 7
  CallsImported {}       -> 7
  CallsSourceImport {}   -> 8
  CallsUnchecked {}      -> 8
  CallsInstanceMethod {} -> 8
  UsesInstance {}        -> 8
  ForeignCall {}         -> 9
  UnsafePrimOp {}        -> 9
  UnsafeId {}            -> 9
  RuleHead               -> 6
  AssertedTermination    -> 5
  UncheckedLargeElim     -> 10
  UnsupportedBinding     -> 10

instance Outputable TotalityStatus where
  ppr Total          = text "total"
  ppr (NotTotal r)   = text "unknown" <+> parens (ppr r)

instance Outputable TotalityReason where
  ppr r = case r of
    MissingCases d        -> text "missing cases:" <+> d
    PartialSelector n     -> text "uses the partial field selector" <+> quotes (ppr n)
    CallsBottom n         -> text "calls" <+> quotes (ppr n)
    DeferredTypeError     -> text "deferred type error"
    MissingRecordField    -> text "a record construction leaves a field undefined"
    NonPositiveType n     -> text "uses the non-positive datatype" <+> quotes (ppr n)
    EscapingRecursion n   -> text "recursive function" <+> quotes (ppr n) <+> text "is used as a value"
    NoDecrease ns         -> text "recursion does not decrease:"
                               <+> hsep (punctuate (text " ->") (map (quotes . ppr) ns))
    TooManyGraphs         -> text "the size-change test exceeded 512 call graphs"
    CallsNotTotal n inner -> text "calls" <+> quotes (ppr n) <> comma
                               <+> text "which is not total" <+> parens (nested inner)
    CallsUnclassified n   -> text "calls" <+> quotes (ppr n) <> comma <+> text "which is not checked"
    CallsImported n k c   -> text "calls" <+> quotes (ppr n) <> comma
                               <+> text "which is not total" <+> parens (pprReasonKind k c)
    CallsSourceImport n   -> text "calls" <+> quotes (ppr n)
                               <+> text "through a {-# SOURCE #-} import;"
                               <+> text "recursion across modules is not checked"
    CallsUnchecked n      -> text "calls" <+> quotes (ppr n)
                               <+> parens (pprModuleOf n <+> text "has no totality information")
    CallsInstanceMethod n -> text "calls the method" <+> quotes (ppr n)
                               <+> text "of an instance; instances are not checked yet"
    UsesInstance ty       -> text "uses the instance" <+> quotes (ppr ty)
                               <> text "; instances are not checked yet"
    ForeignCall n         -> text "calls the foreign function" <+> quotes (ppr n)
    UnsafePrimOp n        -> text "uses the primitive operation" <+> quotes (ppr n)
                               <+> text "which can fail"
    UnsafeId n            -> text "uses" <+> quotes (ppr n)
    RuleHead              -> text "a rewrite rule can replace its calls"
    AssertedTermination   -> text "a TERMINATING pragma asserts its termination; GHC does not check it"
    UncheckedLargeElim    -> text "the type-level equations are not certified"
    UnsupportedBinding    -> text "the binding could not be desugared"
    where
      -- One level of a chain of reasons. See Note [Advisory totality report].
      nested (CallsNotTotal m _) = text "calls" <+> quotes (ppr m) <> comma <+> text "which is not total"
      nested inner             = ppr inner
      pprModuleOf n = case nameModule_maybe n of
        Just m  -> text "module" <+> quotes (ppr m)
        Nothing -> text "its module"

-- | The recorded reason of an imported function, one level deep.
-- See Note [Totality of imported functions].
pprReasonKind :: ReasonKind -> Maybe Name -> SDoc
pprReasonKind k culprit = case k of
  ReasonMissingCases       -> text "missing cases"
  ReasonPartialSelector    -> text "uses a partial field selector"
  ReasonCallsBottom        -> text "calls" <+> named
  ReasonDeferredTypeError  -> text "deferred type error"
  ReasonMissingRecordField -> text "a record construction leaves a field undefined"
  ReasonNonPositiveType    -> text "uses the non-positive datatype" <+> named
  ReasonEscapingRecursion  -> text "a recursive function is used as a value"
  ReasonNoDecrease         -> text "recursion does not decrease"
  ReasonTooManyGraphs      -> text "the size-change test exceeded 512 call graphs"
  ReasonRuleHead           -> text "a rewrite rule can replace its calls"
  ReasonCallsNotTotal      -> text "calls" <+> named <> comma <+> text "which is not total"
  ReasonCallsUnchecked     -> text "calls" <+> named <> comma <+> text "which has no totality information"
  ReasonInstance           -> text "uses an instance; instances are not checked yet"
  ReasonForeignCall        -> text "calls a foreign function"
  ReasonUnsafe             -> text "uses an unsafe operation"
  ReasonLargeElim          -> text "type-valued functions are not checked yet"
  ReasonUnsupported        -> text "the binding could not be checked"
  ReasonSourceImport       -> text "calls" <+> named <+> text "through a {-# SOURCE #-} import"
  ReasonAssertedTermination -> text "a TERMINATING pragma asserts its termination"
  where
    named = maybe (text "a function") (quotes . ppr) culprit

-- | The name in a reason whose first source occurrence locates it.
reasonCulprit :: TotalityReason -> Maybe Name
reasonCulprit r = case r of
  PartialSelector n     -> Just n
  CallsBottom n         -> Just n
  NonPositiveType _     -> Nothing
  EscapingRecursion n   -> Just n
  NoDecrease (_ : n : _) -> Just n
  CallsNotTotal n _     -> Just n
  CallsUnclassified n   -> Just n
  CallsImported n _ _   -> Just n
  CallsSourceImport n   -> Just n
  CallsUnchecked n      -> Just n
  CallsInstanceMethod n -> Just n
  ForeignCall n         -> Just n
  UnsafePrimOp n        -> Just n
  UnsafeId n            -> Just n
  _                     -> Nothing

-- | Metadata for one top-level binding of the module.
data TopBinding = TopBinding
  { tbPolyId     :: !Id
  , tbName       :: !Name
  , tbSpan       :: !SrcSpan
  , tbOuterBind  :: !(LHsBind GhcTc)
  , tbUser       :: !Bool
    -- ^ The user wrote it, so the report includes it
  }

-- | The private desugaring of one top-level binding.
-- See Note [Advisory totality report].
data BindingCore = BindingCore
  { bc_coverage :: !(Maybe TotalityReason)
  , bc_checked  :: Bool
    -- ^ The coverage check covered every match, so @patError@ is unreachable.
    -- Lazy: only a call of @patError@ needs it.
  , bc_pairs    :: ![(Id, CoreExpr)]
  }

-- | Analyze local datatypes and zonked top-level bindings, dumping totality
-- output when @-ddump-totality@ is set, and return any requested
-- @-Wnon-positive-datatypes@ or @-Wnon-total-bindings@ warnings and, under
-- @-fwrite-totality@, the verdicts to record.
-- See Note [Advisory totality report] and
-- Note [Totality verdicts in interfaces].
checkModuleTotality :: HscEnv -> TcGblEnv -> IO (Messages DsMessage, NameEnv TotalityInfo)
checkModuleTotality hsc_env tcg_env = do
  let dflags         = hsc_dflags hsc_env
      logger         = hsc_logger hsc_env
      this_mod       = tcg_semantic_mod tcg_env
      ptc            = initPromotionTickContext dflags
      name_ppr_ctx   = mkNamePprCtx ptc (hsc_unit_env hsc_env) (tcg_rdr_env tcg_env)
      diag_opts      = initDiagOpts dflags
      want_dump      = logHasDumpFlag logger Opt_D_dump_totality
      want_non_pos   = wopt Opt_WarnNonPositiveDatatypes dflags
      want_non_total = wopt Opt_WarnNonTotalBindings dflags
      want_record    = gopt Opt_WriteTotality dflags

  eps <- hscEPS hsc_env
  asserted <- readIORef (tcg_terminating tcg_env)
  home_rules <- hugRulesBelow hsc_env (homeUnitId (hsc_home_unit hsc_env))
                  (GWIB (moduleName (tcg_mod tcg_env)) NotBoot)
  let units    = hsc_units hsc_env
      rule_env = emptyRuleEnv { re_home_rules    = home_rules
                              , re_eps_rules     = eps_rule_base eps
                              , re_visible_orphs = tcVisibleOrphanMods tcg_env }
  let fam_envs      = (eps_fam_inst_env eps, tcg_fam_inst_env tcg_env)
      local_non_pos = findNonPositiveDatatypes fam_envs this_mod (tcg_tcs tcg_env)
      non_pos_tcs   = filter isUserTyCon local_non_pos

  all_results <-
    if want_non_total || want_dump || want_record
      then do
        let tops        = sortBy compareTopBinding (collectTopBindings this_mod (tcg_binds tcg_env))
            pmc_hsc_env = hscUpdateFlags enablePmcFlags hsc_env
        cores <- mapM (desugarBinding pmc_hsc_env tcg_env) tops
        let entries  = zip tops cores
            top_set  = mkNameSet (map tbName tops)
            universe = concatMap (\(_, bc) -> concatMap (coreTyCons . snd) (bc_pairs bc)) entries
            ctx      = ClassifyCtx
              { cc_this_mod  = this_mod
              , cc_fam_envs  = fam_envs
              , cc_non_pos   = nonPositiveTyCon fam_envs this_mod
                                 (mkNameSet (map tyConName local_non_pos)) universe
              , cc_rule_heads = untrustedRuleHeads hsc_env tcg_env
              , cc_rewritten  = \v -> any (not . trustedClosedRule units) (getRules rule_env v)
              , cc_source_import = sourceImported tcg_env
              , cc_asserted   = asserted
              , cc_certified  = \n -> case lookupTypeEnv (tcg_type_env tcg_env) n of
                  Just (AnId v) | SourceTableId {} <- idDetails v -> True
                  _                                               -> False
              }
            nodes    = [ DigraphNode e (tbName tb) (bindingCallees top_set bc)
                       | e@(tb, bc) <- entries ]
            sccs     = stronglyConnCompFromEdgedVerticesUniq nodes
            status_env = foldl' (classifyUnit ctx) emptyNameEnv sccs
        return
          [ (tb, fromMaybe (NotTotal UnsupportedBinding) (lookupNameEnv status_env (tbName tb)))
          | tb <- tops
          ]
      else return []

  let binding_results = filter (tbUser . fst) all_results

  -- An internal failure must not stop the compilation: the module then
  -- records no verdicts. See Note [Totality verdicts in interfaces].
  verdicts <-
    if want_record
      then evaluate (forceVerdicts (mkNameEnv
             [ (tbName tb, totalityInfoOf status)
             | (tb, status) <- all_results, recordsVerdict (tbPolyId tb) ]))
           `catch` \(_ :: GhcException) -> pure emptyNameEnv
      else pure emptyNameEnv

  let locate tb r = case reasonCulprit r >>= \n -> occurrenceSpan n (tbOuterBind tb) of
        Just (RealSrcSpan sp _) ->
          text "at" <+> int (srcSpanStartLine sp) <> colon <> int (srcSpanStartCol sp)
        _ -> empty
      pprResult tb status = case status of
        Total      -> text "total"
        NotTotal r -> text "unknown" <+> parens (ppr r <+> locate tb r)

  if want_dump
    then do
      let tc_lines =
            [ text "datatype" <+> ppr (getOccName (tyConName tc)) <> colon <+> text "non-positive"
            | tc <- non_pos_tcs
            ]
          bind_lines =
            [ ppr (getOccName (tbName tb)) <> colon <+> pprResult tb status
            | (tb, status) <- binding_results
            ]
      -- The user style prints the names as the warnings do.
      putDumpFileMaybe' logger name_ppr_ctx Opt_D_dump_totality "Totality" FormatText
                        (withPprStyle (mkUserStyle name_ppr_ctx AllTheWay)
                                      (vcat (tc_lines ++ bind_lines)))
    else return ()

  let non_pos_msgs
        | want_non_pos =
            foldr
              (\tc acc ->
                let nm = tyConName tc
                in mkMsgEnvelope diag_opts (nameSrcSpan nm) name_ppr_ctx (DsNonPositiveDatatype nm)
                     `addMessage` acc)
              emptyMessages
              non_pos_tcs
        | otherwise = emptyMessages

      all_msgs
        | want_non_total =
            foldr
              (\(tb, status) acc -> case status of
                NotTotal r ->
                  mkMsgEnvelope diag_opts (tbSpan tb) name_ppr_ctx
                    (DsNonTotalBinding (tbName tb) (ppr r <+> locate tb r))
                    `addMessage` acc
                Total -> acc)
              non_pos_msgs
              binding_results
        | otherwise = non_pos_msgs

  return (all_msgs, verdicts)
  where
    isUserTyCon tc =
      let nm = tyConName tc
      in not (isDerivedOccName (getOccName nm)) && not (isGeneratedSrcSpan (nameSrcSpan nm))

{- Note [Totality verdicts in interfaces]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Under -fwrite-totality, a module records the verdict of each of its
top-level bindings in the interface, so that an importing module can use
it. The flag is off by default, also under -XDependentTypes: the check
desugars each binding a second time, which costs too much for every
module. It can become the default under -XDependentTypes when the check
shares the desugaring of the module. hs-boot and hsig files record
nothing.

The verdict is the 'TotalityInfo' field of the IdInfo of the binder
('totalityInfoOf'). The desugarer sets it on the top-level binders, and
'trimId' and 'tidyTopIdInfo' in GHC.Iface.Tidy keep it, also at -O0. A
typecheck-only module copies it into its type environment
('copyTotalityVerdicts'). The interface stores it in the field
'ifIdTotality' of 'IfaceId'. The dictionary functions and the default
methods record no verdict yet.

Stability:
  * A verdict contains a reason kind and at most one external Name: the
    function or TyCon that the reason names. It contains no source span,
    no pattern and no Unique, so the interface is deterministic and a
    change of layout does not change it.
  * An 'IfaceId' with 'TotalityUnchecked' has the same bytes as before the
    field existed: the field changes the tag of the declaration only when
    it is present. So a module without -XDependentTypes and without
    -fwrite-totality keeps the same interface.
  * The field is part of the declaration, so its ABI hash includes it: a
    client of `f` recompiles when the verdict of `f` changes. The names in
    a verdict are free names of the declaration ('freeNamesIfDecl'), so the
    fingerprint of a function that its own verdict names, such as a
    recursion that does not decrease, is computed in a recursive group.
    The flag changes the flag hash (GHC.Iface.Recomp.Flags), because it
    changes the interface.

An internal failure of the check must not stop a compilation that did not
ask for the check: the module then records no verdicts.
-}

-- | The verdict to record for a classified binding.
-- See Note [Totality verdicts in interfaces].
totalityInfoOf :: TotalityStatus -> TotalityInfo
totalityInfoOf Total        = TotalityFun VerdictTotal
totalityInfoOf (NotTotal r) =
  TotalityFun (VerdictNotTotal (reasonKind r) (mfilter isExternalName (recordedCulprit r)))

-- | Does a binding record a verdict? The dictionary functions and default
-- methods need their own kind of verdict, which they do not record yet.
recordsVerdict :: Id -> Bool
recordsVerdict v = not (isDFunId v) && not (isDefaultMethodOcc (getOccName v))

-- | Force the verdicts, so that a failure happens inside the check.
forceVerdicts :: NameEnv TotalityInfo -> NameEnv TotalityInfo
forceVerdicts env = rnf (nonDetNameEnvElts env) `seq` env

-- | The kind of a reason, for the interface.
reasonKind :: TotalityReason -> ReasonKind
reasonKind r = case r of
  MissingCases {}        -> ReasonMissingCases
  PartialSelector {}     -> ReasonPartialSelector
  CallsBottom {}         -> ReasonCallsBottom
  DeferredTypeError      -> ReasonDeferredTypeError
  MissingRecordField     -> ReasonMissingRecordField
  NonPositiveType {}     -> ReasonNonPositiveType
  EscapingRecursion {}   -> ReasonEscapingRecursion
  NoDecrease {}          -> ReasonNoDecrease
  TooManyGraphs          -> ReasonTooManyGraphs
  RuleHead               -> ReasonRuleHead
  AssertedTermination    -> ReasonAssertedTermination
  CallsNotTotal {}       -> ReasonCallsNotTotal
  CallsUnclassified {}   -> ReasonCallsNotTotal
  CallsImported {}       -> ReasonCallsNotTotal
  CallsSourceImport {}   -> ReasonSourceImport
  CallsUnchecked {}      -> ReasonCallsUnchecked
  CallsInstanceMethod {} -> ReasonInstance
  UsesInstance {}        -> ReasonInstance
  ForeignCall {}         -> ReasonForeignCall
  UnsafePrimOp {}        -> ReasonUnsafe
  UnsafeId {}            -> ReasonUnsafe
  UncheckedLargeElim     -> ReasonLargeElim
  UnsupportedBinding     -> ReasonUnsupported

-- | The name that a recorded reason keeps.
recordedCulprit :: TotalityReason -> Maybe Name
recordedCulprit r = case r of
  NonPositiveType n -> Just n
  UsesInstance ty   -> tyConName <$> tyConAppTyCon_maybe ty
  _                 -> reasonCulprit r

-- | Record the totality verdicts on the top-level binders of a program.
-- See Note [Totality verdicts in interfaces].
setTotalityVerdicts :: NameEnv TotalityInfo -> CoreProgram -> CoreProgram
setTotalityVerdicts verdicts binds
  | isEmptyNameEnv verdicts = binds
  | otherwise = map setBind binds
  where
    setBind (NonRec b e) = NonRec (set b) e
    setBind (Rec prs)    = Rec [ (set b, e) | (b, e) <- prs ]
    set b = case lookupNameEnv verdicts (idName b) of
      Just tot -> modifyIdInfo (`setTotalityInfo` tot) b
      Nothing  -> b

-- | Copy the totality verdicts of the desugared binders into the type
-- environment of a typecheck-only interface.
-- See Note [Totality verdicts in interfaces].
copyTotalityVerdicts :: CoreProgram -> TypeEnv -> TypeEnv
copyTotalityVerdicts binds env0 = foldl' add env0 (bindersOfBinds binds)
  where
    add env b = case totalityInfo (idInfo b) of
      TotalityUnchecked -> env
      tot -> case lookupTypeEnv env (idName b) of
        Just (AnId v) -> extendTypeEnv env (AnId (modifyIdInfo (`setTotalityInfo` tot) v))
        _             -> env

-- | Order top-level bindings deterministically by source span and name.
compareTopBinding :: TopBinding -> TopBinding -> Ordering
compareTopBinding a b =
  compareSpanAndName (tbSpan a) (tbName a) (tbSpan b) (tbName b)

-- | Order source-level declarations deterministically by source span and name.
compareSpanAndName :: SrcSpan -> Name -> SrcSpan -> Name -> Ordering
compareSpanAndName sp1 nm1 sp2 nm2 =
  case compareSpan sp1 sp2 of
    EQ  -> stableNameCmp nm1 nm2
    ord -> ord
  where
    compareSpan (RealSrcSpan r1 _) (RealSrcSpan r2 _) = compare r1 r2
    compareSpan (RealSrcSpan _ _)  _                  = LT
    compareSpan _                  (RealSrcSpan _ _)  = GT
    compareSpan _                  _                  = EQ

-- | Collect the top-level bindings of this module, user-written or not.
collectTopBindings :: Module -> LHsBinds GhcTc -> [TopBinding]
collectTopBindings this_mod binds = concatMap top binds
  where
    local nm = nameModule_maybe nm == Just this_mod

    mk poly loc outer = TopBinding
      { tbPolyId    = poly
      , tbName      = idName poly
      , tbSpan      = loc
      , tbOuterBind = outer
      , tbUser      = not (isDerivedOccName (getOccName (idName poly)))
                        && not (isGeneratedSrcSpan (nameSrcSpan (idName poly)))
                        && not (isGeneratedSrcSpan loc)
      }

    top lbind@(L loc bind) = case bind of
      XHsBindsLR abs_b@(AbsBinds { abs_exports = exports, abs_binds = inner_binds }) ->
        let mono_to_abe = mkNameEnv
              [ (idName (abe_mono abe), abe)
              | abe <- exports
              , local (idName (abe_poly abe))
              ]
        in concatMap (innerTop lbind loc abs_b mono_to_abe) inner_binds
      FunBind { fun_id = L _ poly }
        | local (idName poly) -> [mk poly (locA loc) lbind]
      PatBind { pat_lhs = lhs } ->
        [ mk bndr (locA loc) lbind
        | bndr <- collectPatBinders CollNoDictBinders lhs
        , local (idName bndr)
        ]
      _ -> []

    -- Each export of an AbsBinds is desugared alone, so that the other
    -- members become local nodes. See Note [Totality of desugared Core].
    innerTop outer_lbind outer_loc abs_b mono_to_abe (L inner_loc inner) = case inner of
      FunBind { fun_id = L _ mono }
        | Just abe <- lookupNameEnv mono_to_abe (idName mono) ->
            [ mk (abe_poly abe) (locA inner_loc)
                 (L outer_loc (XHsBindsLR (abs_b { abs_exports = [abe] }))) ]
      PatBind { pat_lhs = lhs } ->
        [ mk poly (locA inner_loc) outer_lbind
        | bndr <- collectPatBinders CollNoDictBinders lhs
        , Just (ABE { abe_poly = poly }) <- [lookupNameEnv mono_to_abe (idName bndr)]
        ]
      _ -> []

-- | The top-level bindings of this module that a binding's Core refers to.
bindingCallees :: NameSet -> BindingCore -> [Name]
bindingCallees top_set bc =
  [ nm
  | (_, rhs) <- bc_pairs bc
  , v <- exprSomeFreeVarsList isId rhs
  , let nm = idName v
  , nm `elemNameSet` top_set
  ]

-- | Enable pattern-match exhaustiveness checks in a local 'DynFlags' copy.
-- See Note [Advisory totality report].
enablePmcFlags :: DynFlags -> DynFlags
enablePmcFlags dflags =
  foldl' wopt_set (gopt_unset dflags Opt_Hpc)
    [ Opt_WarnIncompletePatterns
    , Opt_WarnIncompleteUniPatterns
    , Opt_WarnIncompleteRecordSelectors
    , Opt_WarnIncompletePatternsRecUpd ]

-- | Desugar one binding privately: run the coverage check without COMPLETE
-- pragmas and keep the Core. See Note [Advisory totality report].
desugarBinding :: HscEnv -> TcGblEnv -> TopBinding -> IO BindingCore
desugarBinding pmc_hsc_env tcg_env tb = do
  (msgs, mb_res) <- initDs pmc_hsc_env tcg_env $
    updGblEnv (\env -> env { ds_complete_matches = [] }) (dsTopLHsBinds [tbOuterBind tb])
  let dflags   = hsc_dflags pmc_hsc_env
      opts     = initSimpleOpts dflags
      warns    = bagToList (getWarningMessages msgs)
      errs     = bagToList (getErrorMessages msgs)
      coverage = listToMaybe (mapMaybe (incompleteReason . errMsgDiagnostic) warns)
  pure $ case mb_res of
    Just core | null errs ->
      BindingCore
        { bc_coverage = coverage
        , bc_checked  = isNothing coverage && allMatchesChecked dflags (tbOuterBind tb)
        , bc_pairs    = [ (b, totalitySimpleOpt opts e) | (b, e) <- fromOL core ]
        }
    _ -> BindingCore { bc_coverage = Just UnsupportedBinding, bc_checked = False, bc_pairs = [] }
  where
    totalitySimpleOpt opts e
      | hasExistentialExpr e || hasNativeDependentExpr e = e
      | otherwise                                        = simpleOptExpr opts e

-- | The coverage reason of a pattern-match checker message.
incompleteReason :: DsMessage -> Maybe TotalityReason
incompleteReason msg = case msg of
  DsNonExhaustivePatterns _ _ _ args nablas -> Just $ MissingCases $ case (args, nablas) of
    ([], _)         -> text "the guards do not cover every case"
    (_, nabla : _)  -> pprUncovered nabla (map fst args)
    _               -> text "an incomplete match"
  DsIncompleteRecordSelector name _ _ -> Just (PartialSelector name)
  DsMaxPmCheckModelsReached {}        -> Just (MissingCases (text "the coverage check gave up"))
  _                                   -> Nothing

-- | Did the coverage check run on every match of the binding?
-- See Note [Advisory totality report].
allMatchesChecked :: DynFlags -> LHsBind GhcTc -> Bool
allMatchesChecked dflags = go
  where
    go :: Data a => a -> Bool
    go node
      | Just mg <- cast node :: Maybe (MatchGroup GhcTc (LHsExpr GhcTc)) =
          groupChecked mg && and (gmapQ go node)
      | Just mg <- cast node :: Maybe (MatchGroup GhcTc (LHsCmd GhcTc)) =
          groupChecked mg && and (gmapQ go node)
      | hasNoExpr node = True
      | otherwise = and (gmapQ go node)

    groupChecked :: MatchGroup GhcTc body -> Bool
    groupChecked (MG { mg_ext = MatchGroupTc { mg_origin = origin }, mg_alts = L _ alts }) =
      and [ isMatchContextPmChecked dflags origin (m_ctxt m) | L _ m <- alts ]

-- | Parts of a typechecked binding that contain no source expression. The
-- generic walks stop there, because types and evidence are large.
hasNoExpr :: Data a => a -> Bool
hasNoExpr node =
  isJust (cast node :: Maybe Type) || isJust (cast node :: Maybe Coercion)
    || isJust (cast node :: Maybe HsWrapper) || isJust (cast node :: Maybe TcEvBinds)
    || isJust (cast node :: Maybe Var) || isJust (cast node :: Maybe SrcSpan)

-- | The first source occurrence of a name in a binding.
occurrenceSpan :: Name -> LHsBind GhcTc -> Maybe SrcSpan
occurrenceSpan nm bind = case sortBy leftmost_smallest (go bind) of
  sp : _ -> Just sp
  []     -> Nothing
  where
    go :: Data a => a -> [SrcSpan]
    go node
      | Just (L l e) <- (cast node :: Maybe (LHsExpr GhcTc))
      , Just v <- occVar e
      , sameBinder (idName v) = [locA l]
      | hasNoExpr node = []
      | otherwise = concat (gmapQ go node)

    occVar :: HsExpr GhcTc -> Maybe Id
    occVar (HsVar _ (L _ v))       = Just v
    occVar (XExpr (HsRecSelTc fo)) = Just (unLoc (foLabel fo))
    occVar (XExpr (WrapExpr _ e))  = occVar e
    occVar _                       = Nothing

    -- The monomorphic Id of a binding has another Name than the
    -- polymorphic one, but the same occurrence name and binding site.
    sameBinder v = v == nm || (getOccName v == getOccName nm && nameSrcSpan v == nameSrcSpan nm)

-- | Context for the classification of the units of a module.
data ClassifyCtx = ClassifyCtx
  { cc_this_mod :: !Module
  , cc_fam_envs :: !FamInstEnvs
  , cc_non_pos  :: !(TyCon -> Bool)
  , cc_rule_heads :: !NameSet
    -- ^ The heads of the rewrite rules of the module that GHC does not trust
  , cc_asserted :: !NameSet
    -- ^ The functions of the module with a TERMINATING pragma
  , cc_certified :: Name -> Bool
    -- ^ Does the function have a certified source table?
  , cc_source_import :: Name -> Bool
    -- ^ Does the name come from a {-# SOURCE #-} import?
  , cc_rewritten :: Id -> Bool
    -- ^ Can a visible rewrite rule that GHC does not trust replace a call
    -- of this imported function?
  }

-- | Does a name come from a module that this module imports through a
-- {-# SOURCE #-} import? See Note [Totality of imported functions].
sourceImported :: TcGblEnv -> Name -> Bool
sourceImported tcg_env n = case nameModule_maybe n of
  Just m | Just (_, gwib) <- lookupInstalledModuleEnv (imp_direct_dep_mods (tcg_imports tcg_env))
                                                      (mkModule (moduleUnitId m) (moduleName m))
         -> gwib_isBoot gwib == IsBoot
  _ -> False

-- | The functions of the module that a rewrite rule can replace, unless GHC
-- trusts the rules of this unit. See Note [Totality and rewrite rules].
untrustedRuleHeads :: HscEnv -> TcGblEnv -> NameSet
untrustedRuleHeads hsc_env tcg_env
  | bootRuleUnit (hsc_units hsc_env) (moduleUnitId (tcg_mod tcg_env)) = emptyNameSet
  | otherwise = sourceRuleOwners (tcg_rules tcg_env)

{- Note [Totality and rewrite rules]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
A rewrite rule replaces a call of its head by its right-hand side when GHC
optimises. Nothing checks that the two sides are equal, so a rule can make
a total binding loop or fail:
    {-# RULES "loop" forall n. g n = f (Succ n) #-}
makes `f (Succ n) = g n` loop. So the head of a rule of the module is not
total, and neither are its callers. The verdict does not depend on
-fenable-rewrite-rules, because an importing module can optimise the calls.

The check trusts the rules that GHC trusts for closed calls: rules that
are never active, and the rules of the GHC boot libraries (see
Note [Rewrite rules and closed calls] in GHC.Tc.Gen.ClosedEval). A rule of
the module can also have an imported head, and an imported module can have
a rule on an imported function. A call of such a function is not total
either ('cc_rewritten').
-}

{- Note [Totality of imported functions]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
Without hs-boot files, imports are acyclic, so an imported function is
never in a unit of this module and its verdict is final. The checker uses
the verdict that the defining module recorded
(Note [Totality verdicts in interfaces]); it never analyses imported code.
Agda (`funTerminates`) and Idris 2 (`Totality`) use the same model.

  * A recorded total verdict allows the call.
  * A recorded verdict that is not total makes the caller unknown. The
    message gives the recorded reason, one level deep: the record names one
    function or TyCon, and the dump of the defining module has the rest.
  * A function without a verdict, from a module that did not record
    verdicts or from a {-# SOURCE #-} import, makes the caller unknown. A
    boot interface has no bodies, so it has no verdicts. In a cycle of
    modules through an hs-boot file, each module sees the other's functions
    without verdicts, so nothing on the cycle is total.
  * A rewrite rule that GHC does not trust can replace a call of an
    imported function (Note [Totality and rewrite rules]).
-}

-- | Classify one SCC of top-level bindings (a unit), after the units it
-- depends on. See Note [Totality of desugared Core].
classifyUnit :: ClassifyCtx -> NameEnv TotalityStatus -> SCC (TopBinding, BindingCore)
             -> NameEnv TotalityStatus
classifyUnit ctx status_env scc =
  extendNameEnvList status_env (analyseUnit ctx status_env members)
  where
    members = sortBy (\(a, _) (b, _) -> compareTopBinding a b) (flattenSCC scc)

-- | The parameters of a node: how many come from the enclosing node, and how
-- many are its own. See Note [Totality of desugared Core].
data NodeShape = NodeShape
  { ns_prefix :: !Int
  , ns_arity  :: !Int
  }

-- | A node of a unit, ready to walk.
data NodeDef = NodeDef
  { nd_var   :: !Id
  , nd_body  :: !CoreExpr
  , nd_env   :: !WalkEnv
  , nd_extra :: ![TotalityReason]
    -- ^ Reasons that do not come from the walk, such as missing cases
  }

-- | The walk environment of one node.
data WalkEnv = WalkEnv
  { we_self    :: !Id
  , we_pats    :: ![SizePat]
  , we_aliases :: !(VarEnv Id)
  , we_known   :: !(VarEnv (DataCon, [Id]))
  , we_nodes   :: !(VarEnv NodeShape)
  , we_checked :: Bool
  , we_bound   :: !VarSet
    -- ^ The variables that the top-level binding binds. Other free
    -- variables that are not top-level bindings are evidence bindings of
    -- the module.
  }

-- | One call of a node of the unit.
data CallSite = CallSite
  { cs_caller :: !Id
  , cs_callee :: !Id
  , cs_pats   :: ![SizePat]
  , cs_args   :: ![SizeArg]
  }

-- | What the walk of a node finds.
data WalkOut = WalkOut
  { wo_bad   :: [TotalityReason]
  , wo_calls :: [CallSite]
  , wo_refs  :: [Id]
  , wo_vals  :: [Id]
  , wo_defs  :: [NodeDef]
  }

instance Semi.Semigroup WalkOut where
  (<>) = andOut

-- | Combine the findings of two walks.
andOut :: WalkOut -> WalkOut -> WalkOut
andOut (WalkOut a1 b1 c1 d1 e1) (WalkOut a2 b2 c2 d2 e2) =
  WalkOut (a1 ++ a2) (b1 ++ b2) (c1 ++ c2) (d1 ++ d2) (e1 ++ e2)

instance Monoid WalkOut where
  mempty = WalkOut [] [] [] [] []

bad :: TotalityReason -> WalkOut
bad r = mempty { wo_bad = [r] }

-- | Classify the members of one unit. See Note [Totality of desugared Core].
analyseUnit :: ClassifyCtx -> NameEnv TotalityStatus -> [(TopBinding, BindingCore)]
            -> [(Name, TotalityStatus)]
analyseUnit ctx status_env members =
  [ (tbName tb, status)
  | (tb, bc) <- members
  , let status = case bc_coverage bc of
          Just r | null (bc_pairs bc) -> NotTotal r
          _ -> case [ b | (b, _) <- bc_pairs bc, idName b == tbName tb ] of
                 b : _ -> fromMaybe (NotTotal UnsupportedBinding) (lookupVarEnv node_status b)
                 []    -> NotTotal UnsupportedBinding
  ]
  where
    -- The pairs of all members, once each: the members of a pattern
    -- binding share one desugaring.
    top_pairs :: [(Id, CoreExpr, BindingCore)]
    top_pairs = go emptyNameSet [ (b, rhs, bc) | (_, bc) <- members, (b, rhs) <- bc_pairs bc ]
      where
        go _ [] = []
        go seen (p@(b, _, _) : ps)
          | idName b `elemNameSet` seen = go seen ps
          | otherwise = p : go (extendNameSet seen (idName b)) ps

    -- The node that a call of a top-level binding calls, with its shape. A
    -- binding that is only a cast of another one, as the desugarer makes for
    -- some signatures, stands for that one.
    top_shapes :: NameEnv (Id, NodeShape)
    top_shapes = mkNameEnv [ (idName b, target emptyVarSet b rhs) | (b, rhs, _) <- top_pairs ]
      where
        rhss = mkVarEnv [ (b, rhs) | (b, rhs, _) <- top_pairs ]
        -- The set stops a cycle of aliases such as @x = y; y = x@.
        target seen b rhs = case splitNodeRhs rhs of
          (_, [], Var y)
            | not (y `elemVarSet` seen'), Just rhs' <- lookupVarEnv rhss y -> target seen' y rhs'
          (_, bndrs, _) -> (b, NodeShape 0 (length (filter isId bndrs)))
          where seen' = extendVarSet seen b

    top_defs =
      [ NodeDef
          { nd_var   = b
          , nd_body  = inner
          , nd_env   = WalkEnv
              { we_self    = b
              , we_pats    = map SizeVar own
              , we_aliases = emptyVarEnv
              , we_known   = emptyVarEnv
              , we_nodes   = emptyVarEnv
              , we_checked = bc_checked bc
              , we_bound   = mkVarSet own
              }
          , nd_extra = [ r | (tb, bc') <- members, tbName tb == idName b, Just r <- [bc_coverage bc'] ]
                       ++ [ UncheckedLargeElim | isLargeElim (idType b), not (cc_certified ctx (idName b)) ]
                       ++ [ RuleHead | idName b `elemNameSet` cc_rule_heads ctx ]
                       ++ [ AssertedTermination | idName b `elemNameSet` cc_asserted ctx ]
                       ++ mapMaybe (castReason ctx) rhs_cos
          }
      | (b, rhs, bc) <- top_pairs
      , let (rhs_cos, bndrs, inner) = splitNodeRhs rhs
            own = filter isId bndrs
      ]

    walked :: [(NodeDef, WalkOut)]
    walked = go top_defs
      where
        go [] = []
        go (d : ds) = let out = walkNode ctx status_env top_shapes d
                      in (d, out) : go (wo_defs out ++ ds)

    order :: VarEnv Int
    order = mkVarEnv [ (nd_var d, i) | (i, (d, _)) <- zip [0 ..] walked ]

    node_sccs = stronglyConnCompFromEdgedVerticesUniq
      [ DigraphNode dw (nd_var d) (filter (isJust . lookupVarEnv order) (wo_refs out))
      | dw@(d, out) <- walked ]

    node_status :: VarEnv TotalityStatus
    node_status = foldl' classifyNodeScc emptyVarEnv node_sccs

    classifyNodeScc acc scc =
      let ms      = sortBy (comparing (\(d, _) -> lookupVarEnv order (nd_var d))) (flattenSCC scc)
          in_scc  = mkVarSet (map (nd_var . fst) ms)
          callee_bad out =
            [ CallsNotTotal (idName v) r
            | v <- wo_refs out
            , not (v `elemVarSet` in_scc)
            , Just (NotTotal r) <- [lookupVarEnv acc v] ]
          own (d, out)
            | any isLargeElimReason (nd_extra d) = Just UncheckedLargeElim
            -- Only the coverage of a certified type-valued function counts.
            -- See Note [Totality of desugared Core].
            | isLargeElim (idType (nd_var d)) = firstReason (nd_extra d)
            | otherwise = firstReason (nd_extra d ++ wo_bad out ++ callee_bad out)
          firstReason [] = Nothing
          firstReason rs = Just (List.minimumBy (comparing reasonRank) rs)
          isLargeElimReason UncheckedLargeElim = True
          isLargeElimReason _                  = False
          owns = [ (d, r) | m@(d, _) <- ms, Just r <- [own m] ]
          escapes = [ v | (_, out) <- ms, v <- wo_vals out, v `elemVarSet` in_scc ]
          cyclic = case scc of
            CyclicSCC {} -> True
            AcyclicSCC _ -> False
          calls = [ c | (_, out) <- ms, c <- wo_calls out, cs_callee c `elemVarSet` in_scc ]
          verdict
            | (d0, r0) : _ <- owns =
                \d -> case lookup (nd_var d) [ (nd_var d', r) | (d', r) <- owns ] of
                        Just r  -> NotTotal r
                        Nothing -> NotTotal (CallsNotTotal (idName (nd_var d0)) r0)
            | v : _ <- escapes = const (NotTotal (EscapingRecursion (idName v)))
            | cyclic = let status = sizeChangeStatus ms calls
                       in \d -> startCycleAt (idName (nd_var d)) status
            | otherwise = const Total
      in foldl' (\m (d, _) -> extendVarEnv m (nd_var d) (verdict d)) acc ms

    sizeChangeStatus ms calls =
      let idx = mkVarEnv [ (nd_var d, i) | (i, (d, _)) <- zip [0 :: Int ..] ms ]
          ix v = fromMaybe 0 (lookupVarEnv idx v)
          graphs = [ callGraph extendedSct (ix (cs_caller c)) (cs_pats c) (ix (cs_callee c)) (cs_args c)
                   | c <- calls ]
      in case sizeChange graphs of
           SctTerminates -> Total
           SctTooLarge   -> NotTotal TooManyGraphs
           SctNoDecrease _ path ->
             let path_calls = [ c | i <- path, Just c <- [listToMaybe (drop i calls)] ]
                 names = case path_calls of
                   c : _ -> idName (cs_caller c) : map (idName . cs_callee) path_calls
                   []    -> []
             in NotTotal (NoDecrease names)

    -- Report the cycle of a 'NoDecrease' reason from the node itself.
    startCycleAt n (NotTotal (NoDecrease ns@(_ : _)))
      | (pre, post@(_ : _)) <- break (== n) (init ns) = NotTotal (NoDecrease (post ++ pre ++ [n]))
    startCycleAt _ status = status

    isLargeElim ty = tcIsLiftedTypeKind (resultType ty)
    resultType ty = case coreFullView ty of
      ForAllTy _ _ body   -> resultType body
      FunTy _ _ _ _ body  -> resultType body
      DepFunTy _ _ body   -> resultType body
      DepDictTy _ body    -> resultType body
      other               -> other

-- | Walk the body of one node. See Note [Totality of desugared Core].
walkNode :: ClassifyCtx -> NameEnv TotalityStatus -> NameEnv (Id, NodeShape) -> NodeDef
         -> WalkOut
walkNode ctx status_env top_shapes def = walkExpr (nd_env def) (nd_body def)
  where
    this_mod = cc_this_mod ctx
    non_pos  = cc_non_pos ctx

    walkExpr :: WalkEnv -> CoreExpr -> WalkOut
    walkExpr env expr = case expr of
      Var v -> walkHead env v []
      Lit _ -> mempty
      App {} -> case collectArgs expr of
        (f, args)
          | (head_cos, Var v) <- peelHead f -> foldMap castOut head_cos `andOut` walkHead env v args
          | otherwise -> walkExpr env f `andOut` foldMap (walkExpr env) args
      Lam b body -> walkExpr (forget [b] env) body
      Let bind body -> walkLet env bind body
      Case scrut b _ alts ->
        walkExpr env scrut `andOut` foldMap (walkAlt env scrut b) alts
      Cast inner co -> castOut co `andOut` walkExpr env inner
      Tick _ inner -> walkExpr env inner
      Type _ -> mempty
      Coercion _ -> mempty
      Pack _ _ inner -> walkExpr env inner
      Unpack _ x pkg body ->
        walkExpr env pkg `andOut` walkExpr (aliasTo x pkg (forget [x] env)) body

    castOut co = maybe mempty bad (castReason ctx co)

    walkHead :: WalkEnv -> Id -> [CoreExpr] -> WalkOut
    walkHead env v args = headOut `andOut` foldMap (walkExpr env) args
      where
        val_args = filter isValArg args
        headOut = case nodeShape env v of
          _ | isDFunId v -> bad (UsesInstance (dfunHead (idType v)))
          Just (node, shape)
            | length val_args >= ns_arity shape ->
                mempty { wo_calls = [ CallSite
                                        { cs_caller = we_self env
                                        , cs_callee = node
                                        , cs_pats   = we_pats env
                                        , cs_args   = map patArg (take (ns_prefix shape) (we_pats env))
                                                      ++ map (sizeArgOf env) (take (ns_arity shape) val_args) } ]
                       , wo_refs = [node] }
            | otherwise -> mempty { wo_refs = [node], wo_vals = [node] }
          Nothing -> idOut env v val_args

    nodeShape env v = case lookupVarEnv (we_nodes env) v of
      Just s  -> Just (v, s)
      Nothing -> lookupNameEnv top_shapes (idName v)

    idOut :: WalkEnv -> Id -> [CoreExpr] -> WalkOut
    idOut env v val_args
      | v `hasKey` patErrorIdKey =
          if we_checked env then mempty else bad (CallsBottom name)
      | v `hasKey` typeErrorIdKey = bad DeferredTypeError
      | v `hasKey` recConErrorIdKey = bad MissingRecordField
      | v `hasKey` recSelErrorIdKey = bad (PartialSelector (idName (we_self env)))
      | v `hasKey` unsafeEqualityProofIdKey || v `hasKey` unsafeCoercePrimIdKey = bad (UnsafeId name)
      | isDeadEndId v = bad (CallsBottom name)
      | Just dc <- dataConOf v =
          if non_pos (dataConTyCon dc) then bad (NonPositiveType (tyConName (dataConTyCon dc))) else mempty
      | isFCallId v = bad (ForeignCall name)
      | Just op <- isPrimOpId_maybe v =
          if primOpOkForSpeculation op then mempty else bad (UnsafePrimOp name)
      | any (v `hasKey`) literalKeys = mempty
      | Just cls <- isClassOpId_maybe v =
          if classKey cls == withDictClassKey then bad (UnsafeId name)
          else case val_args of
            d : _ | localDictionary env d -> mempty
            _ -> bad (CallsInstanceMethod name)
      | not (isExternalName name) =
          if v `elemVarSet` we_bound env || isEqualityEvidence (idType v)
            then mempty
            else bad (UsesInstance (idType v))
      | nameModule_maybe name == Just this_mod = case lookupNameEnv status_env name of
          Just Total        -> mempty
          Just (NotTotal r) -> bad (CallsNotTotal name r)
          Nothing           -> bad (CallsUnclassified name)
      | otherwise = importedOut v
      where
        name = idName v

    -- See Note [Totality of imported functions].
    importedOut v
      | name `elemNameSet` cc_rule_heads ctx || cc_rewritten ctx v =
          bad (CallsImported name ReasonRuleHead Nothing)
      | otherwise = case totalityInfo (idInfo v) of
          TotalityFun VerdictTotal          -> mempty
          TotalityFun (VerdictNotTotal k c) -> bad (CallsImported name k c)
          _ | cc_source_import ctx name     -> bad (CallsSourceImport name)
            | otherwise                     -> bad (CallsUnchecked name)
      where
        name = idName v

    dataConOf v = case isDataConWorkId_maybe v of
      Just dc -> Just dc
      Nothing -> isDataConWrapId_maybe v

    literalKeys =
      [ unpackCStringIdKey, unpackCStringUtf8IdKey, unpackCStringAppendIdKey
      , unpackCStringAppendUtf8IdKey, unpackCStringFoldrIdKey, unpackCStringFoldrUtf8IdKey
      , cstringLengthIdKey ]

    -- A dictionary built from variables, possibly through superclass
    -- selectors. Relative totality allows its methods.
    localDictionary env d = case collectArgs (stripCasts d) of
      (Var x, [])   -> x `elemVarSet` we_bound env && isNothing (lookupVarEnv (we_nodes env) x)
      (Var sel, as) | isJust (isClassOpId_maybe sel), [inner] <- filter isValArg as
                    -> localDictionary env inner
      _ -> False

    peelHead e = case e of
      Cast inner co -> let (inner_cos, h) = peelHead inner in (co : inner_cos, h)
      Tick _ inner  -> peelHead inner
      _             -> ([], e)

    stripCasts e = case e of
      Cast inner _ -> stripCasts inner
      Tick _ inner -> stripCasts inner
      _            -> e

    walkLet :: WalkEnv -> Bind Id -> CoreExpr -> WalkOut
    walkLet env (NonRec b rhs) body
      | isNodeRhs b rhs =
          let (shape, d) = localNode env env b rhs
              env' = env { we_nodes = extendVarEnv (we_nodes env) b shape }
          in mempty { wo_defs = [d] } `andOut` walkExpr (withNode (forget [b] env') (b, shape)) body
      | otherwise = walkExpr env rhs `andOut` walkExpr (aliasTo b rhs (forget [b] env)) body
    walkLet env (Rec pairs) body =
      let shapes = [ (b, NodeShape (length (we_pats env)) (ownArity b rhs)) | (b, rhs) <- pairs ]
          env'   = env { we_nodes = foldl' (\m (b, s) -> extendVarEnv m b s) (we_nodes env) shapes }
          defs   = [ snd (localNode env env' b rhs) | (b, rhs) <- pairs ]
      in mempty { wo_defs = defs } `andOut` walkExpr env' body

    withNode env (b, shape) = env { we_nodes = extendVarEnv (we_nodes env) b shape }

    isNodeRhs b rhs = isJoinId b || ownArity b rhs > 0
    ownArity _ rhs = let (_, bndrs, _) = splitNodeRhs rhs in length (filter isId bndrs)

    -- A local node: its lifted parameters are the current parameters of the
    -- enclosing node, then its own. See Note [Totality of desugared Core].
    localNode :: WalkEnv -> WalkEnv -> Id -> CoreExpr -> (NodeShape, NodeDef)
    localNode outer scope b rhs =
      let (rhs_cos, bndrs, inner) = splitNodeRhs rhs
          own   = filter isId bndrs
          shape = NodeShape (length (we_pats outer)) (length own)
          env   = (forget own scope)
                    { we_self = b
                    , we_pats = we_pats outer ++ map SizeVar own }
      in (shape, NodeDef { nd_var = b, nd_body = inner, nd_env = env
                         , nd_extra = mapMaybe (castReason ctx) rhs_cos })

    walkAlt :: WalkEnv -> CoreExpr -> Id -> Alt Id -> WalkOut
    walkAlt env scrut b (Alt con fields rhs) = posOut `andOut` walkExpr env2 rhs
      where
        posOut = case con of
          DataAlt dc | non_pos (dataConTyCon dc) -> bad (NonPositiveType (tyConName (dataConTyCon dc)))
          _ -> mempty
        env1 = aliasTo b scrut (forget (b : fields) env)
        env2 = case (con, scrutVar env scrut) of
          (DataAlt dc, Just v) -> refine dc (filter isId fields) v env1
          _                    -> env1

    scrutVar env e = case stripCasts e of
      Var v -> Just (resolve env v)
      _     -> Nothing

    resolve env v = maybe v (resolve env) (lookupVarEnv (we_aliases env) v)

    -- Replace the pattern variable v by the constructor pattern of the
    -- alternative, and record v as a known constructor application.
    refine dc fields v env =
      env { we_pats  = map (replacePat v (SizeCon dc [] (map SizeVar fields))) (we_pats env)
          , we_known = extendVarEnv (we_known env) v (dc, fields) }

    replacePat v new pat = case pat of
      SizeVar u | u == v    -> new
                | otherwise -> pat
      SizeCon dc ts ps      -> SizeCon dc ts (map (replacePat v new) ps)

    aliasTo b e env = case stripCasts e of
      Var v | v /= b -> env { we_aliases = extendVarEnv (we_aliases env) b (resolve env v) }
      _              -> env

    forget vs env = env
      { we_bound   = extendVarSetList (we_bound env) vs
      , we_aliases = delVarEnvList (we_aliases env) vs
      , we_known   = delVarEnvList (we_known env) vs
      , we_nodes   = delVarEnvList (we_nodes env) vs }

    patArg (SizeVar v)        = ArgVar v
    patArg (SizeCon dc ts ps) = ArgCon dc ts (map patArg ps)

    -- The size of an argument, as far as a pattern can describe it.
    sizeArgOf :: WalkEnv -> CoreExpr -> SizeArg
    sizeArgOf env e = case collectArgs (stripCasts e) of
      (Var f, args)
        | Just dc <- dataConOf f
        -> ArgCon dc [] (map (sizeArgOf env) (filter isValArg args))
      (Var x, []) ->
        let x' = resolve env x
        in case lookupVarEnv (we_known env) x' of
             Just (dc, fs) -> ArgCon dc [] (map (sizeArgOf env . Var) fs)
             Nothing       -> ArgVar x'
      (Var f, _)
        | not (isExternalName (idName f)), isNothing (nodeShape env f)
        -> ArgApp (resolve env f)
      _ -> ArgOther

-- | The lambdas of a node, also under casts and ticks: the casts, the
-- binders and the body. A call of the node passes its arguments to the
-- lambdas.
splitNodeRhs :: CoreExpr -> ([Coercion], [Var], CoreExpr)
splitNodeRhs e = case e of
  Cast inner co -> let (cs, bs, body) = splitNodeRhs inner in (co : cs, bs, body)
  Tick _ inner  -> splitNodeRhs inner
  Lam b inner   -> let (cs, bs, body) = splitNodeRhs inner in (cs, b : bs, body)
  _             -> ([], [], e)

-- | A cast through a non-positive datatype is a positivity obligation.
-- See Note [Totality of desugared Core].
castReason :: ClassifyCtx -> Coercion -> Maybe TotalityReason
castReason ctx co =
  listToMaybe [ NonPositiveType (tyConName tc)
              | ty <- [coercionLKind co, coercionRKind co]
              , tc <- reachableTyCons (cc_fam_envs ctx) ty, cc_non_pos ctx tc ]

-- | The class constraint that a dictionary function gives.
dfunHead :: Type -> Type
dfunHead ty = case coreFullView ty of
  ForAllTy _ _ body                          -> dfunHead body
  FunTy { ft_af = af, ft_res = body }
    | isInvisibleFunArg af                   -> dfunHead body
  DepDictTy _ body                           -> dfunHead body
  _                                          -> ty

-- | Is this the type of equality evidence? Such evidence is a coercion, so
-- it is total.
isEqualityEvidence :: Type -> Bool
isEqualityEvidence ty = case classifyPredType ty of
  EqPred {}       -> True
  ClassPred cls _ -> isEqualityClass cls
  _               -> False

-- | The TyCons whose positivity a binding's Core can need.
coreTyCons :: CoreExpr -> [TyCon]
coreTyCons expr = case expr of
  Var v | Just dc <- isDataConWorkId_maybe v -> [dataConTyCon dc]
        | Just dc <- isDataConWrapId_maybe v -> [dataConTyCon dc]
        | otherwise -> []
  Lit _ -> []
  App f a -> coreTyCons f ++ coreTyCons a
  Lam _ b -> coreTyCons b
  Let (NonRec _ r) b -> coreTyCons r ++ coreTyCons b
  Let (Rec ps) b -> concatMap (coreTyCons . snd) ps ++ coreTyCons b
  Case s _ _ alts -> coreTyCons s ++ concat [ altTcs con ++ coreTyCons r | Alt con _ r <- alts ]
  Cast e co -> coreTyCons e ++ nonDetEltsUniqSet (tyConsOfType (coercionLKind co))
                            ++ nonDetEltsUniqSet (tyConsOfType (coercionRKind co))
  Tick _ e -> coreTyCons e
  Type _ -> []
  Coercion _ -> []
  Pack _ _ e -> coreTyCons e
  Unpack _ _ p b -> coreTyCons p ++ coreTyCons b
  where
    altTcs (DataAlt dc) = [dataConTyCon dc]
    altTcs _            = []

-- | Is a TyCon not strictly positive? A local TyCon uses the analysis of the
-- whole module. The imported TyCons that the module reaches get their SCCs
-- from one graph. The table is lazy, so each TyCon is analysed at most once.
-- See Note [Positivity through type families and indices].
nonPositiveTyCon :: FamInstEnvs -> Module -> NameSet -> [TyCon] -> TyCon -> Bool
nonPositiveTyCon fam_envs this_mod local_non_pos universe = \tc ->
  fromMaybe (compute tc) (lookupNameEnv memo (tyConName tc))
  where
    memo = mkNameEnv [ (tyConName tc, compute tc) | tc <- universe ]
    compute tc
      | isLocal tc = tyConName tc `elemNameSet` local_non_pos
      | not (isImportedData tc) = False
      | otherwise = not (isStrictlyPositiveDatatype fam_envs (sccOf tc) tc)

    isLocal tc = nameModule_maybe (tyConName tc) == Just this_mod
    isImportedData tc =
      not (isLocal tc) && isAlgTyCon tc && not (isClassTyCon tc)
        && not (isAbstractTyCon tc) && not (isFamilyTyCon tc)

    -- Each imported TyCon that the universe reaches, once, with the TyCons
    -- that its constructors mention. A cycle of TyCons cannot leave a unit,
    -- because the units do not depend on each other in a cycle, so the
    -- search stays in the unit of each TyCon.
    reached = go emptyNameSet (filter isImportedData universe)
      where
        go _ [] = []
        go seen (t : ts)
          | tyConName t `elemNameSet` seen = go seen ts
          | otherwise =
              let next = [ t' | t' <- fieldTyCons t, isImportedData t', sameUnit t t' ]
              in (t, next) : go (extendNameSet seen (tyConName t)) (next ++ ts)

    sameUnit t t' = fmap moduleUnit (nameModule_maybe (tyConName t))
                      == fmap moduleUnit (nameModule_maybe (tyConName t'))

    fieldTyCons t =
      [ t'
      | dc <- tyConDataCons t
      , let (_, _, eq_spec, theta, orig_args, _) = dataConFullSig dc
      , ty <- eqSpecPreds eq_spec ++ theta ++ map scaledThing orig_args
      , t' <- reachableTyCons fam_envs ty ]

    scc_env = mkNameEnv
      [ (tyConName t, names)
      | scc <- stronglyConnCompFromEdgedVerticesUniq
                 [ DigraphNode t (tyConName t) (map tyConName next) | (t, next) <- reached ]
      , let ts = flattenSCC scc
            names = mkNameSet (map tyConName ts)
      , t <- ts ]
    sccOf tc = fromMaybe (unitNameSet (tyConName tc)) (lookupNameEnv scc_env (tyConName tc))

-- | Find the data and newtype declarations of the module that contain a
-- non-strictly-positive recursive occurrence.
-- See Note [Positivity through type families and indices].
findNonPositiveDatatypes :: FamInstEnvs -> Module -> [TyCon] -> [TyCon]
findNonPositiveDatatypes fam_envs this_mod tcs =
  [ tc
  | tc <- sortBy (\a b -> compareSpanAndName (nameSrcSpan (tyConName a)) (tyConName a)
                                             (nameSrcSpan (tyConName b)) (tyConName b)) local_tcs
  , let scc_names = fromMaybe (unitNameSet (tyConName tc))
                              (lookupNameEnv scc_env (tyConName tc))
  , not (isStrictlyPositiveDatatype fam_envs scc_names tc)
  ]
  where
    -- The analysis includes generated TyCons, such as the representation
    -- TyCons of data family instances; the report leaves them out.
    local_tcs =
      [ tc
      | tc <- tcs
      , isAlgTyCon tc
      , not (isClassTyCon tc)
      , not (isFamilyTyCon tc)
      , not (isAbstractTyCon tc)
      , nameModule_maybe (tyConName tc) == Just this_mod
      ]
    local_set = mkNameSet (map tyConName local_tcs)
    nodes =
      [ DigraphNode tc (tyConName tc) (datatypeDeps tc)
      | tc <- local_tcs
      ]
    sccs = stronglyConnCompFromEdgedVerticesUniq nodes
    scc_env = mkNameEnv
      [ (tyConName tc, scc_names)
      | scc <- sccs
      , let members   = case scc of
                          AcyclicSCC tc  -> [tc]
                          CyclicSCC  mts -> mts
            scc_names = mkNameSet (map tyConName members)
      , tc <- members
      ]

    datatypeDeps :: TyCon -> [Name]
    datatypeDeps tc =
      [ nm
      | dc <- tyConDataCons tc
      , let (_, _, eq_spec, theta, orig_args, _) = dataConFullSig dc
            tys = eqSpecPreds eq_spec ++ theta ++ map scaledThing orig_args
      , ty <- tys
      , dep_tc <- reachableTyCons fam_envs ty
      , let nm = tyConName dep_tc
      , nm `elemNameSet` local_set
      ]

{- Note [Positivity through type families and indices]
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~
The positivity check looks for the recursive TyCons in the field types of a
constructor. A syntactic search is not enough:

  * A type family can hide the occurrence. In
      type family Self where Self = T
      data T = MkT (Self -> Void)
    the field never names T, but it is `T -> Void`. So the check first
    normalises a field type with the visible family instances
    ('normaliseField'). Then it follows every closed type family
    application that is left: it takes the TyCons on the right-hand sides of
    all equations of the family ('reachableTyCons'). A source table of a
    large elimination, such as `dP u` on a retained field, is such a family.

  * The check cannot see the types that an application of an open family,
    or of a closed type family without equations, stands for. Another module
    can add an instance that makes the application equal to the datatype.
    So such an application counts as an occurrence of every TyCon
    ('isOpaqueFamily'). An application whose kind cannot hold the type of a
    value, such as `n + 1 :: Natural`, does not count.

  * A GADT index can relate an existential type variable to the datatype
    itself. In
      data R a where
        MkR :: (c (c Unit) -> Void) -> R (c Unit)
    no field names R, but a match on `x :: R (R Unit)` gives `c ~ R` by the
    injectivity of type application, so the field is `R (R Unit) -> Void`
    and `w x = case x of MkR f -> f x` applies its own argument. Agda rejects
    such a constructor with a universe check, because it quantifies over
    `Set -> Set`; Haskell has `Type :: Type`, so this check rejects it
    instead. Other evidence can determine an existential variable too: a
    constraint (an equality, a superclass equality, or `Typeable` with
    `eqT`), and also a field, such as `b :~: S` or `TypeRep b` in
      data S = forall b. MkS (b :~: S) (b -> N)
    where `w s@(MkS Refl f) = f s` applies its own argument. So a test of
    the constraints is not enough. Every existential variable whose kind
    can hold the type of a value ('kindHoldsTypes') counts as a variable
    that carries the recursive TyCons in a position that is not strictly
    positive: to the left of an
    arrow, also inside another TyCon such as `Ap c` for
    `newtype Ap c = Ap (c (c Unit))`, whose field uses its parameter. In a
    strictly positive position, such as the field `p x` of
    `AllCons :: p x -> All p xs -> All p (x : xs)`, the variable is
    harmless. A universally quantified parameter is not affected: the type
    of the scrutinee fixes it, so it cannot make the type of a field equal
    to the type of the scrutinee. The containers check its uses. A
    variable of a data kind can hold a type too: with
    `data Box = B (Type -> Type)`, an existential `b :: Box` can be `B R`.

  * The universal variables of each constructor of a container TyCon are
    replaced by the TyCon's own type variables in its fields, so that the
    check sees the parameters that the container's arguments carry, also for
    an imported container. The constructor's existential variables stay.

The normalisation uses a fuel bound, so that a looping family cannot make
the check loop.
-}

-- | Normalise the type families of a constructor field.
-- See Note [Positivity through type families and indices].
normaliseField :: FamInstEnvs -> Type -> Type
normaliseField fam_envs ty =
  reductionReducedType (normaliseTypeWithFuel 64 fam_envs Nominal (expandTypeSynonyms ty))

-- | The TyCons that a type mentions after normalisation, including the TyCons
-- on the right-hand sides of the closed family equations that it reaches.
-- See Note [Positivity through type families and indices].
reachableTyCons :: FamInstEnvs -> Type -> [TyCon]
reachableTyCons fam_envs ty0 = go emptyNameSet [normaliseField fam_envs ty0] []
  where
    go _ [] acc = acc
    go seen (ty : tys) acc =
      let tcs   = nonDetEltsUniqSet (tyConsOfType ty)
          fams  = [ tc | tc <- tcs, isFamilyTyCon tc, not (tyConName tc `elemNameSet` seen) ]
          seen' = extendNameSetList seen (map tyConName fams)
      in go seen' (concatMap familyRhss fams ++ tys) (tcs ++ acc)

    familyRhss fam = map (expandTypeSynonyms . coAxBranchRHS) (closedFamilyBranches fam)

-- | The equations of a closed type family.
closedFamilyBranches :: TyCon -> [CoAxBranch]
closedFamilyBranches fam =
  maybe [] (fromBranches . coAxiomBranches) (closedFamilyTyConCoAxiom_maybe fam)

-- | An open family, or a closed type family without equations, whose
-- applications can be types of values.
-- See Note [Positivity through type families and indices].
isOpaqueFamily :: TyCon -> Bool
isOpaqueFamily tc =
  isFamilyTyCon tc && null (closedFamilyBranches tc) && kindHoldsTypes (tyConResKind tc)

-- | Can a type of this kind be, or contain, the type of a value? A kind can
-- when it mentions @TYPE@, @CONSTRAINT@, a type family, a variable of such
-- a kind, or a data type with a field of such a kind, as @data Box = B
-- (Type -> Type)@ has. So @Natural@, @Bool -> Bool@ and @UTerm n@ with
-- @n :: Nat@ cannot.
-- See Note [Positivity through type families and indices].
kindHoldsTypes :: Kind -> Bool
kindHoldsTypes = go emptyNameSet
  where
    go seen k =
      any (\tc -> isTypeTc tc || isFamilyTyCon tc || holdsByField seen tc) tcs
        || any (go seen . varType) (nonDetEltsUniqSet (tyCoVarsOfType k))
      where
        tcs = nonDetEltsUniqSet (tyConsOfType (expandTypeSynonyms k))

    isTypeTc tc = tc `hasKey` tYPETyConKey || tc `hasKey` cONSTRAINTTyConKey

    -- The set stops the recursion through recursive data types.
    holdsByField seen tc
      | tyConName tc `elemNameSet` seen || not (isAlgTyCon tc) = False
      | otherwise =
          let seen' = extendNameSet seen (tyConName tc)
          in any (go seen' . scaledThing) (concatMap dataConOrigArgTys (tyConDataCons tc))

-- | Does a type reach one of the given TyCons, or an opaque family?
mentionsTyCons :: FamInstEnvs -> NameSet -> Type -> Bool
mentionsTyCons fam_envs rec_tcs ty =
  any (\tc -> tyConName tc `elemNameSet` rec_tcs || isOpaqueFamily tc)
      (reachableTyCons fam_envs ty)

-- | Check that every constructor of a data or newtype declaration is strictly
-- positive with respect to its mutually recursive SCC.
isStrictlyPositiveDatatype :: FamInstEnvs -> NameSet -> TyCon -> Bool
isStrictlyPositiveDatatype fam_envs scc_names tc =
  all strictlyPositiveCon (tyConDataCons tc)
  where
    strictlyPositiveCon :: DataCon -> Bool
    strictlyPositiveCon dc =
      let (_, ex_tvs, eq_spec, theta, orig_args, _) = dataConFullSig dc
          constraints = eqSpecPreds eq_spec ++ theta
          risky = mkVarSet [ tv | tv <- ex_tvs, kindHoldsTypes (tyVarKind tv) ]
      in not (any (mentionsTyCons fam_envs scc_names) constraints)
           && all (strictlyPositiveInSet fam_envs scc_names risky . scaledThing) orig_args


-- | Check that no 'TyCon' in 'initial_rec_tcs' occurs to the left of an arrow,
-- inside a binder kind, under a type family, or in a non-strictly-positive
-- container argument; and that no variable in @risky_tvs@ occurs there
-- either. A risky variable in a strictly positive position is harmless.
-- See Note [Positivity through type families and indices].
strictlyPositiveInSet :: FamInstEnvs -> NameSet -> VarSet -> Type -> Bool
strictlyPositiveInSet fam_envs initial_rec_tcs risky_tvs ty_in =
  go initial_rec_tcs emptyVarSet (normaliseField fam_envs ty_in)
  where
    -- No occurrence: no variable that carries a recursive TyCon, and no
    -- recursive TyCon (also behind a family).
    no_occ rec_tcs pos_tvs ty =
      isEmptyVarSet (tyCoVarsOfType ty `intersectVarSet` pos_tvs)
        && not (mentionsTyCons fam_envs rec_tcs ty)

    -- Nothing that can become an occurrence: also no risky variable. A
    -- position that is not strictly positive needs this.
    no_risk rec_tcs pos_tvs ty =
      no_occ rec_tcs pos_tvs ty
        && isEmptyVarSet (tyCoVarsOfType ty `intersectVarSet` risky_tvs)

    go rec_tcs pos_tvs ty0
      | no_risk rec_tcs pos_tvs ty0 = True
      | otherwise = case coreFullView ty0 of
          TyVarTy _ -> True
          FunTy _ _ _ a b -> no_risk rec_tcs pos_tvs a && go rec_tcs pos_tvs b
          DepFunTy _ bndr b ->
            no_risk rec_tcs pos_tvs (varType bndr)
              && no_risk rec_tcs pos_tvs (idMult bndr)
              && go rec_tcs pos_tvs b
          ForAllTy _ bndr b ->
            no_risk rec_tcs pos_tvs (binderType bndr)
              && go rec_tcs (delVarSet pos_tvs (binderVar bndr)) b
          ExistsTy _ tv b ->
            no_risk rec_tcs pos_tvs (varType tv)
              && go rec_tcs (delVarSet pos_tvs tv) b
          DepDictTy d b ->
            no_risk rec_tcs pos_tvs (varType d) && go rec_tcs pos_tvs b
          CastTy t _ -> go rec_tcs pos_tvs t
          app@(AppTy {})
            -- An application of a variable in a strictly positive position
            -- is fine when its arguments have no occurrence.
            | (fun, args) <- splitAppTys app
            , Just _ <- getTyVar_maybe fun
            -> all (no_occ rec_tcs pos_tvs) args
          TyConApp tc args
            | isAlgTyCon tc
            , not (isClassTyCon tc)
            , not (isFamilyTyCon tc)
            , not (isAbstractTyCon tc)
            , let tc_tvs = tyConTyVars tc
            , equalLength args tc_tvs
            , all (\dc -> let (_, _, eq_spec, _, _, _) = dataConFullSig dc
                          in all (no_occ rec_tcs pos_tvs . expandTypeSynonyms) (eqSpecPreds eq_spec))
                  (tyConDataCons tc)
            -> if tyConName tc `elemNameSet` rec_tcs
                 then all (no_occ rec_tcs pos_tvs) args || eqTypes args (mkTyVarTys tc_tvs)
                 else all (go rec_tcs pos_tvs) args &&
                      let active_tvs = mkVarSet [ tv | (tv, arg) <- zip tc_tvs args
                                                     , not (no_risk rec_tcs pos_tvs arg) ]
                          rec_tcs'   = extendNameSet rec_tcs (tyConName tc)
                          inst_fields dc = map (substTyWithUnchecked (dataConUnivTyVars dc) (mkTyVarTys tc_tvs)
                                                . scaledThing) (dataConOrigArgTys dc)
                      in isEmptyVarSet active_tvs ||
                         all (\dc -> all (go rec_tcs' active_tvs . normaliseField fam_envs) (inst_fields dc))
                             (tyConDataCons tc)
          _ -> False
