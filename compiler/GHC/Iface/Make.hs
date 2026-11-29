
{-# LANGUAGE NondecreasingIndentation #-}

{-
(c) The University of Glasgow 2006-2008
(c) The GRASP/AQUA Project, Glasgow University, 1993-1998
-}

-- | Module for constructing @ModIface@ values (interface files),
-- writing them to disk and comparing two versions to see if
-- recompilation is required.
module GHC.Iface.Make
   ( mkPartialIface
   , mkPartialIfaceWithRuleHeads
   , mkFullIface
   , mkIfaceTc
   , mkRecompUsageInfo
   , mkIfaceExports
   )
where

import GHC.Prelude

import GHC.Hs

import GHC.Stg.EnforceEpt.TagSig (StgCgInfos)
import GHC.StgToCmm.Types (CmmCgInfos (..))

import GHC.Tc.Utils.TcType
import GHC.Tc.Utils.Monad
import GHC.Tc.Gen.SourceTable (isImportedTableWithoutEquations, sourceEquationOwnerOcc, sourceRuleOwners, withheldBodyUses, withholdSourceBodies)
import GHC.Tc.Errors.Types ( TcRnMessage(TcRnExportedBodyUsesWithheld) )
import GHC.Driver.Errors ( printOrThrowDiagnostics )
import GHC.Driver.Errors.Types ( GhcMessage(GhcTcRnMessage) )
import GHC.Driver.Config.Diagnostic ( initDiagOpts, initPrintConfig )
import GHC.Iface.Env ( lookupNameCache )
import GHC.Core.TyCon ( tyConName )
import GHC.Utils.Error ( mkMsgEnvelope )
import GHC.Types.Error ( mkMessages )
import GHC.Data.Bag ( listToBag )

import GHC.Iface.Warnings
import GHC.Iface.Decl
import GHC.Iface.Syntax
import GHC.Iface.Recomp
import GHC.Iface.Load
import GHC.Iface.Ext.Fields
import GHC.HsToCore.Breakpoints.Types (ModBreaks)

import GHC.CoreToIface

import GHC.Core
import GHC.Core.Class
import GHC.Core.Coercion.Axiom
import GHC.Core.Dependent (hasNativeDependentProgram, hasRetainedRuleHead)
import GHC.Core.InstEnv
import GHC.Core.FamInstEnv
import GHC.Core.Ppr
import GHC.Core.RoughMap ( RoughMatchTc(..) )

import GHC.Driver.Config.HsToCore.Usage
import GHC.Driver.Env
import GHC.Driver.DynFlags
import GHC.Driver.Plugins

import GHC.Types.Basic (isStableUserSource)
import GHC.Types.Id
import GHC.Types.Var ( VarBndr(..) )
import GHC.Types.Fixity.Env
import GHC.Types.ForeignStubs (ForeignStubs (NoStubs))
import GHC.Types.InlinePragma (isNeverActive)
import GHC.Types.SafeHaskell
import GHC.Types.Annotations
import GHC.Types.Name
import GHC.Types.Avail
import GHC.Types.Name.Reader
import GHC.Types.Name.Env
import GHC.Types.Name.Set
import GHC.Types.DefaultEnv ( ClassDefaults (..), DefaultEnv, defaultList )
import GHC.Types.Unique.DSet
import GHC.Types.TypeEnv
import GHC.Types.SourceFile
import GHC.Types.TyThing
import GHC.Types.CompleteMatch
import GHC.Types.Name.Cache

import GHC.Utils.Outputable
import GHC.Utils.Panic
import GHC.Utils.Logger
import GHC.Utils.Binary
import GHC.Iface.Binary

import GHC.Data.FastString
import GHC.Data.Maybe

import GHC.HsToCore.Docs
import GHC.HsToCore.Usage

import GHC.Unit
import GHC.Unit.Module.Warnings
import GHC.Unit.Module.ModIface
import GHC.Unit.Module.ModDetails
import GHC.Unit.Module.ModGuts
import GHC.Unit.Module.ModSummary
import GHC.Unit.Module.Deps
import GHC.Unit.Module.WholeCoreBindings (encodeIfaceForeign, emptyIfaceForeign)

import qualified Data.Bits as Bits
import Data.Function
import Data.List ( sortBy )
import Data.Ord
import Data.IORef
import qualified Data.Set as Set
import Data.Traversable
import Data.Foldable ( for_ )
import Data.Word ( Word8 )

{-
************************************************************************
*                                                                      *
\subsection{Completing an interface}
*                                                                      *
************************************************************************
-}

mkPartialIface :: HscEnv
               -> CoreProgram
               -> ModDetails
               -> ModSummary
               -> [ImportUserSpec]
               -> ModGuts
               -> IO PartialModIface
mkPartialIface hsc_env core_prog mod_details mod_summary import_decls guts =
  mkPartialIfaceWithRuleHeads hsc_env core_prog mod_details mod_summary import_decls guts emptyNameSet Nothing

-- | Variant of 'mkPartialIface' preserving typechecked source-rule heads even
-- when interface pragmas are omitted. The last argument contains the
-- functions whose bodies the export list withholds ('tcg_withheld_bodies').
-- See Note [Exporting function bodies] in "GHC.Tc.Gen.SourceTable".
mkPartialIfaceWithRuleHeads
  :: HscEnv
  -> CoreProgram
  -> ModDetails
  -> ModSummary
  -> [ImportUserSpec]
  -> ModGuts
  -> NameSet
  -> Maybe NameSet
  -> IO PartialModIface
mkPartialIfaceWithRuleHeads hsc_env core_prog mod_details mod_summary import_decls
  ModGuts{ mg_module       = this_mod
         , mg_hsc_src      = hsc_src
         , mg_usages       = usages
         , mg_deps         = deps
         , mg_rdr_env      = rdr_env
         , mg_fix_env      = fix_env
         , mg_warns        = warns
         , mg_safe_haskell = safe_mode
         , mg_trust_pkg    = self_trust
         , mg_docs         = docs
         , mg_modBreaks    = modBreaks
         }
  source_rule_owners withheld_bodies
  = do
      self_recomp <- traverse (mkSelfRecomp hsc_env this_mod (ms_hs_hash mod_summary)) usages
      mkIface_ hsc_env this_mod core_prog hsc_src deps rdr_env import_decls fix_env warns self_trust
                safe_mode self_recomp docs mod_details modBreaks source_rule_owners withheld_bodies

-- | Warn about each published body that calls a function whose body the
-- interface withholds: -Wexported-body-uses-withheld.
-- See Note [Exporting function bodies] in "GHC.Tc.Gen.SourceTable".
warnWithheldBodyUses :: HscEnv -> Module -> NameSet -> TypeEnv -> IO ()
warnWithheldBodyUses hsc_env this_mod withheld type_env = do
    let uses = withheldBodyUses this_mod withheld type_env
        local_owners = mkNameEnv [ (tyConName t, idName v) | AnId v <- typeEnvElts type_env
                                                           , Just t <- [sourceTableId_maybe v] ]
        callee c = case lookupNameEnv local_owners (tyConName c) of
          Just g -> pure g
          Nothing | Just occ <- sourceEquationOwnerOcc (nameOccName (tyConName c))
                  -> lookupNameCache (hsc_NC hsc_env) (nameModule (tyConName c)) occ
          Nothing -> pure (tyConName c)
    table_uses <- for uses $ \(f, c) -> do
      g <- callee c
      pure (nameSrcSpan f, f, g)
    -- An instance method that reduces through the table of another function
    -- publishes that table. See Note [Checked dictionary methods] in
    -- GHC.Types.Id.
    alias_uses <- fmap concat $ for [ d | AnId d <- typeEnvElts type_env ] $ \d ->
      fmap concat $ for (sourceMethodAliases d) $ \(sel, target) -> do
        hidden <- withheld_target target
        pure [ (nameSrcSpan (idName d), sel, target) | hidden ]
    let msgs = [ mkMsgEnvelope diag_opts loc neverQualify
                   (GhcTcRnMessage (TcRnExportedBodyUsesWithheld f g))
               | (loc, f, g) <- table_uses ++ alias_uses ]
    printOrThrowDiagnostics (hsc_logger hsc_env) (initPrintConfig dflags) diag_opts
      (mkMessages (listToBag msgs))
  where
    dflags = hsc_dflags hsc_env
    diag_opts = initDiagOpts dflags
    withheld_target target
      | nameIsLocalOrFrom this_mod target = pure (target `elemNameSet` withheld)
      | otherwise = lookupType hsc_env target >>= \case
          Just (AnId v) | Just t <- sourceTableId_maybe v -> pure (isImportedTableWithoutEquations this_mod t)
          _ -> pure False

-- | Fully instantiate an interface. Adds fingerprints and potentially code
-- generator produced information.
--
-- CmmCgInfos is not available when not generating code (-fno-code), or when not
-- generating interface pragmas (-fomit-interface-pragmas). See also
-- Note [Conveying CAF-info and LFInfo between modules] in GHC.StgToCmm.Types.
mkFullIface :: HscEnv -> PartialModIface -> Maybe StgCgInfos -> Maybe CmmCgInfos -> ForeignStubs -> [(ForeignSrcLang, FilePath)] -> IO ModIface
mkFullIface hsc_env partial_iface mb_stg_infos mb_cmm_infos stubs foreign_files = do
    let decls
          | gopt Opt_OmitInterfacePragmas (hsc_dflags hsc_env)
          = mi_decls partial_iface
          | otherwise
          = updateDecl (mi_decls partial_iface) mb_stg_infos mb_cmm_infos

    -- See Note [Foreign stubs and TH bytecode linking]
    mi_simplified_core <- for (mi_simplified_core partial_iface) $ \simpl_core -> do
        fs <- encodeIfaceForeign (hsc_logger hsc_env) (hsc_dflags hsc_env) stubs foreign_files
        return $ (simpl_core { mi_sc_foreign = fs })

    full_iface <-
      {-# SCC "addFingerprints" #-}
      addFingerprints hsc_env $ set_mi_simplified_core mi_simplified_core $ set_mi_decls decls partial_iface

    -- Debug printing
    let unit_state = hsc_units hsc_env
    putDumpFileMaybe (hsc_logger hsc_env) Opt_D_dump_hi "FINAL INTERFACE" FormatText
      (pprModIface unit_state full_iface)
    final_iface <- shareIface (hsc_NC hsc_env) (flagsToIfCompression $ hsc_dflags hsc_env) full_iface
    return final_iface

-- | Compress an 'ModIface' and share as many values as possible, depending on the 'CompressionIFace' level.
-- See Note [Sharing of ModIface].
--
-- We compress the 'ModIface' by serialising the 'ModIface' to an in-memory byte array, and then deserialising it.
-- The deserialisation will deduplicate certain values depending on the 'CompressionIFace' level.
-- See Note [Deduplication during iface binary serialisation] for how we do that.
--
-- Additionally, we cache the serialised byte array, so if the 'ModIface' is not modified
-- after calling 'shareIface', 'writeBinIface' will reuse that buffer without serialising the 'ModIface' again.
-- Modifying the 'ModIface' forces us to re-serialise it again.
shareIface :: NameCache -> CompressionIFace -> ModIface -> IO ModIface
shareIface _ NormalCompression mi = do
  -- In 'NormalCompression', the sharing isn't reducing the memory usage, as 'Name's and 'FastString's are
  -- already shared, and at this compression level, we don't compress/share anything else.
  -- Thus, for a brief moment we simply double the memory residency for no reason.
  -- Therefore, we only try to share expensive values if the compression mode is higher than
  -- 'NormalCompression'
  pure mi
shareIface nc compressionLevel  mi = do
  bh <- openBinMem initBinMemSize
  start <- tellBinWriter bh
  putIfaceWithExtFields QuietBinIFace compressionLevel bh mi
  rbh <- shrinkBinBuffer bh
  seekBinReader rbh start
  res <- getIfaceWithExtFields nc rbh
  forceModIface res
  return res

-- | Initial ram buffer to allocate for writing interface files.
initBinMemSize :: Int
initBinMemSize = 1024 * 1024 -- 1 MB

updateDecl :: [IfaceDecl] -> Maybe StgCgInfos -> Maybe CmmCgInfos -> [IfaceDecl]
updateDecl decls Nothing Nothing = decls
updateDecl decls m_stg_infos m_cmm_infos
  = map update_decl decls
  where
    (non_cafs,lf_infos) = maybe (mempty, mempty)
                                (\cmm_info -> (ncs_nameSet (cgNonCafs cmm_info), cgLFInfos cmm_info))
                                m_cmm_infos
    tag_sigs = fromMaybe mempty m_stg_infos

    update_decl decl@(IfaceId { ifName = nm, ifIdInfo = infos })
      | let not_caffy = elemNameSet nm non_cafs
      , let mb_lf_info = lookupNameEnv lf_infos nm
      , let sig = lookupNameEnv tag_sigs nm
      , warnPprTrace (isNothing mb_lf_info) "updateDecl" (text "Name without LFInfo:" <+> ppr nm) True
        -- Only allocate a new IfaceId if we're going to update the infos
      , isJust mb_lf_info || not_caffy || isJust sig
      = decl { ifIdInfo =
          (if not_caffy then (HsNoCafRefs :) else id) $
          (if isJust sig then (HsTagSig (fromJust sig):) else id) $
          (case mb_lf_info of
             Nothing -> infos -- LFInfos not available when building .cmm files
             Just lf_info -> HsLFInfo (toIfaceLFInfo nm lf_info) : infos) }

    update_decl decl
      = decl




-- | Make an interface from the results of typechecking only.  Useful
-- for non-optimising compilation, or where we aren't generating any
-- object code at all ('NoBackend').
mkIfaceTc :: HscEnv
          -> SafeHaskellMode    -- The safe haskell mode
          -> ModDetails         -- gotten from mkBootModDetails, probably
          -> ModSummary
          -> Maybe CoreProgram
          -> Maybe ModBreaks
          -> TcGblEnv           -- Usages, deprecations, etc
          -> IO ModIface
mkIfaceTc hsc_env safe_mode mod_details mod_summary mb_program mb_modBreaks
  tc_result@TcGblEnv{ tcg_mod = this_mod,
                      tcg_src = hsc_src,
                      tcg_imports = imports,
                      tcg_import_decls = import_decls,
                      tcg_rdr_env = rdr_env,
                      tcg_fix_env = fix_env,
                      tcg_warns = warns
                    }
  = do    let pluginModules = map lpModule (loadedPlugins (hsc_plugins hsc_env))
          let home_unit     = hsc_home_unit hsc_env
          let dflags        = ms_hspp_opts mod_summary
          let deps = mkDependencies home_unit
                                    (tcg_mod tc_result)
                                    (tcg_imports tc_result)
                                    (map mi_module pluginModules)

          usage <- mkRecompUsageInfo hsc_env tc_result
          docs  <- extractDocs dflags tc_result
          self_recomp <- traverse (mkSelfRecomp hsc_env this_mod (ms_hs_hash mod_summary)) usage

          partial_iface <- mkIface_ hsc_env
                   this_mod (fromMaybe [] mb_program) hsc_src
                   deps rdr_env import_decls
                   fix_env warns
                   (imp_trust_own_pkg imports) safe_mode self_recomp
                   docs
                   mod_details
                   mb_modBreaks
                   (sourceRuleOwners (tcg_rules tc_result))
                   (tcg_withheld_bodies tc_result)

          mkFullIface hsc_env partial_iface Nothing Nothing NoStubs []

mkRecompUsageInfo :: HscEnv -> TcGblEnv -> IO (Maybe [Usage])
mkRecompUsageInfo hsc_env tc_result = do
  let dflags = hsc_dflags hsc_env
  if not (gopt Opt_WriteSelfRecompInfo dflags)
    then return Nothing
    else do
     scs <- readIORef (tcg_source_check tc_result)
     let tables = scs_table_uses scs
         evaluated_terms = scs_evaluated_uses scs
         home_rule_deps = scs_home_rule_deps scs
     let used_names = mkUsedNames tc_result `unionNameSet` tables `unionNameSet` evaluated_terms
     dep_files <- (readIORef (tcg_dependent_files tc_result))
     dep_dirs  <- (readIORef (tcg_dependent_dirs tc_result))
     (needed_links, needed_pkgs) <- readIORef (tcg_th_needed_deps tc_result)
     let uc = initUsageConfig hsc_env
         plugins = hsc_plugins hsc_env
         fc = hsc_FC hsc_env
         unit_env = hsc_unit_env hsc_env

     -- Do NOT use semantic module here; this_mod in mkUsageInfo
     -- is used solely to decide if we should record a dependency
     -- or not.  When we instantiate a signature, the semantic
     -- module is something we want to record dependencies for,
     -- but if you pass that in here, we'll decide it's the local
     -- module and does not need to be recorded as a dependency.
     -- See Note [Identity versus semantic module]
     usages <- initIfaceLoad hsc_env $
        mkUsageInfo uc plugins fc unit_env
          (tcg_mod tc_result)
          (imp_mods (tcg_imports tc_result))
          (tcg_import_decls tc_result)
          used_names
          dep_files
          dep_dirs
          (tcg_merged tc_result)
          needed_links
          needed_pkgs
     return (Just (addHomeRuleUsageInfo home_rule_deps usages))

mkIface_ :: HscEnv -> Module -> CoreProgram -> HscSource
         -> Dependencies -> GlobalRdrEnv -> [ImportUserSpec]
         -> NameEnv FixItem -> Warnings GhcRn
         -> Bool
         -> SafeHaskellMode
         -> Maybe IfaceSelfRecomp
         -> Maybe Docs
         -> ModDetails
         -> Maybe ModBreaks
         -> NameSet
         -> Maybe NameSet
         -> IO PartialModIface
mkIface_ hsc_env
         this_mod core_prog hsc_src deps rdr_env import_decls fix_env src_warns
         pkg_trust_req safe_mode self_recomp
         docs
         ModDetails{  md_defaults  = defaults,
                      md_insts     = insts,
                      md_fam_insts = fam_insts,
                      md_rules     = rules,
                      md_anns      = anns,
                      md_types     = type_env,
                      md_exports   = exports,
                      md_complete_matches = complete_matches }
-- NB:  notice that mkIface does not look at the bindings
--      only at the TypeEnv.  The previous Tidy phase has
--      put exactly the info into the TypeEnv that we want
--      to expose in the interface
        modBreaks
        source_rule_owners
        withheld_bodies
  = do
    iface_rules <- traverse (coreRuleToIfaceRule hsc_env type_env) rules
    for_ withheld_bodies $ \withheld -> warnWithheldBodyUses hsc_env this_mod withheld type_env
    let home_unit    = hsc_home_unit hsc_env
        semantic_mod = homeModuleNameInstantiation home_unit (moduleName this_mod)
        entities = typeEnvElts (withholdSourceBodies (fromMaybe emptyNameSet withheld_bodies) type_env)

        simplified_core =
          if gopt Opt_WriteIfSimplifiedCore dflags
          then Just (IfaceSimplifiedCore [ toIfaceTopBind b | b <- core_prog ] modBreaks emptyIfaceForeign)
          else Nothing
        decls  = [ tyThingToIfaceDecl entity
                 | entity <- entities,
                   let name = getName entity,
                   not (isImplicitTyThing entity),
                      -- No implicit Ids and class tycons in the interface file
                   not (isWiredInName name),
                      -- Nor wired-in things; the compiler knows about them anyhow
                   nameIsLocalOrFrom semantic_mod name  ]
                      -- Sigh: see Note [Root-main Id] in GHC.Tc.Module
                      -- NB: ABSOLUTELY need to check against semantic_mod,
                      -- because all of the names in an hsig p[H=<H>]:H
                      -- are going to be for <H>, not the former id!
                      -- See Note [Identity versus semantic module]

        fixities    = sortBy (comparing fst)
          [(occ,fix) | FixItem occ fix <- nonDetNameEnvElts fix_env]
          -- The order of fixities returned from nonDetNameEnvElts is not
          -- deterministic, so we sort by OccName to canonicalize it.
          -- See Note [Deterministic UniqFM] in GHC.Types.Unique.DFM for more details.
        warns       = toIfaceWarnings src_warns
        iface_insts = map instanceToIfaceInst $ fixSafeInstances safe_mode (instEnvElts insts)
        iface_fam_insts = map famInstToIfaceFamInst fam_insts
        trust_info  = setSafeMode safe_mode
        annotations = map mkIfaceAnnotation anns
        icomplete_matches = map mkIfaceCompleteMatch complete_matches
        !rdrs = mkIfaceTopEnv rdr_env

    let iface_rule_heads = mkNameSet
          [ ifRuleHead rule
          | rule <- iface_rules
          , not (ifRuleAuto rule)
          , not (isNeverActive (ifActivation rule)) ]
        all_rule_heads = nameSetElemsStable $ filterNameSet isExternalName $
          source_rule_owners `unionNameSet` iface_rule_heads
        stripped_rule_heads = nameSetElemsStable $ filterNameSet isExternalName $
          source_rule_owners `minusNameSet` iface_rule_heads
    fields <- if null all_rule_heads
      then pure emptyExtensibleFields
      else writeFieldWith sourceRuleHeadsField
             (\bh -> putWithUserData QuietBinIFace NormalCompression bh
                       (all_rule_heads, stripped_rule_heads))
             emptyExtensibleFields
    direct_dep_has_dep <- fmap or $ forM (Set.toList (dep_direct_mods deps)) $ \(_, uid, gwib) -> do
      let mod = mkModule (RealUnit (Definite uid)) (gwib_mod gwib)
      maybe False mi_has_dep_constructs <$> lookupIfaceByModuleHsc hsc_env mod
    let has_existential = any decl_has_existential decls || any rule_has_existential iface_rules
        has_depfun_unfold = any has_special_depfun_unfold decls
        has_dep_constructs = has_existential
                          || has_depfun_unfold
                          || not (null all_rule_heads)
                          || any decl_has_dep decls
                          || any rule_has_dep iface_rules
                          || direct_dep_has_dep
        dep_flags :: Word8
        !dep_flags = (if has_dep_constructs then Bits.bit ifaceHasDepConstructsBit else 0)
                 .|. (if has_existential then Bits.bit ifaceHasExistentialBit else 0)
                 .|. (if has_depfun_unfold then Bits.bit ifaceHasDepFunUnfoldingBit else 0)

    pure $ emptyPartialModIface this_mod
          -- Need to record this because it depends on the -instantiated-with flag
          -- which could change
          & set_mi_sig_of           (if semantic_mod == this_mod
                                      then Nothing
                                      else Just semantic_mod)
          & set_mi_hsc_src          hsc_src
          & set_mi_dep_flags        dep_flags
          & set_mi_self_recomp      self_recomp
          & set_mi_deps             deps
          & set_mi_exports          (mkIfaceExports exports)

          & set_mi_defaults         (defaultsToIfaceDefaults defaults)

          -- Sort these lexicographically, so that
          -- the result is stable across compilations
          & set_mi_insts            (sortBy cmp_inst     iface_insts)
          & set_mi_fam_insts        (sortBy cmp_fam_inst iface_fam_insts)
          & set_mi_rules            (sortBy cmp_rule     iface_rules)

          & set_mi_fixities         fixities
          & set_mi_warns            warns
          & set_mi_anns             annotations
          & set_mi_top_env          rdrs
          & set_mi_decls            decls
          & set_mi_simplified_core  simplified_core
          & set_mi_trust            trust_info
          & set_mi_trust_pkg        pkg_trust_req
          & set_mi_complete_matches (icomplete_matches)
          & set_mi_docs             docs
          & set_mi_abi_hashes       ()
          & set_mi_ext_fields       fields
          & set_mi_hi_bytes         PartialIfaceBinHandle

  where
     cmp_rule     = lexicalCompareFS `on` ifRuleName
     -- Compare these lexicographically by OccName, *not* by unique,
     -- because the latter is not stable across compilations:
     cmp_inst     = comparing (nameOccName . ifDFun)
     cmp_fam_inst = comparing (nameOccName . ifFamInstTcName)

     dflags = hsc_dflags hsc_env

     -- We only fill in mi_top_env if the module was compiled to byte
     -- code.  Otherwise, the compiler may not have retained all the
     -- top-level bindings and they won't be in the TypeEnv (see
     -- Desugar.addExportFlagsAndRules).  The mi_top_env field is used
     -- by GHCi to decide whether the module has its full top-level
     -- scope available. (#5534)
     mkIfaceTopEnv :: GlobalRdrEnv -> IfaceTopEnv
     mkIfaceTopEnv rdr_env
        = let !exports = sortAvails $ gresToAvailInfo $ globalRdrEnvElts $ globalRdrEnvLocal rdr_env
              !imports = mkIfaceImports import_decls
           in IfaceTopEnv exports imports

     ifFamInstTcName = ifFamInstFam

     has_special_depfun_unfold (IfaceId { ifType = ty, ifIdInfo = infos })
       | hasIfaceDepFunType ty = any is_special infos
       where
         is_special (HsUnfold _ (IfCoreUnfold src _ _ rhs))
           = isStableUserSource src
             && (hasIfacePackageExpr rhs
                 || hasIfaceScopedDictType ty
                 || has_iface_scoped_dict_expr rhs)
         is_special _ = False
     has_special_depfun_unfold _ = False

     has_iface_scoped_dict_expr = go_expr
       where
         go_expr IfaceDictApp{} = True
         go_expr (IfaceType ty) = hasIfaceScopedDictType ty
         go_expr (IfaceCo co) = hasIfaceScopedDictCo co
         go_expr (IfaceTuple _ args) = any go_expr args
         go_expr (IfaceLam (bndr, _) rhs) = go_bndr bndr || go_expr rhs
         go_expr (IfaceApp fun arg) = go_expr fun || go_expr arg
         go_expr (IfaceIndexedConArg _ arg) = go_expr arg
         go_expr (IfaceRetainedCharArg arg) = go_expr arg
         go_expr (IfaceRetainedNaturalArg arg) = go_expr arg
         go_expr (IfaceCase scrut _ alts) =
           go_expr scrut || any (\(IfaceAlt _ _ rhs) -> go_expr rhs) alts
         go_expr (IfaceECase scrut ty) = go_expr scrut || hasIfaceScopedDictType ty
         go_expr (IfaceLet binding rhs) = go_bind binding || go_expr rhs
         go_expr (IfaceCast rhs co) = go_expr rhs || hasIfaceScopedDictCo co
         go_expr (IfaceLitRubbish _ ty) = hasIfaceScopedDictType ty
         go_expr (IfaceFCall _ ty) = hasIfaceScopedDictType ty
         go_expr (IfaceTick (IfaceBreakpoint _ args) rhs) =
           any go_expr args || go_expr rhs
         go_expr (IfaceTick _ rhs) = go_expr rhs
         go_expr (IfacePack s w rhs) =
           hasIfaceScopedDictType s || hasIfaceScopedDictType w || go_expr rhs
         go_expr (IfaceUnpack (_, k) (w, _, ty) pkg body) =
           hasIfaceScopedDictType k || hasIfaceScopedDictType w
             || hasIfaceScopedDictType ty || go_expr pkg || go_expr body
         go_expr _ = False

         go_bndr (IfaceTvBndr (_, k)) = hasIfaceScopedDictType k
         go_bndr (IfaceIdBndr (w, _, ty)) =
           hasIfaceScopedDictType w || hasIfaceScopedDictType ty

         go_bind (IfaceNonRec binder rhs) = go_pair (binder, rhs)
         go_bind (IfaceRec pairs) = any go_pair pairs

         go_pair (IfLetBndr _ ty info _, rhs) =
           hasIfaceScopedDictType ty || go_expr rhs || any go_info info

         go_info (HsUnfold _ (IfCoreUnfold _ _ _ rhs)) = go_expr rhs
         go_info (HsUnfold _ (IfDFunUnfold bs args)) =
           any go_bndr bs || any go_expr args
         go_info _ = False

     type_has_exists (IfaceExistsTy {}) = True
     type_has_exists (IfaceDepFunTy _ (w, _, dom) res) =
       type_has_exists w || type_has_exists dom || type_has_exists res
     type_has_exists (IfaceDepDictTy (w, _, dom) res) =
       type_has_exists w || type_has_exists dom || type_has_exists res
     type_has_exists (IfaceForAllTy ma (Bndr b _) body) =
       type_has_exists ma || bndr_has_exists b || type_has_exists body
     type_has_exists (IfaceFunTy _ ma w arg res) =
       type_has_exists ma || type_has_exists w || type_has_exists arg || type_has_exists res
     type_has_exists (IfaceAppTy f args) =
       type_has_exists f || any type_has_exists (appArgsIfaceTypes args)
     type_has_exists (IfaceTyConApp _ args) =
       any type_has_exists (appArgsIfaceTypes args)
     type_has_exists (IfaceTupleTy _ _ args) =
       any type_has_exists (appArgsIfaceTypes args)
     type_has_exists (IfaceCastTy ty _) = type_has_exists ty
     type_has_exists _ = False

     bndr_has_exists (IfaceTvBndr (_, k)) = type_has_exists k
     bndr_has_exists (IfaceIdBndr (w, _, t)) = type_has_exists w || type_has_exists t

     decl_has_existential (IfaceId { ifType = ty, ifIdInfo = infos }) =
       type_has_exists ty || any info_has_pkg infos
       where
         info_has_pkg (HsUnfold _ (IfCoreUnfold _ _ _ rhs)) = hasIfacePackageExpr rhs
         info_has_pkg _ = False
     decl_has_existential (IfaceSynonym { ifSynRhs = rhs }) = type_has_exists rhs
     decl_has_existential (IfaceData { ifCons = cons }) =
       any (any (type_has_exists . snd) . ifConArgTys) (visibleIfConDecls cons)
     decl_has_existential (IfaceAxiom { ifAxBranches = bs }) =
       any (type_has_exists . ifaxbRHS) bs
     decl_has_existential _ = False

     rule_has_existential r =
       isLexicalPackageRule r || any expr_has_exists (ifRuleRhs r : ifRuleArgs r)
       where
         expr_has_exists (IfaceType t) = type_has_exists t
         expr_has_exists e = hasIfacePackageExpr e

     type_has_dep (IfaceDepFunTy {}) = True
     type_has_dep (IfaceDepDictTy {}) = True
     type_has_dep (IfaceExistsTy {}) = True
     type_has_dep (IfaceTermVar {}) = True
     type_has_dep (IfaceNamedTermVar {}) = True
     type_has_dep (IfaceTermAppTy {}) = True
     type_has_dep (IfaceClassAppTy {}) = True
     type_has_dep (IfaceForAllTy ma (Bndr b _) body) =
       type_has_dep ma || bndr_has_dep b || type_has_dep body
     type_has_dep (IfaceFunTy _ ma w arg res) =
       type_has_dep ma || type_has_dep w || type_has_dep arg || type_has_dep res
     type_has_dep (IfaceAppTy f args) =
       type_has_dep f || any type_has_dep (appArgsIfaceTypes args)
     type_has_dep (IfaceTyConApp tc args) =
       isJust (sourceTableTermOcc (nameOccName (ifaceTyConName tc)))
       || any type_has_dep (appArgsIfaceTypes args)
     type_has_dep (IfaceTupleTy _ _ args) =
       any type_has_dep (appArgsIfaceTypes args)
     type_has_dep (IfaceCastTy ty _) = type_has_dep ty
     type_has_dep _ = False

     bndr_has_dep (IfaceTvBndr (_, k)) = type_has_dep k
     bndr_has_dep (IfaceIdBndr (w, _, t)) = type_has_dep w || type_has_dep t

     vbndr_has_dep (Bndr b _) = bndr_has_dep b

     decl_has_dep (IfaceId { ifType = ty, ifIdDetails = dets, ifIdSourceProofRules = prfs }) =
       not (null prfs) || dets_has_dep dets || type_has_dep ty
       where
         dets_has_dep (IfCheckedClosureSourceTableId {}) = True
         dets_has_dep (IfRecSelId { ifRecSelSourceTable = Just _ }) = True
         dets_has_dep _ = False
     decl_has_dep (IfaceData { ifKind = k, ifBinders = bs, ifResKind = rk, ifCtxt = ctxt, ifCons = cons }) =
       type_has_dep k || any vbndr_has_dep bs || type_has_dep rk
       || any type_has_dep ctxt || any con_has_dep (visibleIfConDecls cons)
       where
         con_has_dep c = not (null (ifConArgBinders c))
                      || any (type_has_dep . snd) (ifConArgTys c)
                      || any (type_has_dep . snd) (ifConEqSpec c)
                      || any type_has_dep (ifConCtxt c)
     decl_has_dep (IfaceSynonym { ifKind = k, ifBinders = bs, ifResKind = rk, ifSynRhs = rhs, ifSynSourceProofRules = prfs }) =
       not (null prfs) || type_has_dep k || any vbndr_has_dep bs || type_has_dep rk || type_has_dep rhs
     decl_has_dep (IfaceFamily { ifKind = k, ifBinders = bs, ifResKind = rk, ifFamFlav = flav }) =
       flav_has_dep flav || type_has_dep k || any vbndr_has_dep bs || type_has_dep rk
       where
         flav_has_dep IfaceConstrainedTypeFamilyTyCon = True
         flav_has_dep (IfaceClosedTypeFamilyTyCon IfaceScopedClosedTyFamTyCon{}) = True
         flav_has_dep (IfaceClosedTypeFamilyTyCon IfaceLambdaClosedTyFamTyCon{}) = True
         flav_has_dep _ = False
     decl_has_dep (IfaceAxiom { ifTyCon = tc, ifAxBranches = bs, ifAxSourceProofRules = prfs }) =
       not (null prfs)
       || (isNothing (sourceTableTermOcc (nameOccName (ifaceTyConName tc)))
           && any (\b -> any type_has_dep (appArgsIfaceTypes (ifaxbLHS b)) || type_has_dep (ifaxbRHS b)) bs)
     decl_has_dep (IfaceClass { ifKind = k, ifBinders = bs, ifBody = body }) =
       type_has_dep k || any vbndr_has_dep bs || body_has_dep body
       where
         body_has_dep IfAbstractClass = False
         body_has_dep (IfConcreteClass { ifClassCtxt = ctxt, ifATs = ats, ifSigs = sigs }) =
           any type_has_dep ctxt
           || any (\(IfaceAT d defs) -> decl_has_dep d || any type_has_dep defs) ats
           || any (\(IfaceClassOp _ ty _) -> type_has_dep ty) sigs
     decl_has_dep (IfacePatSyn { ifPatArgs = args, ifPatTy = pat_ty }) =
       any type_has_dep (pat_ty : args)

     rule_has_dep r =
       ifRuleKind r `notElem` [IfaceUserRule, IfaceAutoRule]
       || hasIfacePackageExpr (ifRuleRhs r)

--------------------------
defaultsToIfaceDefaults :: DefaultEnv -> [IfaceDefault]
defaultsToIfaceDefaults = map toIface . defaultList
  where
    toIface ClassDefaults { cd_class = cls
                          , cd_types = tys
                          , cd_warn = warn }
      = IfaceDefault { ifDefaultCls = className cls
                     , ifDefaultTys = map toIfaceType tys
                     , ifDefaultWarn = fmap toIfaceWarningTxt warn }

--------------------------
instanceToIfaceInst :: ClsInst -> IfaceClsInst
instanceToIfaceInst (ClsInst { is_dfun = dfun_id, is_flag = oflag
                             , is_cls_nm = cls_name, is_cls = cls
                             , is_tcs = rough_tcs
                             , is_orphan = orph
                             , is_warn = warn })
  = assert (cls_name == className cls) $
    IfaceClsInst { ifDFun     = idName dfun_id
                 , ifOFlag    = oflag
                 , ifInstCls  = cls_name
                 , ifInstTys  = ifaceRoughMatchTcs $ tail rough_tcs
                   -- N.B. Drop the class name from the rough match template
                   --      It is put back by GHC.Core.InstEnv.mkImportedClsInst
                 , ifInstOrph = orph
                 , ifInstWarn = fmap toIfaceWarningTxt warn }

--------------------------
famInstToIfaceFamInst :: FamInst -> IfaceFamInst
famInstToIfaceFamInst (FamInst { fi_axiom    = axiom
                               , fi_fam      = fam
                               , fi_tcs      = rough_tcs
                               , fi_orphan   = orphan })
  = IfaceFamInst { ifFamInstAxiom    = coAxiomName axiom
                 , ifFamInstFam      = fam
                 , ifFamInstTys      = ifaceRoughMatchTcs rough_tcs
                 , ifFamInstOrph     = orphan }

ifaceRoughMatchTcs :: [RoughMatchTc] -> [Maybe IfaceTyCon]
ifaceRoughMatchTcs tcs = map do_rough tcs
  where
    do_rough RM_WildCard     = Nothing
    do_rough (RM_KnownTc n) = Just (toIfaceTyCon_name n)

--------------------------
coreRuleToIfaceRule :: HscEnv -> TypeEnv -> CoreRule -> IO IfaceRule
-- A plugin that installs a BuiltinRule in a CoreDoPluginPass should
-- ensure that there's another CoreDoPluginPass that removes the rule.
-- Otherwise a module using the plugin and compiled with -fno-omit-interface-pragmas
-- would cause panic when the rule is attempted to be written to the interface file.
coreRuleToIfaceRule _ _ rule@(BuiltinRule {})
  = pprPanic "toHsRule:" (pprRule rule)

coreRuleToIfaceRule hsc_env type_env rule@(Rule { ru_name = name, ru_fn = fn,
                            ru_act = act, ru_bndrs = bndrs,
                            ru_args = args, ru_rhs = rhs,
                            ru_orphan = orph, ru_auto = auto, ru_origin = origin })
  = do
    head_thing <- if not auto && imported
                  then GHC.Driver.Env.lookupType hsc_env fn
                  else pure (lookupTypeEnv type_env fn)
    pure IfaceRule { ifRuleName   = name,
                ifActivation = act,
                ifRuleBndrs  = map toIfaceBndr bndrs,
                ifRuleHead   = fn,
                ifRuleArgs   = map do_arg args,
                ifRuleRhs    = toIfaceExpr rhs,
                ifRuleKind   = kind head_thing,
                ifRuleOrph   = orph }
  where
    imported = maybe False (/= origin) (nameModule_maybe fn)
    kind head_thing
         | not auto, Just (AnId fun) <- head_thing, hasRetainedRuleHead fun =
             if imported then IfaceImportedRetainedRule else IfaceRetainedUserRule
         | hasNativeDependentProgram [] [rule] =
             if auto then IfaceRetainedAutoRule
             else case nameModule_maybe fn of
               Just owner | owner /= origin, NotOrphan{} <- orph -> IfaceAnchoredErasedRule
               _ -> IfaceErasedUserRule
         | auto = IfaceAutoRule
         | otherwise = IfaceUserRule

        -- For type args we must remove synonyms from the outermost
        -- level.  Reason: so that when we read it back in we'll
        -- construct the same ru_rough field as we have right now;
        -- see tcIfaceRule
    do_arg (Type ty)     = IfaceType (toIfaceType (deNoteType ty))
    do_arg (Coercion co) = IfaceCo   (toIfaceCoercion co)
    do_arg arg           = toIfaceExpr arg


{-
************************************************************************
*                                                                      *
       COMPLETE Pragmas
*                                                                      *
************************************************************************
-}

mkIfaceCompleteMatch :: CompleteMatch -> IfaceCompleteMatch
mkIfaceCompleteMatch (CompleteMatch cls mtc) =
  -- NB: Sorting here means that COMPLETE {P, Q} and COMPLETE {Q, P} are
  -- considered identical, in particular for recompilation checking.
  IfaceCompleteMatch (sortBy stableNameCmp $ uniqDSetToList cls) mtc


{-
************************************************************************
*                                                                      *
       Keeping track of what we've slurped, and fingerprints
*                                                                      *
************************************************************************
-}


mkIfaceAnnotation :: Annotation -> IfaceAnnotation
mkIfaceAnnotation (Annotation { ann_target = target, ann_value = payload })
  = IfaceAnnotation {
        ifAnnotatedTarget = fmap nameOccName target,
        ifAnnotatedValue = payload
    }

mkIfaceImports :: [ImportUserSpec] -> [IfaceImport]
mkIfaceImports = map go
  where
    go (ImpUserSpec decl ImpUserAll)
      = IfaceImport decl ImpIfaceAll
    go (ImpUserSpec decl (ImpUserExplicit env parents_of_implicits))
      = IfaceImport decl (ImpIfaceExplicit (sortAvails env) (nameSetElemsStable parents_of_implicits))
    go (ImpUserSpec decl (ImpUserEverythingBut ns))
      = IfaceImport decl (ImpIfaceEverythingBut (nameSetElemsStable ns))
    go (ImpUserSpec decl ImpUserDependOnly)
      = IfaceImport decl ImpIfaceDependOnly

mkIfaceExports :: [AvailInfo] -> [IfaceExport] -- Sort to make canonical
mkIfaceExports as = case sortAvails as of DefinitelyDeterministicAvails sas -> sas

{-
Note [Original module]
~~~~~~~~~~~~~~~~~~~~~
Consider this:
        module X where { data family T }
        module Y( T(..) ) where { import X; data instance T Int = MkT Int }
The exported Avail from Y will look like
        X.T{X.T, Y.MkT}
That is, in Y,
  - only MkT is brought into scope by the data instance;
  - but the parent (used for grouping and naming in T(..) exports) is X.T
  - and in this case we export X.T too

In the result of mkIfaceExports, the names are grouped by defining module,
so we may need to split up a single Avail into multiple ones.
-}

{-
Note [Sharing of ModIface]
~~~~~~~~~~~~~~~~~~~~~~~~~~
A 'ModIface' contains many duplicated values such as 'Name', 'FastString' and 'IfaceType'.
'Name's and 'FastString's are already deduplicated by default using the 'NameCache' and
'FastStringTable' respectively.
However, 'IfaceType' can be quite expensive in terms of memory usage.
To improve the sharing of 'IfaceType', we introduced deduplication tables during
serialisation of 'ModIface', see Note [Deduplication during iface binary serialisation].

We can improve the sharing of 'ModIface' at run-time as well, by serialising the 'ModIface' to
an in-memory buffer, and then deserialising it again.
This implicitly shares duplicated values.

To avoid re-serialising the 'ModIface' when writing it to disk, we save the serialised 'ModIface' buffer
in 'mi_hi_bytes_' field of said 'ModIface'. This buffer is written to disk directly in 'putIfaceWithExtFields'.
If we have to modify the 'ModIface' after 'shareIface' is called, the buffer needs to be discarded.
-}
