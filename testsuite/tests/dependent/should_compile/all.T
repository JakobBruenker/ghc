test('Dep1', only_ways(['normal']), compile, [''])
test('Dep2', only_ways(['normal']), compile, [''])
test('Dep3', [only_ways(['normal']), js_broken(22364)], compile, [''])
test('KindEqualities', only_ways(['normal']), compile, [''])
test('KindEqualities2', [req_th,only_ways(['normal'])], compile, [''])
test('Rae31', [req_th,only_ways(['normal'])], compile, [''])
test('RAE_T32b', [req_th,only_ways(['normal'])], compile, [''])
test('KindLevels', normal, compile, [''])
test('RaeBlogPost', normal, compile, [''])
test('mkGADTVars', normal, compile, [''])
test('TypeLevelVec',normal,compile, [''])
test('T9632', normal, compile, [''])

# dynamic-paper used to run out of simplifier ticks because of
# infinite inlining, but the new case-depth mechanism cuts that off,
# so it now compiles fine.
#
# Historical notes: The dynamic-paper test fails in the profasm way if we don't increase
# the simplifier tick limit. If we do, we run out of stack
# space. If we increase the stack size enough with -K,
# we run out of simplifier ticks again. This is
# discussed in #11330.
test('dynamic-paper', normal, compile, [''])

test('T11311', normal, compile, [''])
test('T11405', normal, compile, [''])
test('T11241', normal, compile, [''])
test('T11711', normal, compile, [''])
test('CastedConstructorGivens', normal, compile, ['-dcore-lint -dstg-lint'])
test('RaeJobTalk', normal, compile, [''])
test('T11635', normal, compile, [''])
test('T11719', normal, compile, [''])
test('T11966', normal, compile, [''])
test('T12442', normal, compile, [''])
test('T13538', normal, compile, [''])
test('T12176', normal, compile, [''])
test('T14038', normal, compile, [''])
test('T12742', normal, compile, [''])
test('T13910', [req_th], compile, [''])
test('T13938', [req_th, extra_files(['T13938a.hs'])], makefile_test, ['T13938'])
test('T14556', normal, compile, [''])
test('T14720', normal, compile, [''])
test('T14066a', normal, compile, [''])
test('T14749', normal, compile, [''])
test('T14991', normal, compile, [''])
test('DkNameRes', normal, compile, [''])
test('T15346', normal, compile, [''])
test('T15419', normal, compile, [''])
test('T14066h', normal, compile, [''])
test('T15666', normal, compile, [''])
test('T15725', normal, compile, [''])
test('T15743', normalise_version('ghc-internal', 'base'), compile, ['-ddump-types -fprint-explicit-foralls'])
test('InferDependency', normal, compile, [''])
test('T15743e', normalise_version('ghc-internal', 'base'), compile, ['-ddump-types -fprint-explicit-foralls'])
test('T15076c', normal, compile, [''])
test('T15829', normal, compile, [''])
test('T14729', normalise_version('ghc-internal', 'base'), compile, ['-ddump-types -fprint-typechecker-elaboration -fprint-explicit-coercions'])
test('T14729kind', normal, ghci_script, ['T14729kind.script'])
test('T16326_Compile1', normal, compile, [''])
test('T16326_Compile2', normal, compile, [''])
test('T16391a', normal, compile, [''])
test('T16344b', normal, compile, [''])
test('T16347', normal, compile, [''])
test('T18660', normal, compile, [''])
test('T12174', normal, compile, [''])
test('LopezJuan', normal, compile, [''])
test('T25387', normal, compile, [''])
test('T12239', normal, compile, [''])
test('T12088a', normal, compile, [''])
test('T12088b', normal, compile, [''])
test('T12088c', normal, compile, [''])
test('T12088d', normal, compile, [''])
test('T12088e', normal, compile, [''])
test('T12088f', normal, compile, [''])
test('T12088g', normal, compile, [''])
test('T12088i', normal, compile, [''])
test('T12088j', normal, compile, [''])
test('T12088sg1', normal, compile, [''])
test('T12088sg2', normal, compile, [''])
test('T12088sg3', normal, compile, [''])
test('T12088mm1', [extra_files(['T12088mm1_helper.hs'])], multimod_compile, ['T12088mm1', '-v0'])
test('T12088mm2', [extra_files(['T12088mm2_helper.hs'])], multimod_compile, ['T12088mm2', '-v0'])
test('T12088mm3', [extra_files(['T12088mm3_helper.hs'])], multimod_compile, ['T12088mm3', '-v0'])
test('T13790', normal, compile, [''])
test('T14668a', normal, compile, [''])
test('T14668b', normal, compile, [''])
test('T15561', normal, compile, [''])
test('T16410', normal, compile, [''])
test('T16448', normal, compile, [''])
test('T16693', normal, compile, [''])
test('T19611', normal, compile, [''])
test('T20875', normal, compile, [''])
test('T21172', normal, compile, [''])
test('T22257a', normal, compile, [''])
test('T22257b', normal, compile, [''])
test('T25238', normal, compile, [''])
test('T25834', normal, compile, [''])
test('GADTSingletons', normal, compile, [''])
test('NativeNestedSumCapture', normal, compile, [''])
test('NativeDependentResultBinders', normal, compile, [''])
test('NativeTypeLamLargeElim', normal, compile, ['-dcore-lint'])
test('NativeHigherOrderLargeElim', normal, compile, ['-dcore-lint -dstg-lint'])
test('NativeTypeCaseQuote', [req_th, only_ways(['normal'])],
     compile, [config.ghc_th_way_flags])
test('NativeSourceCallQuote', [req_th, only_ways(['normal'])],
     compile, [config.ghc_th_way_flags])

test('NativeSourceCallIface',
     extra_files(['ClosedTableLibrary.hs',
                  'PackedVecLibrary.hs',
                  'NativeMethodAliases.hs',
                  'NativeMethodAliasClient.hs',
                  'NativeLiteralClient.hs',
                  'RetainedSumOperator.hs']),
     makefile_test, ['NativeSourceCallIface'])

test('DepIfaceSerialization',
     extra_files(['DepIfaceSerialization.hs',
                  'DepIfaceSerializationClient.hs']),
     makefile_test, ['DepIfaceSerialization'])
test('NativeSameModNonStructuralOpen', normal, compile, ['-dcore-lint -dstg-lint'])

test('NoPolyKindsOpenFamMatchability',
     [extra_files(['NoPolyKindsOpenFamMatchabilityA.hs'])],
     multimod_compile, ['NoPolyKindsOpenFamMatchability', '-v0 -dcore-lint'])
test('DefunKindSynonymMatchability', normal, compile, ['-dcore-lint'])
test('PromotedConCallbackMatchability', normal, compile, ['-dcore-lint'])
test('ForeachConCallbackMatchability', normal, compile, ['-O1 -dcore-lint'])
test('LinearPolyMultSumCase', normal, compile, ['-O1 -dcore-lint'])
test('OpenFamBinderKindMatchability', normal, compile, ['-dcore-lint'])
test('FindSatArityCoercedResult', normal, compile, ['-O1 -dcore-lint'])
test('PromotedConKindArrowMatchability', normal, compile, ['-O1 -dcore-lint'])
test('NativeSourceTypeApp',
     [extra_files(['NativeSourceTypeAppProv.hs'])],
     multimod_compile, ['NativeSourceTypeApp', '-v0 -dcore-lint'])
test('NativeTotalityWarnings', normal, compile, ['-Wtotality'])
test('NativeTotalityAccepted', normal, compile, ['-Werror=totality'])
test('NativeTotalityLargeElim', normal, compile, ['-Werror=totality'])
test('NativeTotalityIface',
     extra_files(['NativeTotalityIface.hs', 'NativeTotalityIfaceClient.hs',
                  'NativeTotalityIfacePlain.hs']),
     makefile_test, ['NativeTotalityIface'])
test('NativeTotalityRecomp',
     extra_files(['NativeTotalityRecomp.hs', 'NativeTotalityRecompProvA.hs',
                  'NativeTotalityRecompProvB.hs']),
     makefile_test, ['NativeTotalityRecomp'])
test('NativeTypeRhsLocalBinds', normal, compile, [''])
test('NativeSourceFamilyConParam', normal, compile, ['-dcore-lint'])
test('NativeRuleFreeIdentity',
     [extra_files(['NativeRuleFreeIdentityProv.hs'])],
     multimod_compile, ['NativeRuleFreeIdentity', '-v0 -O1'])
test('NativeEtaReducedLargeElim', normal, compile, ['-dcore-lint'])
test('NativeCaseFieldLargeElim', normal, compile, ['-dcore-lint'])
test('NativeStagedCalleeTable', normal, compile, ['-dcore-lint'])
test('NativeIdentityOverApplied', normal, compile, ['-dcore-lint'])
test('NativeComposeTypeCallback', normal, compile, ['-dcore-lint'])
test('NativeEtaPartialCall', normal, compile, ['-dcore-lint'])
test('NativeOpenFunctionOperand', normal, compile, ['-dcore-lint'])
test('NativeLargeElimCatchAll', normal, compile, ['-dcore-lint'])
test('NativeLetOneOperandAlias', normal, compile, ['-dcore-lint'])
test('NativeGeneratedInaccessible', normal, compile, ['-Winaccessible-code'])
test('NativeGeneratedInaccessibleLowered', normal, compile, ['-Winaccessible-code -fno-show-error-context'])
test('NativeClosedCharResult', normal, compile, [''])
test('NativeClosedCharRigid', normal, compile, [''])
test('NativeClosedCompoundListBottom', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedCompoundListsLib.hs'])], multimod_compile, ['NativeClosedCompoundListBottom', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedCompoundListUnsupported', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedCompoundListsLib.hs'])], multimod_compile, ['NativeClosedCompoundListUnsupported', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedEnumAbstract', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedEnumA.hs'])], multimod_compile, ['NativeClosedEnumAbstract', '-O1 -v0 ' + config.ghc_th_way_flags])
test('NativeClosedEnumField', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedEnumA.hs'])], multimod_compile, ['NativeClosedEnumField', '-O1 -v0 ' + config.ghc_th_way_flags])
test('NativeClosedEnumOperand', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedEnumA.hs'])], multimod_compile, ['NativeClosedEnumOperand', '-O1 -v0 ' + config.ghc_th_way_flags])
test('NativeClosedEnumPartial', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedEnumA.hs'])], multimod_compile, ['NativeClosedEnumPartial', '-O1 -v0 ' + config.ghc_th_way_flags])
test('NativeClosedExpanding', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedEnumA.hs'])], multimod_compile, ['NativeClosedExpanding', '-O1 -v0 ' + config.ghc_th_way_flags])
test('NativeClosedIndexFamily', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/NativeClosedIndexFailures.hs', '../should_fail/IndexedVec.hs'])], multimod_compile, ['NativeClosedIndexFamily', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedIndexHidden', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/NativeClosedIndexFailures.hs', '../should_fail/IndexedVec.hs'])], multimod_compile, ['NativeClosedIndexHidden', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedIndexedContext', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/NativeClosedIndexedContextLib.hs'])], multimod_compile, ['NativeClosedIndexedContext', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedIndexedPartial', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/IndexedMark.hs'])], multimod_compile, ['NativeClosedIndexedPartial', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedLazyParcelDemand', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/LazyParcel.hs'])], multimod_compile, ['NativeClosedLazyParcelDemand', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedLazyParcelEscape', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/LazyParcel.hs'])], multimod_compile, ['NativeClosedLazyParcelEscape', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedOtherEither', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedChoiceLib.hs'])], multimod_compile, ['NativeClosedOtherEither', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedPresentBottom', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedChoiceLib.hs'])], multimod_compile, ['NativeClosedPresentBottom', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedSomeVecIndexVisibility', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/NativeClosedWitnessFailures.hs', '../should_fail/IndexedVec.hs', '../should_fail/ExistentialVec.hs'])], multimod_compile, ['NativeClosedSomeVecIndexVisibility', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedUnsupportedAlternative', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeClosedChoiceLib.hs'])], multimod_compile, ['NativeClosedUnsupportedAlternative', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedWitnessMismatch', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/NativeClosedWitnessFailures.hs', '../should_fail/IndexedVec.hs', '../should_fail/ExistentialVec.hs'])], multimod_compile, ['NativeClosedWitnessMismatch', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedWitnessMissing', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_fail/NativeClosedWitnessFailures.hs', '../should_fail/IndexedVec.hs', '../should_fail/ExistentialVec.hs'])], multimod_compile, ['NativeClosedWitnessMissing', '-v0 ' + config.ghc_th_way_flags])
test('NativeSourceFieldCoverage', normal, compile, [''])
test('NativeSourceLengthRecursion', normal, compile, [''])
test('NativeSourceProductRecursion', extra_files(['../should_compile/PackedVecLibrary.hs']), multimod_compile, ['NativeSourceProductRecursion', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeSourceTablePartial', normal, compile, [''])
test('NativeClosedBatchBadWitness', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ExistentialVec.hs', '../should_run/IndexedVec.hs', '../should_run/WitnessedBatch.hs', '../should_run/RectangularTable.hs', '../should_fail_extracted/NativeClosedBatchWrongWitnessLib.hs'])], multimod_compile, ['NativeClosedBatchBadWitness', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedBatchClassEvidence', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ExistentialVec.hs', '../should_run/IndexedVec.hs', '../should_run/WitnessedBatch.hs', '../should_run/RectangularTable.hs', '../should_fail_extracted/NativeClosedBatchWrongWitnessLib.hs'])], multimod_compile, ['NativeClosedBatchClassEvidence', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedBatchDemandTail', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ExistentialVec.hs', '../should_run/IndexedVec.hs', '../should_run/WitnessedBatch.hs'])], multimod_compile, ['NativeClosedBatchDemandTail', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedBatchEqualityEvidence', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ExistentialVec.hs', '../should_run/IndexedVec.hs', '../should_run/WitnessedBatch.hs', '../should_run/RectangularTable.hs', '../should_fail_extracted/NativeClosedBatchWrongWitnessLib.hs'])], multimod_compile, ['NativeClosedBatchEqualityEvidence', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedBatchHiddenRejects', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ExistentialVec.hs', '../should_run/IndexedVec.hs', '../should_run/WitnessedBatch.hs', '../should_run/RectangularTable.hs'])], multimod_compile, ['NativeClosedBatchHiddenRejects', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedBatchNestedField', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ExistentialVec.hs', '../should_run/IndexedVec.hs', '../should_run/WitnessedBatch.hs', '../should_run/RectangularTable.hs', '../should_fail_extracted/NativeClosedBatchWrongWitnessLib.hs'])], multimod_compile, ['NativeClosedBatchNestedField', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedBatchUnsupportedField', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ExistentialVec.hs', '../should_run/IndexedVec.hs', '../should_run/WitnessedBatch.hs', '../should_run/RectangularTable.hs', '../should_fail_extracted/NativeClosedBatchWrongWitnessLib.hs'])], multimod_compile, ['NativeClosedBatchUnsupportedField', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedComputedPairRepeatPartial', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ComputedPair.hs'])], multimod_compile, ['NativeClosedComputedPairRepeatPartial', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core -fenable-rewrite-rules -Wno-inline-rule-shadowing ' + config.ghc_th_way_flags])
test('NativeGadtImplicitSourcePartialFail', normal, compile, [''])
test('NativeLocalBooleanResultStagingFail', normal, compile, [''])
test('NativeLocalOpenStrict', normal, compile, [''])
test('NativeLocalOpenTermCycle', normal, compile, [''])
test('NativeOpenBuildDepthFail', extra_files(['../should_run/OpenBuildWorker.hs', '../should_run/NativeOpenBuildControls.hs']), multimod_compile, ['NativeOpenBuildDepthFail', '-v0 -freduction-depth=110'])
test('NativeOpenBuildHiddenFail', extra_files(['../should_run/OpenBuildWorker.hs', '../should_run/NativeOpenBuildControls.hs']), multimod_compile, ['NativeOpenBuildHiddenFail', '-v0'])
test('NativeOpenBuildStrictFail', extra_files(['../should_run/OpenBuildWorker.hs', '../should_run/NativeOpenBuildControls.hs']), multimod_compile, ['NativeOpenBuildStrictFail', '-v0'])
test('NativeOpenConcreteGuardedListStrictFail', extra_files(['../should_fail_extracted/NativeOpenConcreteGuardedListStrictLib.hs']), multimod_compile, ['NativeOpenConcreteGuardedListStrictFail', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeOpenInstalledAppendBadWorkersFail', extra_files(['../should_fail_extracted/NativeOpenInstalledAppendBadWorkers.hs']), multimod_compile, ['NativeOpenInstalledAppendBadWorkersFail', '-v0 -O2 -fomit-interface-pragmas'])
test('NativeOpenInstalledDropWhileStrictFail', extra_files(['../should_run/NativeOpenSpanShapes.hs']), multimod_compile, ['NativeOpenInstalledDropWhileStrictFail', '-v0'])
test('NativeOpenInstalledDropWhileWalkFail', extra_files(['../should_fail_extracted/NativeOpenInstalledDropWhileBadWalks.hs']), multimod_compile, ['NativeOpenInstalledDropWhileWalkFail', '-v0 -O2'])
test('NativeOpenUserGuardedTailFail', extra_files(['../should_fail_extracted/NativeOpenUserGuardedTailStrictLib.hs']), multimod_compile, ['NativeOpenUserGuardedTailFail', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeSizeListNoDescentFail', extra_files(['../should_run/PreludeMapLengthSize.hs', '../should_run/NativeSizeListNoDescentSource.hs']), multimod_compile, ['NativeSizeListNoDescentFail', '-v0'])
test('NativeVoidAbsurdMissingRow', normal, compile, [''])
test('NativeOpaqueUncertifiedCalls', normal, compile, ['-O2 -dcore-lint'])
test('NativeOpenTypeOperands', normal, compile, ['-dcore-lint'])
test('NativeClosedCallBootRule', [req_interp, only_ways(['normal'])],
     compile, ['-O1 -package containers ' + config.ghc_th_way_flags])
# An exported large elimination publishes its table, whatever the export
# list says about its types. See Note [Export lists and published tables].
test('NativeLargeElimHiddenConsRec', normal, compile, [''])
test('NativeLargeElimHiddenConsCli', extra_files(['NativeLargeElimHiddenConsCli_Prov.hs']), multimod_compile, ['NativeLargeElimHiddenConsCli', '-v0'])
test('NativeLargeElimSameModHiddenCons', normal, compile, [''])
test('NativeLargeElimHiddenRhsCli', extra_files(['NativeLargeElimHiddenRhsCli_Prov.hs']), multimod_compile, ['NativeLargeElimHiddenRhsCli', '-v0'])
test('NativeLargeElimHiddenClosRec', normal, compile, [''])
test('NativeMutualLargeElimUnexportedRhs', normal, compile, [''])
test('NativeLargeElimHiddenRhsRec', req_th, compile, [''])
test('NativeNonRecIndexed',
     [extra_files(['NativeNonRecIndexedProv.hs'])],
     multimod_compile, ['NativeNonRecIndexed', '-v0 -dcore-lint'])
test('NativeIndexedAccumulator', normal, compile, ['-dcore-lint'])
test('NativeIndexedCallbackAccum',
     [extra_files(['NativeIndexedCallbackAccumProv.hs'])],
     multimod_compile, ['NativeIndexedCallbackAccum', '-v0 -dcore-lint'])
test('NativeUncalledColumn',
     [extra_files(['NativeUncalledColumnProv.hs'])],
     multimod_compile, ['NativeUncalledColumn', '-v0 -dcore-lint'])
test('NativeRetainedGivenCongruence', normal, compile, ['-dcore-lint'])
test('NativeUnrecognizedModifiersFlag', normal, compile, ['-Werror -Wno-unrecognized-modifiers'])
test('NativeNullaryForwardingFamily', normal, compile, [''])
test('NativeModifierKindVariable', normal, compile, [''])
test('NativeCheckedClosureLocalLookupFail', normal, compile, [''])
test('NativeLocalBooleanResultAbstractFail', normal, compile, [''])
test('NativePolyNestedHiddenCon', normal, compile, [''])
test('NativeSameModHideLookupCon', normal, compile, [''])
test('NativeSameModHideTermCon', normal, compile, [''])
test('NativeSameModHideUCtxCon', normal, compile, [''])
test('NativeClosedCallRuleControl',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_fail/NativeClosedRuleNat.hs', '../should_fail/NativeClosedRuleId.hs',
                   '../should_fail/NativeClosedRuleName.hs'])],
     multimod_compile, ['NativeClosedCallRuleControl', '-v0 -O1 ' + config.ghc_th_way_flags])

# See Note [Exporting function bodies] in GHC.Tc.Gen.SourceTable.
test('NativeBodyExport',
     [extra_files(['NativeBodyExportProv.hs', 'NativeBodyExportReexport.hs',
                   'NativeBodyExportNoList.hs'])],
     multimod_compile, ['NativeBodyExport', '-v0 -dcore-lint'])
test('NativeBodyExportPlainImport',
     [extra_files(['NativeBodyExportProv.hs'])],
     multimod_compile, ['NativeBodyExportPlainImport', '-v0 -dcore-lint -Wno-missing-body-imports'])
test('NativeBodyExportH2010',
     [extra_files(['NativeBodyExportProv.hs'])],
     multimod_compile, ['NativeBodyExportH2010', '-v0 -O1 -dcore-lint'])
test('NativeBodyExportRecomp',
     [extra_files(['NativeBodyExportProv.hs', 'NativeBodyExportReexport.hs',
                   'NativeBodyExportRecompClient.hs'])],
     makefile_test, ['NativeBodyExportRecomp'])
test('NativeMatchabilityPolyFamily', normal, compile, ['-dcore-lint'])
test('NativePmcRetainedGivens', normal, compile, [''])
test('NativeRetainedReflGiven', normal, compile, ['-dcore-lint'])
test('NativePromotedRetainedField', normal, compile, ['-dcore-lint'])
test('NativeNamedSiblingDeclField', extra_files(['../should_run/PackedVecLibrary.hs']), multimod_compile, ['NativeNamedSiblingDeclField', '-v0'])
# See Note [Exporting function bodies] in GHC.Tc.Gen.SourceTable.
test('NativeBodyExportWarn', [extra_files(['NativeBodyExportWarnProv.hs'])],
     multimod_compile, ['NativeBodyExportWarn', '-v0'])
test('NativeBodyExportWarnNone', normal, compile, [''])
test('NativeBodyExportWarnNoList', [extra_files(['NativeBodyExportWarnProv.hs'])],
     multimod_compile, ['NativeBodyExportWarnNoList', '-v0'])
test('NativeBodyExportWarnH2010', normal, compile, [''])
test('NativeBodyImportWarn', [extra_files(['NativeBodyExportProv.hs'])],
     multimod_compile, ['NativeBodyImportWarn', '-v0'])
test('NativeBodyImportWarnClosed',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeBodyExportClosedProv.hs'])],
     multimod_compile, ['NativeBodyImportWarnClosed', '-v0 ' + config.ghc_th_way_flags])
test('NativeBodyImportWarnNone', [extra_files(['NativeBodyImportWarnProv.hs'])],
     multimod_compile, ['NativeBodyImportWarnNone', '-v0'])
test('NativeBodyImportMinimal',
     [extra_files(['NativeBodyExportProv.hs', 'NativeBodyImportWarn.hs'])],
     makefile_test, ['NativeBodyImportMinimal'])
test('NativeLambdaCapturesPolyFunction', normal, compile, ['-dcore-lint'])
test('NativeCallSpineGiven', normal, compile, ['-dcore-lint'])
test('NativeEmptyCaseWildcardRows', normal, compile, ['-Werror=incomplete-patterns -Werror=inaccessible-code'])
test('NativeDependentCaseUnreachableNil', normal, compile, ['-Werror=incomplete-patterns -Werror=overlapping-patterns'])
test('NativePartialRetainedClosed', normal, compile, ['-Werror=overlapping-patterns -Werror=inaccessible-code'])
test('NativePartialRetainedStuck', normal, compile, ['-Werror=overlapping-patterns -Werror=inaccessible-code'])
# See Note [Nested contexts in constructor signatures without DependentTypes]
# in GHC.Rename.Module.
test('GadtNestedContextStockOk', normal, compile, [''])
# See Note [Implicitly quantified functions] in GHC.Tc.Gen.HsType.
test('NativeImplicitFunctionTrap', normal, compile, [''])
test('NativeImplicitFunctionNone', normal, compile, [''])
test('NativeImplicitFunctionH2010', normal, compile, [''])
test('NativeTableLocalInstanceType', normal, compile, ['-dcore-lint'])
test('RetainedFieldEqStep', normal, compile, ['-dcore-lint'])
test('RetainedFieldEqCmpB', normal, compile, ['-dcore-lint'])
test('RetainedFieldEqCmp', normal, compile, ['-dcore-lint'])
test('RetainedFieldEqCoverage', normal, compile, ['-dcore-lint'])
test('RetainedResultComputed', normal, compile, ['-dcore-lint'])
test('RetainedFieldEqInterior', normal, compile, ['-dcore-lint'])
test('TerminatingNominal', normal, compile, ['-dcore-lint -Wtotality'])
test('TerminatingNoDependentTypes', normal, compile, [''])
test('TerminatingStlcEval', normal, compile, ['-dcore-lint'])
test('EarlyClosureInlinedHelper', normal, compile, ['-dcore-lint'])
test('EarlyClosureInlinedHelperO1', extra_files(['EarlyClosureInlinedHelper.hs']), multimod_compile, ['EarlyClosureInlinedHelper', '-v0 -O1 -dcore-lint'])
test('EarlyClosureInlinedHelperO2', extra_files(['EarlyClosureInlinedHelper.hs']), multimod_compile, ['EarlyClosureInlinedHelper', '-v0 -O2 -dcore-lint'])
test('NativeTypeCaseOpenMissingCatchAll', normal, compile, ['-Wincomplete-patterns'])
