test('DepFail1', normal, compile_fail, [''])
test('RAE_T32a', req_th, compile_fail, [''])
test('TypeSkolEscape', normal, compile_fail, ['-fprint-explicit-runtime-reps'])
test('BadTelescope', normal, compile_fail, [''])
test('BadTelescope2', normal, compile_fail, [''])
test('BadTelescope3', normal, compile_fail, [''])
test('BadTelescope4', normal, compile_fail, [''])
test('BadTelescope5', normal, compile_fail, [''])
test('PromotedClass', normal, compile_fail, [''])
test('SelfDep', normal, compile_fail, [''])
test('SelfDepCls', normal, compile_fail, [''])
test('RenamingStar', normal, compile_fail, [''])
test('T11407', normal, compile_fail, [''])
test('T11334b', normal, compile_fail, [''])
test('T11471', normal, compile_fail, [''])
test('T12081', normal, compile_fail, [''])
test('T13135', normal, compile_fail, [''])
test('T13601', normal, compile_fail, [''])
test('T13780a', normal, compile_fail, [''])
test('T13780c', [extra_files(['T13780b.hs'])],
                multimod_compile_fail, ['T13780c', ''])
test('T13895', normal, compile_fail, [''])
test('T14066', normal, compile_fail, [''])
test('T14066c', normal, compile_fail, [''])
test('T14066d', normal, compile_fail, [''])
test('T14066e', normal, compile_fail, [''])
test('T14066f', normal, compile_fail, [''])
test('T14066g', normal, compile_fail, [''])
test('T14845_fail1', normal, compile_fail, [''])
test('T14845_fail2', normal, compile_fail, [''])
test('T14845_compile', normal, compile_fail, [''])
test('T15245', normal, compile_fail, [''])
test('T15215', normal, compile_fail, [''])
test('T15308', normal, compile_fail, ['-fno-print-explicit-kinds'])
test('T15343', normal, compile_fail, [''])
test('T15380', normal, compile_fail, [''])
test('T15588', normal, compile_fail, [''])
test('T15591b', normal, compile_fail, [''])
test('T15591c', normal, compile_fail, [''])
test('T15743c', normal, compile_fail, [''])
test('T15743d', normal, compile_fail, [''])
test('T15825', normal, compile_fail, [''])
test('T15859', normal, compile_fail, [''])
test('T15859a', normal, compile_fail, [''])
test('T15264', normal, compile_fail, [''])
test('T16326_Fail1', normal, compile_fail, [''])
test('T16326_Fail2', normal, compile_fail, [''])
test('T16326_Fail3', normal, compile_fail, [''])
test('T16326_Fail4', normal, compile_fail, [''])
test('T16326_Fail5', normal, compile_fail, [''])
test('T16326_Fail6', normal, compile_fail, [''])
test('T16326_Fail7', normal, compile_fail, [''])
test('T16326_Fail8', normal, compile_fail, [''])
test('T16326_Fail9', normal, compile_fail, [''])
test('T16326_Fail10', normal, compile_fail, [''])
test('T16326_Fail11', normal, compile_fail, [''])
test('T16326_Fail12', normal, compile_fail, [''])

test('T16391b', normal, compile_fail, ['-fprint-explicit-runtime-reps'])

# T16391b got an ASSERT error during -ddump-tc-trace (#19495)
# So we run it again with -ddump-tc-trace and a new name
# Little changes in the trace output don't matter; just search for "panic!"
test('T19495', [ grep_errmsg(r'panic!') ], compile_fail, ['-dsuppress-uniques -ddump-tc-trace'])

test('T16344', normal, compile_fail, [''])
test('T16344a', normal, compile_fail, [''])
test('T16418', normal, compile_fail, [''])
test('T17541', normal, compile_fail, [''])
test('T17541b', normal, compile_fail, [''])
test('T13135_simple', normal, compile_fail, [''])
test('T17131', normal, compile_fail, [''])
test('T14880', normal, compile_fail, [''])
test('T14880-2', normal, compile_fail, [''])
test('T15076', normal, compile_fail, [''])
test('T15076b', normal, compile_fail, [''])
test('T17687', normal, compile_fail, [''])
test('T18271', normal, compile_fail, [''])
test('NativeSourceTableWrong',
     extra_files(['../should_compile/ClosedTableLibrary.hs']),
     multimod_compile_fail,
     ['NativeSourceTableWrong', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeIndexedListContents',
     extra_files(['IndexedPrefix.hs']),
     multimod_compile_fail, ['NativeIndexedListContents', '-v0'])
test('NativeListBoundaryPartial',
     extra_files(['../should_compile/PackedVecLibrary.hs']),
     multimod_compile_fail,
     ['NativeListBoundaryPartial', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeListIndexDiagnostics',
     extra_files(['../should_compile/PackedVecLibrary.hs',
                  'ParameterizedIndexLibrary.hs']),
     multimod_compile_fail,
     ['NativeListIndexDiagnostics', '-v0 -fwrite-source-equations'])
test('NativeSourcePlusRecursion', normal, compile, [''])
test('NativeSourceProductRule',
     extra_files(['../should_compile/PackedVecLibrary.hs']),
     multimod_compile_fail,
     ['NativeSourceProductRule', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeLetMethodRule',
     extra_files(['../should_compile/PackedVecLibrary.hs']),
     multimod_compile_fail,
     ['NativeLetMethodRule', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeSourceLengthFamily', req_th, compile_fail, [''])
test('NativeOpenTermLimit', normal, compile_fail, [''])
retry_chars = extra_files(['RetryCharacters.hs'])
test('NativeOpenRetryWrong', [req_interp, req_rts_linker, only_ways(['normal']), retry_chars],
     multimod_compile_fail,
     ['NativeOpenRetryWrong', '-v0 -fdefer-type-errors -Wno-partial-type-signatures ' + config.ghc_th_way_flags])
test('NativeOpenRetryUnknown', [normal, retry_chars], multimod_compile_fail,
     ['NativeOpenRetryUnknown', '-v0 -fdefer-type-errors -Wno-partial-type-signatures'])
test('NativeOpenRetryGiven', [normal, retry_chars], multimod_compile_fail,
     ['NativeOpenRetryGiven', '-v0 -Wno-partial-type-signatures'])
test('NativeOpenRetryNoGen', [normal, retry_chars], multimod_compile_fail,
     ['NativeOpenRetryNoGen', '-v0 -Wno-partial-type-signatures'])
test('NativeOpenRetrySafe', [normal, retry_chars], multimod_compile_fail,
     ['NativeOpenRetrySafe', '-v0 -Wno-partial-type-signatures'])
test('NativeOpenRetryQuote', [req_th, retry_chars], multimod_compile_fail,
     ['NativeOpenRetryQuote', '-v0 -Wno-partial-type-signatures'])
test('NativeClosedEvalSafe',
     extra_files(['ClosedLengthProducer.hs']),
     multimod_compile_fail, ['NativeClosedEvalSafe', '-v0'])
test('NativeClosedCharWildcard', normal, compile_fail, [''])
test('NativeClosedCharWrong', [req_interp, req_rts_linker, only_ways(['normal'])],
     compile_fail, [config.ghc_th_way_flags])
test('NativeClosedListsWrong',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedListsLib.hs'])],
     multimod_compile_fail, ['NativeClosedListsWrong', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedListsBottom',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedListsLib.hs'])],
     multimod_compile_fail, ['NativeClosedListsBottom', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedSourceMixed', normal, compile_fail, [''])
for name in ['NativeClosedSourceAmbiguous', 'NativeClosedLengthNoCast', 'NativeClosedResultDictionary']:
    test(name, [req_interp, req_rts_linker, only_ways(['normal'])],
         compile_fail, [config.ghc_th_way_flags])
test('NativeClosedComputedEmpty',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedListsLib.hs'])],
     multimod_compile_fail, ['NativeClosedComputedEmpty', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedNestedKind',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedListsLib.hs'])],
     multimod_compile_fail, ['NativeClosedNestedKind', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedNestedResultAmbiguous',
     [req_interp, req_rts_linker, only_ways(['normal'])],
     compile_fail, [config.ghc_th_way_flags])
for name in ['NativeClosedNestedResultDictionary', 'NativeClosedNestedResultNoCast']:
    test(name, [req_interp, req_rts_linker, only_ways(['normal']),
                extra_files(['../should_run/NativeClosedSumLib.hs'])],
         multimod_compile_fail, [name, '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedNestedMissing',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedListsLib.hs', '../should_run/NativeClosedSumLib.hs'])],
     multimod_compile_fail, ['NativeClosedNestedMissing', '-v0 ' + config.ghc_th_way_flags])
for name in ['NativeClosedConstructorAmbiguous', 'NativeClosedConstructorEvidence']:
    test(name, [req_interp, req_rts_linker, only_ways(['normal']),
                extra_files(['../should_run/NativeClosedCompoundListsLib.hs'])],
         multimod_compile_fail, [name, '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedEnumKind',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedEnumA.hs', '../should_run/NativeClosedEnumB.hs'])],
     multimod_compile_fail, ['NativeClosedEnumKind', '-v0 ' + config.ghc_th_way_flags])
for name in ['NativeClosedLazyParcelKind']:
    test(name, [req_interp, req_rts_linker, only_ways(['normal']),
                extra_files(['LazyParcel.hs'])],
         multimod_compile_fail, [name, '-v0 ' + config.ghc_th_way_flags])
for name in ['NativeClosedIndexedVecEmpty', 'NativeClosedSomeVecAmbiguous']:
    test(name, [req_interp, req_rts_linker, only_ways(['normal']),
                extra_files(['NativeClosedIndexFailures.hs',
                             'IndexedVec.hs'])],
         multimod_compile_fail, [name, '-v0 ' + config.ghc_th_way_flags])
for name in ['NativeClosedIndexedWrongKind', 'NativeClosedIndexedWrongValue']:
    test(name, [req_interp, req_rts_linker, only_ways(['normal']),
                extra_files(['IndexedMark.hs'])],
         multimod_compile_fail, [name, '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedWrongAlternative', [req_interp, req_rts_linker, only_ways(['normal'])],
     compile_fail, [config.ghc_th_way_flags])
test('NativeClosedSaturatedKinds',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedListsLib.hs'])],
     multimod_compile_fail, ['NativeClosedSaturatedKinds', '-v0 ' + config.ghc_th_way_flags])
for test_name in ['NativeClosedSaturatedUnder', 'NativeClosedSaturatedOver']:
    test(test_name, [req_interp, req_rts_linker, only_ways(['normal'])],
         compile_fail, [config.ghc_th_way_flags])
test('NativeClosedSaturatedMissing',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedListsLib.hs', '../should_run/NativeClosedSumLib.hs'])],
     multimod_compile_fail, ['NativeClosedSaturatedMissing', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedSaturatedAmbiguous',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedSumLib.hs'])],
     multimod_compile_fail, ['NativeClosedSaturatedAmbiguous', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedNestedStrict',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedListsLib.hs'])],
     multimod_compile_fail, ['NativeClosedNestedStrict', '-v0 ' + config.ghc_th_way_flags])
test('NativeSplitResult',
     extra_files(['../should_compile/PackedVecLibrary.hs']),
     multimod_compile_fail, ['NativeSplitResult', '-v0 -fomit-interface-pragmas'])
test('NativeSourceLengthEmpty',
     extra_files(['../should_compile/PackedVecLibrary.hs']),
     multimod_compile_fail,
     ['NativeSourceLengthEmpty', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeTypeNumeralWrong',
     extra_files(['../should_compile/PackedVecLibrary.hs']),
     multimod_compile_fail,
     ['NativeTypeNumeralWrong', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core'])
test('NativeMethodGiven',
     extra_files(['../should_compile/PackedVecLibrary.hs']),
     multimod_compile_fail,
     ['NativeMethodGiven', '-v0 -fdefer-type-errors -Wno-simplifiable-class-constraints -fomit-interface-pragmas'])
test('NativeClosedSumMissing',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedSumLib.hs'])],
     multimod_compile_fail,
     ['NativeClosedSumMissing', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedSumLocal',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedSumLib.hs'])],
     multimod_compile_fail,
     ['NativeClosedSumLocal', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedSumHidden',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedSumLib.hs'])],
     multimod_compile_fail,
     ['NativeClosedSumHidden', '-v0 ' + config.ghc_th_way_flags])
test('NativeClosedSumAmbiguous',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedSumLib.hs'])],
     multimod_compile_fail,
     ['NativeClosedSumAmbiguous', '-v0 ' + config.ghc_th_way_flags])

for name in ['NativeClosedComputedSiblingsAmbiguous', 'NativeClosedComputedSiblingsMismatch']:
    test(name, [req_interp, req_rts_linker, only_ways(['normal'])],
         compile_fail, [config.ghc_th_way_flags])

test('NativeClosedCallbackKinds',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedCallbackLib.hs'])],
     multimod_compile_fail, ['NativeClosedCallbackKinds', '-v0 ' + config.ghc_th_way_flags])

test('NativePercentArrowQuoteUnknown', [req_th, only_ways(['normal'])],
     compile_fail, ['-fdiagnostics-show-caret'])

test('NativeTypeCaseRetainedReify', [req_th, only_ways(['normal'])],
     compile_fail, ['-fdiagnostics-show-caret ' + config.ghc_th_way_flags])
test('NativeNestedSumCaptureWrong', normal, compile_fail, [''])
test('NativeIrredIndexEvidence', normal, compile_fail, [''])
test('NativeFamilyIndexEvidence', normal, compile_fail, [''])
test('NativeRetainedSumInference', normal, compile_fail, [''])
test('NativeIndexOperandFamily', normal, compile_fail, [''])
test('NativeExprSigWrongReceiver', normal, compile_fail, [''])
test('NativeRetainedSecondColumn', normal, compile_fail, [''])
test('NativeRetainedSecondGuard', normal, compile_fail, ['-Werror=incomplete-patterns'])
test('NativeRetainedTypeDomain', normal, compile, [''])
test('NativeRetainedTypeWitnessMismatch', normal, compile_fail, [''])
test('NativeRetainedTypeOperandContext', normal, compile_fail, [''])
test('NativeRetainedTypeWitnessSynthesis', normal, compile_fail, [''])
test('NativeNestedSumRecursiveAlias', normal, compile_fail, [''])
test('NativeNestedSumFamilyReturn', normal, compile_fail, [''])
test('NativeNullaryForwardingLoop', normal, compile_fail, [''])
test('NativeModifierPolymorphicKind', normal, compile_fail, [''])
test('DependentHoleFits', normal, compile_fail, ['-fno-show-provenance-of-hole-fits -frefinement-level-hole-fits=2 -fabstract-refinement-hole-fits'])
test('RetainedAppHoles', normal, compile_fail, ['-fno-show-provenance-of-hole-fits -dsuppress-uniques'])
test('NativeCalledHoleNoPanic', normal, compile_fail, ['-fno-show-valid-hole-fits'])
test('NativeHoleLaterSignedFit', normal, compile_fail, ['-fno-show-provenance-of-hole-fits'])
test('NativeEarlyHoleLaterSignedFit', normal, compile_fail, ['-fno-show-provenance-of-hole-fits'])
test('NativeSourceTypeAppFail', normal, compile_fail, [''])
test('NativeClosedFunDepTermVarFixpoint', normal, compile_fail, [''])
test('NativeNonPositiveFail', normal, compile_fail, ['-Werror=non-positive-datatypes'])
test('NativeNonPositiveHiddenFail',
     extra_files(['NativeNonPositiveHiddenProvider.hs']),
     multimod_compile_fail, ['NativeNonPositiveHiddenFail', '-v0 -Werror=non-positive-datatypes'])
test('NativeTotalityFail', normal, compile_fail, ['-Werror=totality'])
test('NativeTotalityCoverageFail', normal, compile_fail, ['-Werror=non-total-bindings'])
test('NativeTotalityRejected', normal, compile_fail, ['-Werror=totality'])
test('NativeTotalityRuleFail', normal, compile_fail, ['-Werror=non-total-bindings'])
test('NativeTotalityTerminating', normal, compile_fail, ['-Werror=non-total-bindings'])
test('NativeTotalityImports',
     extra_files(['NativeTotalityImportsProv.hs', 'NativeTotalityImportsPlain.hs',
                  'NativeTotalityImportsBoot.hs', 'NativeTotalityImportsBoot.hs-boot']),
     multimod_compile_fail, ['NativeTotalityImports', '-v0'])
test('NativeLargeElimCatchAllStuck', normal, compile_fail, [''])
test('NativeClosedFusedRule', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['NativeClosedFusedRuleLib.hs'])], multi_compile_fail, [None, [('NativeClosedFusedRuleLib.hs', '')], '-O1 -fenable-rewrite-rules -fno-omit-interface-pragmas -fno-ignore-interface-pragmas -fno-worker-wrapper -fno-write-if-simplified-core ' + config.ghc_th_way_flags])
test('NativeOpenPairLinkable', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeOpenPairLinkableAux.hs', '../should_run/NativeOpenPairLinkableWorker.hs', 'NativeOpenPairLinkableMixed.hs'])], multimod_compile_fail, ['NativeOpenPairLinkable', '-v0 -fenable-rewrite-rules -fno-omit-interface-pragmas -fno-write-if-simplified-core ' + config.ghc_th_way_flags])
closed_rule_files = ['NativeClosedRuleNat.hs', 'NativeClosedRuleId.hs', 'NativeClosedRuleName.hs',
                     'NativeClosedRuleOrphan.hs', 'NativeClosedRuleWrap.hs', 'NativeClosedRuleHelper.hs']
test('NativeClosedCallRule',
     [req_interp, req_rts_linker, only_ways(['normal']), extra_files(closed_rule_files)],
     multimod_compile_fail, ['NativeClosedCallRule', '-v0 -O1 ' + config.ghc_th_way_flags])
test('NativeClosedCallRuleInline',
     [req_interp, req_rts_linker, only_ways(['normal']), extra_files(closed_rule_files)],
     multimod_compile_fail, ['NativeClosedCallRuleInline', '-v0 -O1 ' + config.ghc_th_way_flags])
test('NativeClosedCallRuleLocal',
     [req_interp, req_rts_linker, only_ways(['normal']), extra_files(closed_rule_files)],
     multimod_compile_fail, ['NativeClosedCallRuleLocal', '-v0 -O1 ' + config.ghc_th_way_flags])
test('NativeTypeVariableSomeFail', normal, compile_fail, [''])
test('NativeIdentityRuleLocalO1', normal, compile_fail, ['-O1'])
test('NativeIdentityRuleImportedO1',
     [extra_files(['NativeIdentityRuleO1Prov.hs'])],
     multimod_compile_fail, ['NativeIdentityRuleImportedO1', '-v0 -O1'])
test('NativeNewtypeRetainedFieldMatch', normal, compile_fail, [''])
test('NativeNewtypeRetainedFieldCase', normal, compile_fail, [''])
test('NativeNewtypeRetainedFieldIface',
     [extra_files(['NativeNewtypeRetainedFieldIfaceProv.hs'])],
     multimod_compile_fail, ['NativeNewtypeRetainedFieldIface', '-v0'])
test('NativeNewtypeRetainedSig', normal, compile_fail, [''])
test('NativeNewtypeNestedRetained', normal, compile_fail, [''])
test('NativeOpaqueUncertifiedCallsFail', normal, compile_fail, [''])
test('NativeOpenTypeOperandsStuck', normal, compile_fail, [''])
test('NativeClosedCallRuleOperand',
     [req_interp, req_rts_linker, only_ways(['normal']), extra_files(closed_rule_files)],
     multimod_compile_fail, ['NativeClosedCallRuleOperand', '-v0 -O1 ' + config.ghc_th_way_flags])
test('NativeClosedCallRuleCallback',
     [req_interp, req_rts_linker, only_ways(['normal']), extra_files(closed_rule_files)],
     multimod_compile_fail, ['NativeClosedCallRuleCallback', '-v0 -O1 ' + config.ghc_th_way_flags])
test('NativeClosedCallRuleImporter',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(closed_rule_files + ['NativeClosedRuleProof.hs'])],
     multimod_compile_fail, ['NativeClosedCallRuleImporter', '-v0 -O1 ' + config.ghc_th_way_flags])
test('NativeClosedCallPartialTableWrong',
     [req_interp, req_rts_linker, only_ways(['normal']),
      extra_files(['../should_run/NativeClosedCallPartialTableProv.hs'])],
     multimod_compile_fail, ['NativeClosedCallPartialTableWrong', '-v0'])
test('NativeClosedComputedPair', [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/ComputedPair.hs', '../should_run/ComputedPairProof.hs', '../should_run/PairProjection.hs', 'NativeClosedComputedPairAlias.hs'])], multimod_compile_fail, ['NativeClosedComputedPair', '-v0 -fomit-interface-pragmas -fno-write-if-simplified-core -fenable-rewrite-rules -Wno-inline-rule-shadowing ' + config.ghc_th_way_flags])
test('NativeRetainedFieldLazyPatternFail', normal, compile_fail, [''])
test('NativeTypeRepRetainedIndexFail', normal, compile_fail, [''])
test('NativeForEachForallOrNothingFail', normal, compile_fail, [''])
test('NativeIntLiteralsApartFail', normal, compile_fail, [''])
test('NativeIndexedScrutinisedArgFail', normal, compile_fail, [''])
test('NativeRetainedGivenCongruenceFail', normal, compile_fail, [''])
test('NativeForeachThenForallConFail', normal, compile_fail, [''])
test('NativeRetainedReflGivenFail', normal, compile_fail, [''])
test('NativeRetainedReflGivenCycleFail', normal, compile_fail, [''])
test('NativeUnsupportedOptionFail', normal, compile_fail, ['-fwrite-if-simplified-core'])

# See Note [Exporting function bodies] in GHC.Tc.Gen.SourceTable.
test('NativeBodyExportTypeOnly',
     [extra_files(['../should_compile/NativeBodyExportProv.hs'])],
     multimod_compile_fail, ['NativeBodyExportTypeOnly', '-v0'])
test('NativeBodyExportH2010Fail',
     [extra_files(['../should_compile/NativeBodyExportProv.hs'])],
     multimod_compile_fail, ['NativeBodyExportH2010Fail', '-v0'])
test('NativeBodyExportSyntax', normal, compile_fail, [''])
test('NativeUnsaturatedFamilyNoExt', normal, compile_fail, [''])
test('NativeRetainedNestedListFail', normal, compile_fail, [''])
test('NativeExistsPatSynSpineFail', normal, compile_fail, [''])
test('NativeExistsQualifiedPackFail', normal, compile_fail, [''])
test('NativeBodyExportClosedFail',
     [req_interp, req_rts_linker, only_ways(['normal']), extra_files(['../should_run/NativeBodyExportClosedProv.hs'])],
     multimod_compile_fail, ['NativeBodyExportClosedFail', '-v0 ' + config.ghc_th_way_flags])
test('NativeCallSpineGivenFail', normal, compile_fail, [''])
# See Note [Nested contexts in constructor signatures without DependentTypes]
# in GHC.Rename.Module.
test('GadtNestedContextStock', normal, compile_fail, [''])
test('NativeTableLocalInstanceFail', normal, compile_fail, [''])
test('NativeTableLocalInstanceOverlap', normal, compile_fail, [''])
test('NativeTableLocalInstanceNoDT', normal, compile_fail, [''])
test('RetainedFieldEqClassFail', normal, compile_fail, [''])
test('RetainedFieldEqPrefixFail', normal, compile_fail, [''])
test('RetainedFieldEqCoerceFail', normal, compile_fail, [''])
test('RetainedFieldEqPromoteFail', normal, compile_fail, [''])
test('RetainedFieldEqPrimSigFail', normal, compile_fail, [''])
test('TerminatingMissing', normal, compile_fail, [''])
test('TerminatingLoop', normal, compile_fail, ['-freduction-depth=20'])
test('TerminatingStlcEvalMissing', normal, compile_fail, [''])
test('EarlyClosureHelperRule', normal, compile_fail, ['-O1'])
