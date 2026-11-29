test('T11549', normal, ghci_script, ['T11549.script'])
test('T11786', normal, ghci_script, ['T11786.script'])
test('T14238', normal, ghci_script, ['T14238.script'])
test('NativeGhciModuleScope', extra_files(['GhciScopeDefs.hs']),
     ghci_script, ['NativeGhciModuleScope.script'])
test('NativeGhciLaterCommand', extra_files(['GhciScopeDefs.hs']),
     ghci_script, ['NativeGhciLaterCommand.script'])
test('NativeGhciModuleScopeCallee', extra_files(['GhciScopeDefs.hs']),
     ghci_script, ['NativeGhciModuleScopeCallee.script'])
test('GhciPromptMainStock', extra_files(['GhciStockMain.hs']),
     ghci_script, ['GhciPromptMainStock.script'])
test('NativeBodyExportGhci',
     [extra_files(['../should_compile/NativeBodyExportProv.hs'])],
     ghci_script, ['NativeBodyExportGhci.script'])
test('NativePartialRetainedOpaqueGhci', [extra_files(['../should_fail_extracted/NativePartialRetainedOpaque.hs'])], ghci_script, ['NativePartialRetainedOpaqueGhci.script'])
