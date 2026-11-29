-- | Which rewrite rules GHC trusts not to change the value of an expression.
-- See Note [Rewrite rules and closed calls] in GHC.Tc.Gen.ClosedEval.
module GHC.Core.Rules.Trust
  ( trustedClosedRule
  , bootRuleUnit
  , bootRulePackages
  ) where

import GHC.Prelude

import GHC.Core (CoreRule (..), isAutoRule, ruleActivation)
import GHC.Types.InlinePragma (isNeverActive)
import GHC.Unit.Info (unitPackageNameString)
import GHC.Unit.State (UnitState, lookupUnitId)
import GHC.Unit.Types (UnitId, ghcInternalUnitId, moduleUnitId)

-- | A rule that cannot make a closed call disagree with its run-time value.
-- See Note [Rewrite rules and closed calls] in GHC.Tc.Gen.ClosedEval.
trustedClosedRule :: UnitState -> CoreRule -> Bool
trustedClosedRule _ BuiltinRule{} = True
trustedClosedRule units rule =
  isAutoRule rule || isNeverActive (ruleActivation rule) ||
  bootRuleUnit units (moduleUnitId (ru_origin rule))

-- | Whether a unit is one of the GHC boot libraries.
-- See Note [Rewrite rules and closed calls] in GHC.Tc.Gen.ClosedEval.
bootRuleUnit :: UnitState -> UnitId -> Bool
bootRuleUnit units uid = uid == ghcInternalUnitId ||
  maybe False ((`elem` bootRulePackages) . unitPackageNameString) (lookupUnitId units uid)

-- | The GHC boot libraries, whose rewrite rules a closed call trusts.
-- See Note [Rewrite rules and closed calls] in GHC.Tc.Gen.ClosedEval.
bootRulePackages :: [String]
bootRulePackages =
  [ "array", "base", "binary", "bytestring", "Cabal", "Cabal-syntax", "containers"
  , "deepseq", "directory", "exceptions", "file-io", "filepath", "ghc", "ghc-bignum"
  , "ghc-boot", "ghc-boot-th", "ghc-compact", "ghc-experimental", "ghc-heap"
  , "ghc-internal", "ghc-platform", "ghc-prim", "ghc-toolchain", "ghci"
  , "haddock-api", "haddock-library", "haskeline", "hpc", "integer-gmp", "mtl"
  , "os-string", "parsec", "pretty", "process", "semaphore-compat", "stm"
  , "template-haskell", "template-haskell-lift", "template-haskell-quasiquoter"
  , "terminfo", "text", "time", "transformers", "unix", "Win32", "xhtml" ]
