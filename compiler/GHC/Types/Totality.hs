{-# LANGUAGE LambdaCase #-}

-- | The totality verdicts that a module records for its bindings, so that
-- importing modules can use them.
-- See Note [Totality verdicts in interfaces] in GHC.Tc.Gen.Totality.
module GHC.Types.Totality
  ( TotalityInfo (..)
  , TotalityVerdict (..)
  , ReasonKind (..)
  ) where

import GHC.Prelude

import GHC.Types.Name (Name)
import GHC.Utils.Binary
import GHC.Utils.Outputable

import Control.DeepSeq (NFData (..))

-- | The recorded totality of one binding.
data TotalityInfo
  = TotalityUnchecked
    -- ^ The module did not record a verdict
  | TotalityFun !TotalityVerdict
    -- ^ A function, a value or a record selector
  | TotalityDFun ![TotalityVerdict]
    -- ^ A dictionary function: one verdict for each field of the dictionary,
    -- the superclasses and then the methods
  | TotalityDefault !TotalityVerdict !(Maybe [Int])
    -- ^ A default method: its verdict, and the methods that it selects from
    -- its dictionary ('Nothing' when the dictionary escapes)
  deriving Eq

-- | Whether a binding is total, and if not, why.
data TotalityVerdict
  = VerdictTotal
  | VerdictNotTotal !ReasonKind !(Maybe Name)
    -- ^ The kind of the reason, and the function or TyCon that it names
  deriving Eq

-- | The kinds of reason why a binding is not total.
data ReasonKind
  = ReasonMissingCases
  | ReasonPartialSelector
  | ReasonCallsBottom
  | ReasonDeferredTypeError
  | ReasonMissingRecordField
  | ReasonNonPositiveType
  | ReasonEscapingRecursion
  | ReasonNoDecrease
  | ReasonTooManyGraphs
  | ReasonRuleHead
  | ReasonCallsNotTotal
  | ReasonCallsUnchecked
  | ReasonInstance
  | ReasonForeignCall
  | ReasonUnsafe
  | ReasonLargeElim
  | ReasonUnsupported
  | ReasonSourceImport
  | ReasonAssertedTermination
  deriving (Eq, Enum, Bounded)

instance Outputable TotalityInfo where
  ppr TotalityUnchecked       = text "unchecked"
  ppr (TotalityFun v)         = ppr v
  ppr (TotalityDFun vs)       = text "dfun" <+> brackets (pprWithCommas ppr vs)
  ppr (TotalityDefault v sel) = text "default" <+> ppr v <+> maybe (text "escapes") ppr sel

instance Outputable TotalityVerdict where
  ppr VerdictTotal               = text "total"
  ppr (VerdictNotTotal k culprit) = text "unknown" <+> parens (ppr k <> maybe empty ((space <>) . ppr) culprit)

instance Outputable ReasonKind where
  ppr k = text $ case k of
    ReasonMissingCases       -> "missing-cases"
    ReasonPartialSelector    -> "partial-selector"
    ReasonCallsBottom        -> "calls-bottom"
    ReasonDeferredTypeError  -> "deferred-type-error"
    ReasonMissingRecordField -> "missing-record-field"
    ReasonNonPositiveType    -> "non-positive-type"
    ReasonEscapingRecursion  -> "escaping-recursion"
    ReasonNoDecrease         -> "no-decrease"
    ReasonTooManyGraphs      -> "too-many-graphs"
    ReasonRuleHead           -> "rule-head"
    ReasonCallsNotTotal      -> "calls-not-total"
    ReasonCallsUnchecked     -> "calls-unchecked"
    ReasonInstance           -> "instance"
    ReasonForeignCall        -> "foreign-call"
    ReasonUnsafe             -> "unsafe"
    ReasonLargeElim          -> "large-elimination"
    ReasonUnsupported        -> "unsupported"
    ReasonSourceImport       -> "source-import"
    ReasonAssertedTermination -> "asserted-termination"

instance NFData TotalityInfo where
  rnf TotalityUnchecked       = ()
  rnf (TotalityFun v)         = rnf v
  rnf (TotalityDFun vs)       = rnf vs
  rnf (TotalityDefault v sel) = rnf v `seq` rnf sel

instance NFData TotalityVerdict where
  rnf VerdictTotal              = ()
  rnf (VerdictNotTotal k culprit) = k `seq` rnf culprit

instance Binary TotalityInfo where
  put_ bh TotalityUnchecked       = putByte bh 0
  put_ bh (TotalityFun v)         = putByte bh 1 >> put_ bh v
  put_ bh (TotalityDFun vs)       = putByte bh 2 >> put_ bh vs
  put_ bh (TotalityDefault v sel) = putByte bh 3 >> put_ bh v >> put_ bh sel
  get bh = getByte bh >>= \case
    0 -> pure TotalityUnchecked
    1 -> TotalityFun <$> get bh
    2 -> TotalityDFun <$> get bh
    _ -> TotalityDefault <$> get bh <*> get bh

instance Binary TotalityVerdict where
  put_ bh VerdictTotal              = putByte bh 0
  put_ bh (VerdictNotTotal k culprit) = putByte bh 1 >> put_ bh k >> put_ bh culprit
  get bh = getByte bh >>= \case
    0 -> pure VerdictTotal
    _ -> VerdictNotTotal <$> get bh <*> get bh

instance Binary ReasonKind where
  put_ bh k = putByte bh (fromIntegral (fromEnum k))
  get bh = toEnum . fromIntegral <$> getByte bh
