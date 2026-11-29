{-# LANGUAGE DependentTypes #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE ViewPatterns #-}
module NativeExistsPatSynSpineFail where

-- Draft proposal #473 rejects an existential type in the spine of a
-- pattern synonym type. See NativeExistsPatSynArg for an accepted argument.

type Hidden = exists a. Maybe a

pattern P :: exists a. Maybe a
pattern P = Nothing

pattern Q :: Int -> (exists a | Maybe a)
pattern Q n <- (const 0 -> n)

pattern R :: Hidden
pattern R = Nothing
