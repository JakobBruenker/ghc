{-# LANGUAGE DependentTypes #-}

-- A client of a module with a newtype retained field could not load its
-- interface. The field is now rejected in the defining module.
module NativeNewtypeRetainedFieldIface where

import NativeNewtypeRetainedFieldIfaceProv (Box (..), mk)

used :: Bool
used = case mk of MkBox _ _ -> True
