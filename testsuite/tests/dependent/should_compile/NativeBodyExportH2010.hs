{-# LANGUAGE Haskell2010 #-}
-- A Haskell2010 importer reduces pr, because the defining module exports
-- pr (..).
module NativeBodyExportH2010 where

import NativeBodyExportProv (prVec, onlyOne)

ok :: Int
ok = onlyOne prVec
