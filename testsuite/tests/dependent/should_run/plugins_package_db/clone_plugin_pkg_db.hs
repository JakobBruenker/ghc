-- Clone the global package database. If the compiler is a worker wrapper
-- with its own ghc library, the ghc entry in the copy also uses the
-- modules and the library of that wrapper.
module Main (main) where

import Control.Monad (forM_)
import Data.List (isPrefixOf, isSuffixOf)
import System.Directory
import System.Environment (getArgs)
import System.FilePath (takeDirectory, (</>))
import System.Process (readProcess)

-- | Replace the first occurrence of a substring, or every occurrence.
replace :: Bool -> String -> String -> String -> String
replace once old new = go
  where
    go [] = []
    go s@(c : cs)
      | old `isPrefixOf` s = new ++ (if once then id else go) (drop (length old) s)
      | otherwise = c : go cs

main :: IO ()
main = do
  [ghcBin, libdir, ghcPkg, pkgDb] <- getArgs
  compDir <- takeDirectory <$> canonicalizePath ghcBin
  createDirectoryIfMissing True pkgDb
  libdirAbs <- canonicalizePath libdir
  hasModules <- doesDirectoryExist (compDir </> "modules")
  hasPackage <- doesDirectoryExist (compDir </> "package")
  confs <- filter (".conf" `isSuffixOf`) <$> listDirectory (libdirAbs </> "package.conf.d")
  forM_ confs $ \bname -> do
    txt <- replace False "${pkgroot}" libdirAbs <$> readFile (libdirAbs </> "package.conf.d" </> bname)
    let txt'
          | hasModules && hasPackage && "ghc-10." `isPrefixOf` bname =
              replace True "dynamic-library-dirs:" ("dynamic-library-dirs: \"" ++ compDir ++ "/package\" ")
                . replace True "library-dirs:" ("library-dirs:\n    \"" ++ compDir ++ "/package\"")
                . replace True "import-dirs:" ("import-dirs:\n    \"" ++ compDir ++ "/modules\"")
                $ txt
          | otherwise = txt
    writeFile (pkgDb </> bname) txt'
  _ <- readProcess ghcPkg ["--package-db", pkgDb, "recache"] ""
  pure ()
