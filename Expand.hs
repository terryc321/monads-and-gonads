

-- Expand.hs (run with: runghc Expand.hs doc.lhs > README.md)
import System.Environment (getArgs)
import System.Process (readProcess)
import Data.List (isPrefixOf)

main :: IO ()
main = do
  [file] <- getArgs
  content <- readFile file
  out <- expand file content
  putStr out

expand :: FilePath -> String -> IO String
expand _ [] = return []
expand file s
  | "{{" `isPrefixOf` s = do
      let (expr, rest) = break (== '}') (drop 2 s)
      val <- readProcess "ghc" ["-v0", "-e", expr, file] ""
      more <- expand file (drop 2 rest)
      return (init val ++ more) -- init strips trailing newline
  | otherwise = (head s :) <$> expand file (tail s)


