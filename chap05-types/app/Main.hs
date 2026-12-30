{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import qualified MyLib (someFunc)

import Data.Text (Text)
mystring :: Text = "hello"

twice x = x * 2

-- not allowed to mix
-- mixed = (3 : Int) * (99 : Integer)

data DayOfWeek =
   Mon | Tue | Weds | Thu | Fri | Sat | Sun

-- careful with indentation or haskell will think redefining (==) equality operator itself
instance Eq DayOfWeek where
   (==) Mon Mon = True
   (==) Tue Tue = True
   (==) Weds Weds = True
   (==) Thu Thu = True
   (==) Fri Fri = True
   (==) Sat Sat = True
   (==) Sun Sun = True
   (==) _ _ = False





main :: IO ()
main = do
  putStrLn "Hello, Haskell!"
  MyLib.someFunc
