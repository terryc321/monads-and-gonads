
# Monads and Gonads

Aims to be a complete introduction to monads from first principles so we see how the whole lot works.
We do not intend to memorise anything so hopefully this document serves as a good introduction to the topic.
We will be using haskell extensively as its the most natural scenario where one might want to employ monads.

Material using to learn monads is from 'Haskell Programming from First Principles (Christopher Allen, Julie Moronuki)'.

# Functors

Here is our tree datatype .

```
data Tree a = 
   Leaf a 
   | Node (Tree a) (Tree a)
   
instance Eq a => Eq (Tree a) where
  Leaf x   == Leaf y   = x == y
  Node l r == Node u v = l == u && r == v
  _        == _        = False
  
instance Show a => Show (Tree a) where
  show (Leaf x)   = "Leaf " ++ show x
  show (Node l r) = "Node (" ++ show l ++ ") (" ++ show r ++ ")"
  
instance Functor Tree where
  fmap f (Leaf x) = Leaf (f x)
  fmap f (Node l r) = Node (fmap f l) (fmap f r)
```

We must be absolutely sure the Functor definition provided for the datatype satisfies the Functor conditions, it does not create a copies of any part of the tree.

functor has to satisfy two rules 

```
-- Law 1: Identity
fmap id x == id x

-- Law 2: Composition
fmap (f . g) x == (fmap f . fmap g) x
```

for our tree datatype this consists of proving both laws , they are independent of each other.

```
data Tree a = Leaf a
              | Node (Tree a) (Tree a)

Functor Tree where
    map f (Leaf x)   = Leaf (f x)
    map f (Node l r) = Node (map f l) (map f r)

-- make the t explicit because we are going to destructure t 
-- mapId : {a : Type} -> (t : Tree a) -> map id t = t

-- proof for Law 1 : Identity law of functors
mapId : (t : Tree a) -> map Prelude.Basics.id t = t
mapId (Leaf x) = Refl
mapId (Node x y) = rewrite mapId x in 
                   rewrite mapId y in Refl

-- proof for Law 2 : Composition law of functors
mapCompose : (f : b -> c) ->
             (g : a -> b) ->
             (t : Tree a) ->
             map (f . g) t = map f (map g t)

mapCompose f g (Leaf x) = Refl

mapCompose f g (Node x y) = rewrite mapCompose f g x in 
                            rewrite mapCompose f g y in 
                            Refl
```


# Pragmas

Haskell language can be completely altered using Pragmas, these are extremely helpful in 

Pragmas come before module Main(main) where clause 

## Multiline strings *broken*

Since:  9.12.1

```
LANGUAGE MultilineStrings 
unfortunately we cannot have nice things , ghc 9.10.3 does not support multilineStrings !
choice lose haskell language server OR have multiline strings ?!?? REALLY??

{-# LANGUAGE MultilineStrings #-}
module Main (main) where
import Data.Text (Text)
mystring :: Text = """
this is a multiline string
second line 
third line
last line (fourth line)"""
```


## OverloadedStrings 

```
ghci > :set -XOverloadedStrings

or in code at VERY TOP of file

{-# LANGUAGE OverloadedStrings #-}
module Main (main) where
import Data.Text (Text)
mystring :: Text = "hello"

ghci> :t mystring
mystring :: Text

```


# Types

Some interaction with ghci repl prompt , we can ask what is the type of a thing

```
> :t 3
3 :: Num a => a

says 3 is a number , it selects most general type of number , in this case the Num type class

-- fixnum int
:t (3 :: Int)
> Int

-- some floating point values
:t (3 :: Float)
> Float

:t (3 :: Double)
> Double

-- a big integer
:t (3 :: Integer)
> Integer

-- we cannot mix types freely , no numeric tower ?!??
λ> let mixed = (3 : Int) * (99 : Integer)

<interactive>:46:18-20: error: [GHC-01928]
    • Illegal term-level use of the type constructor ‘Int’
    • imported from ‘Prelude’ at src/MyLib.hs:1:8-12
      (and originally defined in ‘ghc-prim-0.12.0:GHC.Types’)
    • In the second argument of ‘(:)’, namely ‘Int’
      In the first argument of ‘(*)’, namely ‘(3 : Int)’
      In the expression: (3 : Int) * (99 : Integer)

-- a string , a highly inefficient linked list of characters
:t "hello"
> String

:t 'a'
> Char

String is [Char] a linked list of Char type
What people use instead in practice
    Data.Text: UTF-16/UTF-8-backed text (modern text uses UTF-8 internally) designed for human text, Unicode, and slicing/streaming.
    Data.ByteString: Packed raw bytes (Word8 arrays) for binary protocols, wire formats, or ASCII-heavy I/O where you don't want Unicode decoding overhead.

```

## fromInteger

```
fromInteger :: Num a => Integer -> a
  	-- Identifier defined in ‘ghc-internal-9.1003.0:GHC.Internal.Num’
-- | Conversion from an 'Integer'.
-- An integer literal represents the application of the function
-- 'fromInteger' to the appropriate value of type 'Integer',
-- so such literals have type @('Num' a) => a@.
```

# Type classes 


## Eq typeclass

we can define how our datatype behaves on Eq test , are they equal to each other ?

```
data DayOfWeek =
    Mon | Tue | Weds | Thu | Fri | Sat | Sun

is monday the same as monday ? haskell uses `==` to mean same as.

λ> Mon == Mon
<interactive>:32:5-6: error: [GHC-39999]
    • No instance for ‘Eq DayOfWeek’ arising from a use of ‘==’
    • In the expression: Mon == Mon
      In an equation for ‘it’: it = Mon == Mon

λ> :t (==)
(==) :: Eq a => a -> a -> Bool

we can see that haskell does not know about comparing DayOfWeek , lets give it an instance of 
Eq for DayOfWeek

Lets now define equality 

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

Mon == Mon
True

Mon == Tue
False

```

compared to fsharp

```
type Day = Mon | Tue | Wed | Thur | Fri | Sat | Sun 

Mon = Mon 

Mon = Tue 

```

## Functor typeclass

```
λ> :doc Functor
Functor :: (* -> *) -> Constraint
  	-- Class defined in ‘ghc-internal-9.1003.0:GHC.Internal.Base’
{-| A type @f@ is a Functor if it provides a function @fmap@ which, given any types @a@ and @b@
lets you apply any function from @(a -> b)@ to turn an @f a@ into an @f b@, preserving the
structure of @f@. Furthermore @f@ needs to adhere to the following:

[Identity]    @'fmap' 'id' == 'id'@
[Composition] @'fmap' (f . g) == 'fmap' f . 'fmap' g@

Note, that the second law follows from the free theorem of the type 'fmap' and
the first law, so you need only check that the former condition holds.
See these articles by <https://www.schoolofhaskell.com/user/edwardk/snippets/fmap School of Haskell> or
<https://github.com/quchen/articles/blob/master/second_functor_law.md David Luposchainsky>
for an explanation.
-}

page 963 chapter 16 functors

fmap (+1) (Just 5)                                      => Just 6
fmap (++ "Esq") ("alpha","charlie")                     => ("alpha","charlieEsq")
                                     fmap (/ 10) (4, 5) => (4,0.5)

:set -XTypeApplications

:type fmap @Maybe

:type fmap @(Either _)

($) is specialised case of function such 

($) :: (a -> b) -> a -> b
  	-- Identifier defined in ‘ghc-internal-9.1003.0:GHC.Internal.Base’
{-| @'($)'@ is the __function application__ operator.

Applying @'($)'@ to a function @f@ and an argument @x@ gives the same result as applying @f@ to @x@ directly. The definition is akin to this:

@
($) :: (a -> b) -> a -> b
($) f x = f x
@

This is @'id'@ specialized from @a -> a@ to @(a -> b) -> (a -> b)@ which by the associativity of @(->)@
is the same as @(a -> b) -> a -> b@.

On the face of it, this may appear pointless! But it's actually one of the most useful and important operators in Haskell.

The order of operations is very different between @($)@ and normal function application. Normal function application has precedence 10 - higher than any operator - and associates to the left. So these two definitions are equivalent:

@
expr = min 5 1 + 5
expr = ((min 5) 1) + 5
@

@($)@ has precedence 0 (the lowest) and associates to the right, so these are equivalent:

@
expr = min 5 $ 1 + 5
expr = (min 5) (1 + 5)
@

==== __Examples__

A common use cases of @($)@ is to avoid parentheses in complex expressions.

For example, instead of using nested parentheses in the following
 Haskell function:

@
-- | Sum numbers in a string: strSum "100  5 -7" == 98
strSum :: 'String' -> 'Int'
strSum s = 'sum' ('GHC.Internal.Data.Maybe.mapMaybe' 'GHC.Internal.Text.Read.readMaybe' ('words' s))
@

we can deploy the function application operator:

@
-- | Sum numbers in a string: strSum "100  5 -7" == 98
strSum :: 'String' -> 'Int'
strSum s = 'sum' '$' 'GHC.Internal.Data.Maybe.mapMaybe' 'GHC.Internal.Text.Read.readMaybe' '$' 'words' s
@

@($)@ is also used as a section (a partially applied operator), in order to indicate that we wish to apply some yet-unspecified function to a given value. For example, to apply the argument @5@ to a list of functions:

@
applyFive :: [Int]
applyFive = map ($ 5) [(+1), (2^)]
>>> [6, 32]
@

==== __Technical Remark (Representation Polymorphism)__

@($)@ is fully representation-polymorphic. This allows it to also be used with arguments of unlifted and even unboxed kinds, such as unboxed integers:

@
fastMod :: Int -> Int -> Int
fastMod (I# x) (I# m) = I# $ remInt# x m
@
-}




```


## Num typeclass

```
> :doc Num
Num :: * -> Constraint
  	-- Class defined in ‘ghc-internal-9.1003.0:GHC.Internal.Num’
-- | Basic numeric class.
--
-- The Haskell Report defines no laws for 'Num'. However, @('+')@ and @('*')@ are
-- customarily expected to define a ring and have the following properties:
--
-- [__Associativity of @('+')@__]: @(x + y) + z@ = @x + (y + z)@
-- [__Commutativity of @('+')@__]: @x + y@ = @y + x@
-- [__@'fromInteger' 0@ is the additive identity__]: @x + fromInteger 0@ = @x@
-- [__'negate' gives the additive inverse__]: @x + negate x@ = @fromInteger 0@
-- [__Associativity of @('*')@__]: @(x * y) * z@ = @x * (y * z)@
-- [__@'fromInteger' 1@ is the multiplicative identity__]:
-- @x * fromInteger 1@ = @x@ and @fromInteger 1 * x@ = @x@
-- [__Distributivity of @('*')@ with respect to @('+')@__]:
-- @a * (b + c)@ = @(a * b) + (a * c)@ and @(b + c) * a@ = @(b * a) + (c * a)@
-- [__Coherence with 'toInteger'__]: if the type also implements 'GHC.Real.Integral', then
-- 'fromInteger' is a left inverse for 'GHC.Internal.Real.toInteger', i.e. @fromInteger (toInteger i) == i@
--
-- Note that it /isn't/ customarily expected that a type instance of both 'Num'
-- and 'Ord' implement an ordered ring. Indeed, in @base@ only 'Integer' and
-- 'Data.Ratio.Rational' do.
```

## Ord typeclass 

```
> :doc Ord
Ord :: * -> Constraint
  	-- Class defined in ‘ghc-prim-0.12.0:GHC.Classes’
-- | The 'Ord' class is used for totally ordered datatypes.
--
-- Instances of 'Ord' can be derived for any user-defined datatype whose
-- constituent types are in 'Ord'. The declared order of the constructors in
-- the data declaration determines the ordering in derived 'Ord' instances. The
-- 'Ordering' datatype allows a single comparison to determine the precise
-- ordering of two objects.
--
-- 'Ord', as defined by the Haskell report, implements a total order and has the
-- following properties:
--
-- [__Comparability__]: @x <= y || y <= x@ = 'True'
-- [__Transitivity__]: if @x <= y && y <= z@ = 'True', then @x <= z@ = 'True'
-- [__Reflexivity__]: @x <= x@ = 'True'
-- [__Antisymmetry__]: if @x <= y && y <= x@ = 'True', then @x == y@ = 'True'
--
-- The following operator interactions are expected to hold:
--
-- 1. @x >= y@ = @y <= x@
-- 2. @x < y@ = @x <= y && x /= y@
-- 3. @x > y@ = @y < x@
-- 4. @x < y@ = @compare x y == LT@
-- 5. @x > y@ = @compare x y == GT@
-- 6. @x == y@ = @compare x y == EQ@
-- 7. @min x y == if x <= y then x else y@ = 'True'
-- 8. @max x y == if x >= y then x else y@ = 'True'
--
-- Note that (7.) and (8.) do /not/ require 'min' and 'max' to return either of
-- their arguments. The result is merely required to /equal/ one of the
-- arguments in terms of '(==)'.
--
-- Minimal complete definition: either 'compare' or '<='.
-- Using 'compare' can be more efficient for complex types.
--

```

# Appendix 

# Tooling Setup 

Lets just get this done and dusted once and for all , so we can make good progress with an editor that has full support for what we need to do in haskell.

## ghcup 

```
sudo pacman -S ghcup
```

choose a version of ghc compiler that is compatible with the hls haskell language server this means everything works out the box and an emacs config should have no problems.

```
cabal 3.16.1.0
ghc 9.10.3
ghcup 0.2.7.1
hdb 0.15.0.0
hls 2.14.0.0
mhs 0.18.2.0
stack 3.11.1
```

## bashrc 

this adds ghcup binary path for user to PATH so system can find the binaries
```
~/.bashrc 

# add ghcup binaries for haskell and language server setup
if [[ ":$PATH:" != *":~/.ghcup/bin:"* ]]; then
    export PATH="~/.ghcup/bin:$PATH"
fi
```

lets check compatibility haskell language server and the ghc compiler versions match up , 
which given we used ghcup tui tool it should be good to go

```
> haskell-language-server-wrapper --version
haskell-language-server version: 2.14.0.0 (GHC: 9.10.3) (PATH: /home/terry/.ghcup/hls/2.14.0.0/lib/haskell-language-server-2.14.0.0/bin/haskell-language-server-wrapper)

> ghc --version
The Glorious Glasgow Haskell Compilation System, version 9.10.3
```

## emacs config

```
;; Ensure Emacs sees ~/.ghcup/bin (adjust if you manage PATH via exec-path-from-shell)
(let ((ghcup-bin (expand-file-name "~/.ghcup/bin")))
  (when (file-directory-p ghcup-bin)
    (add-to-list 'exec-path ghcup-bin)
    (setenv "PATH" (concat ghcup-bin path-separator (getenv "PATH")))))

;; Core Haskell major mode + interactive GHCi REPL
(use-package haskell-mode
  :ensure t
  :mode (("\\.hs\\'"  . haskell-mode)
         ("\\.lhs\\'" . literate-haskell-mode)
         ("\\.cabal\\'" . haskell-cabal-mode))
  :hook ((haskell-mode . interactive-haskell-mode)
         (haskell-mode . haskell-indentation-mode))
  :bind (:map haskell-mode-map
              ("C-c C-l" . haskell-process-load-file)
              ("C-c C-z" . haskell-interactive-switch)
              ("C-c C-t" . haskell-process-do-type)
              ("C-c C-i" . haskell-process-do-info)
              ("C-c C-c" . haskell-process-cabal-build))
  :config
  (setq haskell-process-type 'auto
        haskell-process-suggest-remove-import-lines t
        haskell-process-auto-import-loaded-modules t
        haskell-process-log t))

;; Built-in LSP client (Emacs 29+) wired to haskell-language-server
(use-package eglot
  :ensure nil ; built-in on Emacs 29+
  :hook (haskell-mode . eglot-ensure)
  :config
  (add-to-list 'eglot-server-programs
               '(haskell-mode . ("haskell-language-server-wrapper" "--lsp")))
  ;; Optional: keep HLS formatting predictable (or use ormolu/fourmolu)
  (setq-default eglot-workspace-configuration
                '(:haskell (:formattingProvider "ormolu"))))

;; Inline diagnostics via built-in Flymake (pairs automatically with Eglot)
(use-package flymake
  :ensure nil
  :bind (:map flymake-mode-map
              ("M-n" . flymake-goto-next-error)
              ("M-p" . flymake-goto-prev-error)))
```

## Cabal

We will choose cabal as the package manager, the other main option is Stack which is more curated, but not hit library incompatibility as yet.

### Starting a project

```
> mkdir your-project-directory

> cd your-project-directory

> cabal init --interactive

```

### chap05-types.cabal config

Here is an example of all the default configs 

```
cabal-version:      3.0
-- The cabal-version field refers to the version of the .cabal specification,
-- and can be different from the cabal-install (the tool) version and the
-- Cabal (the library) version you are using. As such, the Cabal (the library)
-- version used must be equal or greater than the version stated in this field.
-- Starting from the specification version 2.2, the cabal-version field must be
-- the first thing in the cabal file.

-- Initial package description 'chap05-types' generated by
-- 'cabal init'. For further documentation, see:
--   http://haskell.org/cabal/users-guide/
--
-- The name of the package.
name:               chap05-types

-- The package version.
-- See the Haskell package versioning policy (PVP) for standards
-- guiding when and how versions should be incremented.
-- https://pvp.haskell.org
-- PVP summary:     +-+------- breaking API changes
--                  | | +----- non-breaking API additions
--                  | | | +--- code changes with no API change
version:            0.1.0.0

-- A short (one-line) description of the package.
-- synopsis:

-- A longer description of the package.
-- description:

-- The license under which the package is released.
license:            BSD-3-Clause

-- The file containing the license text.
license-file:       LICENSE

-- The package author(s).
author:             terry cadd

-- An email address to which users can send suggestions, bug reports, and patches.
maintainer:         terry.cadd@gmail.com

-- A copyright notice.
-- copyright:
category:           Development
build-type:         Simple

-- Extra doc files to be distributed with the package, such as a CHANGELOG or a README.
extra-doc-files:
    CHANGELOG.md
    README.md

-- Extra source files to be distributed with the package, such as examples, or a tutorial module.
-- extra-source-files:

common extensions
    default-language: GHC2021

common ghc-options
    ghc-options: -Wall -Widentities

common rts-options
    ghc-options: -rtsopts -threaded "-with-rtsopts=-N"

library
    -- Common language extensions
    import:           extensions

    -- Common compiler warnings and optimisations
    import:           ghc-options

    -- Modules exported by the library.
    exposed-modules:  MyLib

    -- Modules included in this library but not exported.
    -- other-modules:

    -- LANGUAGE extensions used by modules in this package.
    -- other-extensions:

    -- Other library packages from which modules are imported.
    build-depends:    base ^>=4.20.2.0

    -- Directories containing source files.
    hs-source-dirs:   src

    -- Base language which the package is written in.
    default-language: GHC2021

executable chap05-types
    -- Common language extensions
    import:           extensions

    -- Common compiler warnings and optimisations
    import:           ghc-options

    -- Common RTS options
    import:           rts-options

    -- .hs or .lhs file containing the Main module.
    main-is:          Main.hs

    -- Modules included in this executable, other than Main.
    -- other-modules:

    -- LANGUAGE extensions used by modules in this package.
    -- other-extensions:

    -- Other library packages from which modules are imported.
    build-depends:
        base ^>=4.20.2.0,
        chap05-types

    -- Directories containing source files.
    hs-source-dirs:   app

    -- Base language which the package is written in.
    default-language: GHC2021

test-suite chap05-types-test
    -- Common language extensions
    import:           extensions

    -- Common compiler warnings and optimisations
    import:           ghc-options

    -- Common RTS options
    import:           rts-options

    -- Base language which the package is written in.
    default-language: GHC2021

    -- Modules included in this executable, other than Main.
    -- other-modules:

    -- LANGUAGE extensions used by modules in this package.
    -- other-extensions:

    -- The interface type and version of the test suite.
    type:             exitcode-stdio-1.0

    -- Directories containing source files.
    hs-source-dirs:   test

    -- The entrypoint to the test suite.
    main-is:          Main.hs

    -- Test dependencies.
    build-depends:
        base ^>=4.20.2.0,
        chap05-types

```


## Stack 

We will not use Stack package manager here.

## Git

### gitignore

gitignore file to prevent saving a previous binary build , it serves no purpose

```
.gitignore

# Cabal build artifacts and local state
dist-newstyle/
.ghc.environment.*
cabal.project.local*

# Emacs backup, auto-save, and lock files
*~
\#*\#
.\#*

# Compiled Haskell artifacts (if you ever run ghc directly)
*.o
*.hi
*.dyn_o
*.dyn_hi
```

## Literate haskell

### Expand.hs 

Since ghc -e can evaluate any expression in the context of a .lhs file, you can write a tiny standalone Haskell script that scans your document for a custom marker (like {{expr}}), runs ghc -e against your file, and writes out the expanded Markdown

In your doc.lhs file, you write normal Literate Haskell (> ...) alongside Markdown prose, and drop {{2 + 2}} or {{myFunc "test"}} wherever you want the evaluated result injected.


```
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
```


