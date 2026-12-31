

module FunctorProperties where


-- open import Function.Base using (id; _∘_)
-- open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)

-- 1. Propositional Equality (equivalent to Idris's `=`)
infix 4 _≡_
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

-- Helper to rewrite goals using an equality proof (equivalent to Idris's `rewrite`)
cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x y : A} {u v : B} → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

-- 2. Basic Functions (id and function composition)
id : ∀ {A : Set} → A → A
id x = x

infixr 9 _∘_
_∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)

-- 3. The Binary Tree Datatype
data Tree (A : Set) : Set where
  leaf : A → Tree A
  node : Tree A → Tree A → Tree A

-- 4. Functor Map
map : ∀ {A B : Set} → (A → B) → Tree A → Tree B
map f (leaf x)   = leaf (f x)
map f (node l r) = node (map f l) (map f r)

-- 5. Identity Law Proof
mapId : ∀ {A : Set} (t : Tree A) → map id t ≡ t
mapId (leaf x) = refl
mapId (node t t₁) = cong₂ node (mapId t) (mapId t₁) 

-- 6. Composition Law Proof
mapCompose : ∀ {A B C : Set} (f : B → C) (g : A → B) (t : Tree A) →
             map (f ∘ g) t ≡ map f (map g t)
mapCompose f g (leaf x) = refl
mapCompose f g (node t t₁) = cong₂ node (mapCompose f g t) (mapCompose f g t₁)


-- 7.  Bundle Functor record 
record Functor (F : Set → Set) : Set₁ where
  field
    fmap       : ∀ {A B : Set} → (A → B) → F A → F B
    fmapId     : ∀ {A : Set} (x : F A) → fmap id x ≡ x
    fmapCompose : ∀ {A B C : Set} (f : B → C) (g : A → B) (x : F A) →
                  fmap (f ∘ g) x ≡ fmap f (fmap g x)

-- 8 . Lets build a value of type Functor Tree
treeFunctor : Functor Tree
treeFunctor = record { fmap = map ; fmapId = mapId ; fmapCompose = mapCompose }

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

{-# BUILTIN NATURAL ℕ #-}

-- 9 . backslash b N  for blackboard N to mean natural numbers
myTree : Tree ℕ
myTree = node (leaf 1) (leaf 2)

test : map suc (node (leaf 1)(leaf 2)) ≡ node (leaf 2)(leaf 3)
test  = refl 

test2 : ∀ {a b : ℕ} → Functor.fmap treeFunctor suc (node (leaf a)(leaf b)) ≡ node (leaf (suc a))(leaf (suc b))
test2  = refl


treeFmap : {A B : Set} → (A → B) → Tree A → Tree B
treeFmap = Functor.fmap treeFunctor 

test2b : ∀ {a b : ℕ} → treeFmap suc (node (leaf a)(leaf b)) ≡ node (leaf (suc a))(leaf (suc b))
test2b  = refl


-- 10. now lets try to define a bad functor map 
badMap : ∀ {A B : Set} → (A → B) → Tree A → Tree B
badMap f (leaf x)   = leaf (f x)
badMap f (node l r) = node (badMap f r) (badMap f l) -- Bug: swapped r and l!

-- some machinery to enable me to discover a contradiction exists
-- Empty type (False)
data ⊥ : Set where

-- Negation shorthand: ¬ P means "P implies False"
-- ¬_ : Set → Set
-- ¬ P = P → ⊥

open import Agda.Primitive using (Level; lzero)
¬_ : ∀ {ℓ : Level} → Set ℓ → Set ℓ
¬ P = P → ⊥

-- 11 . now lets try to prove functor identity law for badMap
-- continuously C-c C-l  load file which runs agda prover support
-- {t} case split 
-- C-c C-a agda2-mimer-maybe-all  solver find refl
-- {cong₂ node ? ? } refine goal

-- cannot prove this ever - since its false and proof system is sound? we hope?
-- badMapId : ∀ {A : Set} (t : Tree A) → badMap id t ≡ t
-- badMapId (leaf x) = refl
-- badMapId (node t t₁) = cong₂ node {!!} {!!}

-- Disproof: badMapId cannot hold for all A and all t
badMapNotId : ¬ (∀ {A : Set} (t : Tree A) → badMap id t ≡ t)
badMapNotId h with h (node (leaf 1) (leaf 2))
... | ()


-- alos equivalent of what is above - the negation of statement badMap id t = = = t 
-- proved badMap id t = = = t leads to absurdity
-- { }
-- Refine with badMapNotId
contraBadMapNotId : (∀ {A : Set} (t : Tree A) → badMap id t ≡ t) → ⊥
contraBadMapNotId = badMapNotId


