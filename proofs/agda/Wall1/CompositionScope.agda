{-# OPTIONS --safe --without-K #-}

module Wall1.CompositionScope where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)

private
  variable X Y Z Γ Δ Θ A B : Set

_×_ : Set → Set → Set
X × Y = Σ X (λ _ → Y)

cong : (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : {x y : X} → x ≡ y → y ≡ x
sym refl = refl

trans : {x y z : X} → x ≡ y → y ≡ z → x ≡ z
trans refl p = p

-- Public is a metatheoretic judgment, never a code in the object language.
-- Restricting this judgment can restrict the available families.
module Graph (Public : {Γ : Set} (P : Γ → Set) → ((g : Γ) → P g) → Set) where
  Safe : (Δ → Γ) → Set₁
  Safe {Δ} {Γ} σ = (P : Γ → Set) (b : (g : Γ) → P g) →
    Public P b → Public (λ d → P (σ d)) (λ d → b (σ d))

  identity : Safe (λ (g : Γ) → g)
  identity P b p = p

  compose : {σ : Δ → Γ} {τ : Θ → Δ} → Safe σ → Safe τ → Safe (λ t → σ (τ t))
  compose {σ = σ} p q P b h = q (λ d → P (σ d)) (λ d → b (σ d)) (p P b h)

  module At (A : Γ → Set) (a : (g : Γ) → A g) where
    E = Σ Γ A
    graph : Γ → E
    graph g = g , a g

    readback : Public {E} (λ e → A (fst e)) snd → Safe graph → Public A a
    readback v h = h _ snd v

    Π : (E → Set) → Γ → Set
    Π B g = (x : A g) → B (g , x)

    Application : Set₁
    Application = (B : E → Set) (k : (g : Γ) → Π B g) →
      Public (Π B) k → Public (λ g → B (graph g)) (λ g → k g (a g))

    -- These two directions use different structural promises.
    eliminate : ((B : E → Set) (k : (g : Γ) → Π B g) →
      Public (Π B) k → Public B (λ e → k (fst e) (snd e))) →
      Safe graph → Application
    eliminate expose h B k p = h B _ (expose B k p)

    specialize : ((B : E → Set) (b : (e : E) → B e) →
      Public B b → Public (Π B) (λ g x → b (g , x))) →
      Application → Safe graph
    specialize abstract-body h B b p = h B _ (abstract-body B b p)

-- Independent determination of an answer from one of a family of views.
-- Factorizations carry a total decoder, with no choice of representatives.
record Via {Γ X A : Set} (v : Γ → X) (t : Γ → A) : Set where
  constructor via
  field
    decode : X → A
    exact : (g : Γ) → decode (v g) ≡ t g
open Via

self : (v : Γ → X) → Via v v
self v = via (λ x → x) (λ _ → refl)

post : {v : Γ → X} {t : Γ → A} → Via v t → (k : A → B) → Via v (λ g → k (t g))
post d k = via (λ x → k (decode d x)) (λ g → cong k (exact d g))

pull : {v : Γ → X} {t : Γ → A} → Via v t → (σ : Δ → Γ) →
       Via (λ d → v (σ d)) (λ d → t (σ d))
pull d σ = via (decode d) (λ x → exact d (σ x))

factor : {u : Γ → X} {v : Γ → Y} {w : Γ → Z} → Via u v → Via v w → Via u w
factor d e = via (λ x → decode e (decode d x))
  (λ g → trans (cong (decode e) (exact d g)) (exact e g))

apply-eq : {f k : A → B} {a b : A} → f ≡ k → a ≡ b → f a ≡ k b
apply-eq refl refl = refl

same : {v : Γ → X} {f : Γ → A → B} {a : Γ → A} → Via v f → Via v a →
       Via v (λ g → f g (a g))
same p q = via (λ x → decode p x (decode q x)) (λ g → apply-eq (exact p g) (exact q g))

-- Application for plain (nondependent) families of functions.
Answers : Set → Set₁
Answers Γ = {A : Set} → (Γ → A) → Set

Closed : Answers Γ → Set₁
Closed {Γ} P = ∀ {A B : Set} {f : Γ → A → B} {a : Γ → A} →
  P f → P a → P (λ g → f g (a g))

module Views {Γ I : Set} (V : I → Set) (read : (i : I) → Γ → V i) where
  Public : Answers Γ
  Public t = Σ I (λ i → Via (read i) t)

  Directed : Set
  Directed = (i j : I) → Σ I (λ k → Via (read k) (read i) × Via (read k) (read j))

  sufficient : Directed → Closed Public
  sufficient upper (i , p) (j , q) with upper i j
  ... | k , d , e = k , same (factor d p) (factor e q)

  pair-client : (i j : I) → Γ → V i → V i × V j
  pair-client i j g x = x , read j g

  client : (i j : I) → Public (pair-client i j)
  client i j = j , via (λ y x → x , y) (λ _ → refl)

  necessary : Closed Public → Directed
  necessary use i j with use {f = pair-client i j} {a = read i} (client i j) (i , self (read i))
  ... | k , d = k , post d fst , post d snd

  -- No global join, infinite inspections or decision procedure assumed.
  data Bundle : Set where
    single : I → Bundle
    joint : Bundle → Bundle → Bundle

  Value : Bundle → Set
  Value (single i) = V i
  Value (joint p q) = Value p × Value q

  observe : (p : Bundle) → Γ → Value p
  observe (single i) = read i
  observe (joint p q) g = observe p g , observe q g

  Finite : Answers Γ
  Finite t = Σ Bundle (λ b → Via (observe b) t)

  embed : {t : Γ → A} → Public t → Finite t
  embed (i , d) = single i , d

  closed : Closed Finite
  closed (p , f) (q , a) = joint p q ,
    same (factor (via fst (λ _ → refl)) f) (factor (via snd (λ _ → refl)) a)

  module Minimal (P : Answers Γ) (incl : ∀ {A} {t : Γ → A} → Public t → P t)
                 (use : Closed P) where
    -- Even arbitrary postprocessing follows because old views already
    -- supply constant functions. A bundle always has a leaf.
    leaf : Bundle → I
    leaf (single i) = i
    leaf (joint p q) = leaf p

    process : ∀ {A B} (p : Bundle) {t : Γ → A} → P t → (f : A → B) → P (λ g → f (t g))
    process p {t} d f = use {f = λ _ → f} {a = t}
      (incl (leaf p , via (λ _ → f) (λ _ → refl))) d

    admitted : (p : Bundle) → P (observe p)
    admitted (single i) = incl (i , self (read i))
    admitted (joint p q) = use {f = λ g y → observe p g , y} {a = observe q}
      (process p (admitted p) (λ x y → x , y)) (admitted q)

    -- Pointwise congruence is an explicit assumption on the extension.
    least : (∀ {A} {u v : Γ → A} → ((g : Γ) → u g ≡ v g) → P u → P v) →
            {t : Γ → A} → Finite t → P t
    least eq (p , d) = eq (exact d) (process p (admitted p) (decode d))

  agree : {x y : Γ} → ((i : I) → read i x ≡ read i y) → (p : Bundle) → observe p x ≡ observe p y
  agree h (single i) = h i
  agree h (joint p q) rewrite agree h p | agree h q = refl

  no-separation : {x y : Γ} → ((i : I) → read i x ≡ read i y) →
    {t : Γ → A} → Finite t → t x ≡ t y
  no-separation {x = x} {y} h (p , d) =
    trans (sym (exact d x)) (trans (cong (decode d) (agree h p)) (exact d y))

data Empty : Set where

disagree : false ≡ true → Empty
disagree ()

module Split where
  Rows = Bool × Bool
  bit : Bool → Set
  bit _ = Bool
  read : (i : Bool) → Rows → bit i
  read false = fst
  read true = snd
  open Views bit read

  flip : Bool → Bool → Bool
  flip false b = b
  flip true false = true
  flip true true = false

  a : Rows → Bool
  a = fst

  k : Rows → Bool → Bool
  k g = flip (snd g)

  argument : Public a
  argument = false , self a

  client-ok : Public k
  client-ok = true , post (self snd) flip

  fails : Public (λ g → k g (a g)) → Empty
  fails (false , d) = disagree (trans (sym (exact d (false , false))) (exact d (false , true)))
  fails (true , d)  = disagree (trans (sym (exact d (false , false))) (exact d (true , false)))

  refused : Closed Public → Empty
  refused use = fails (use {f = k} {a = a} client-ok argument)

  repaired : Finite (λ g → k g (a g))
  repaired = closed {f = k} {a = a} (embed client-ok) (embed argument)
