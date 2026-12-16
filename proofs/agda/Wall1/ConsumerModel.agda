{-# OPTIONS --safe --without-K #-}

-- A model of a specified subtheory. Contexts and types have an
-- underlying carrier with a split enumeration, and a predicate selecting
-- the designated values. Equality of substitutions and terms is pointwise
-- on underlying values. No equality of certificates is required.
module Wall1.ConsumerModel where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using (⊥)

data Tree : Set where
  tip : Tree
  fork : Tree → Tree → Tree

record Obj : Set₁ where
  constructor obj
  field
    El : Set
    Good : El → Set
    name : El → Tree
    read : Tree → El
    split : ∀ a → read (name a) ≡ a
open Obj

default : (A : Obj) → El A
default A = read A tip

-- A dependent sum. The decoder has to read the left component first.
Sum : (A : Obj) → (El A → Obj) → Obj
Sum A B = obj (Σ (El A) (λ a → El (B a)))
  (λ z → Σ (Good A (fst z)) (λ _ → Good (B (fst z)) (snd z)))
  (λ z → fork (name A (fst z)) (name (B (fst z)) (snd z))) decode round
  where
  decode : Tree → Σ (El A) (λ a → El (B a))
  decode tip = default A , default (B (default A))
  decode (fork s t) = read A s , read (B (read A s)) t

  round : ∀ z → decode (fork (name A (fst z)) (name (B (fst z)) (snd z))) ≡ z
  round (a , b) rewrite split A a | split (B a) b = refl

Top : Obj
Top = obj ⊤ (λ _ → ⊤) (λ _ → tip) (λ _ → tt) (λ _ → refl)

private variable Γ Δ Θ : Obj

record Map (Δ Γ : Obj) : Set where
  constructor map
  field
    run : El Δ → El Γ
    good : ∀ d → Good Δ d → Good Γ (run d)
open Map

identity : Map Γ Γ
identity = map (λ x → x) (λ _ h → h)

compose : Map Δ Γ → Map Θ Δ → Map Θ Γ
compose f g = map (λ t → run f (run g t)) (λ t h → good f _ (good g t h))

Ty : Obj → Set₁
Ty Γ = El Γ → Obj

record Tm (Γ : Obj) (A : Ty Γ) : Set where
  constructor term
  field
    val : (g : El Γ) → El (A g)
    valid : ∀ g → Good Γ g → Good (A g) (val g)
open Tm

pull : Map Δ Γ → Ty Γ → Ty Δ
pull f A d = A (run f d)

sub : {A : Ty Γ} → (f : Map Δ Γ) → Tm Γ A → Tm Δ (pull f A)
sub f a = term (λ d → val a (run f d)) (λ d h → valid a _ (good f d h))

composite : {A : Ty Γ} → (f : Map Δ Γ) (g : Map Θ Δ) (a : Tm Γ A) (t : El Θ) →
  val (sub g (sub f a)) t ≡ val (sub (compose f g) a) t
composite f g a t = refl

proj : (A : Ty Γ) → Map (Sum Γ A) Γ
proj A = map fst (λ _ h → fst h)

fresh : (A : Ty Γ) → Tm (Sum Γ A) (pull (proj {Γ} A) A)
fresh A = term snd (λ _ h → snd h)

extend : {A : Ty Γ} → (f : Map Δ Γ) → Tm Δ (pull f A) → Map Δ (Sum Γ A)
extend f a = map (λ d → run f d , val a d) (λ d h → good f d h , valid a d h)

unique-extension : {A : Ty Γ} → (h : Map Δ (Sum Γ A)) (d : El Δ) →
  run (extend {A = A} (compose (proj {Γ} A) h) (sub h (fresh {Γ} A))) d ≡ run h d
unique-extension h d = refl

-- Exactly one designated point. Open arguments also have an underlying
-- value at the other environment. The default there need not be good.
mark : Bool → Set
mark false = ⊤
mark true = ⊥

U : Obj
U = obj Bool mark encode decode cancel
  where
  encode : Bool → Tree
  encode false = fork tip tip
  encode true = tip
  decode : Tree → Bool
  decode tip = true
  decode (fork _ _) = false
  cancel : ∀ b → decode (encode b) ≡ b
  cancel false = refl
  cancel true = refl

closed-point : (x : Tm Top (λ _ → U)) → val x tt ≡ false
closed-point x with val x tt | valid x tt tt
... | false | _ = refl
... | true | ()

-- Unlike Sum, only the first coordinate must be designated. The fresh
-- variable is designated just at false. This is the full product along U.
Pair : Obj → Obj → Obj
Pair A B = obj (El S) (λ z → Good A (fst z)) (name S) (read S) (split S)
  where S = Sum A (λ _ → B)

Ext : Obj → Obj
Ext Γ = Sum Γ (λ _ → U)

Pi : Ty (Ext Γ) → Ty Γ
Pi P g = Pair (P (g , false)) (P (g , true))

lift : Map Δ Γ → Map (Ext Δ) (Ext Γ)
lift f = map (λ z → run f (fst z) , snd z)
             (λ z h → good f (fst z) (fst h) , snd h)

module Product {Γ : Obj} (P : Ty (Ext Γ)) where
  pack : Tm (Ext Γ) P → Tm Γ (Pi {Γ} P)
  pack a = term (λ g → val a (g , false) , val a (g , true))
                (λ g h → valid a (g , false) (h , tt))

  open-at : Tm Γ (Pi {Γ} P) → Tm (Ext Γ) P
  open-at s = term act ok
    where
    act : (z : El (Ext Γ)) → El (P z)
    act (g , false) = fst (val s g)
    act (g , true) = snd (val s g)
    ok : ∀ z → Good (Ext Γ) z → Good (P z) (act z)
    ok (g , false) h = valid s g (fst h)
    ok (g , true) (_ , ())

  beta : (a : Tm (Ext Γ) P) (z : El (Ext Γ)) →
    val (open-at (pack a)) z ≡ val a z
  beta a (g , false) = refl
  beta a (g , true) = refl

  eta : (s : Tm Γ (Pi {Γ} P)) (g : El Γ) → val (pack (open-at s)) g ≡ val s g
  eta s g = refl

  natural : (f : Map Δ Γ) (a : Tm (Ext Γ) P) (d : El Δ) →
    val (sub f (pack a)) d ≡
    (val (sub (lift f) a) (d , false) , val (sub (lift f) a) (d , true))
  natural f a d = refl

  Use : Tm Γ (λ g → P (g , false)) → Tm Γ (Pi {Γ} P)
  Use m = term (λ g → val m g , default (P (g , true))) (valid m)

  Compute : (m : Tm Γ (λ g → P (g , false))) (g : El Γ) →
    val (open-at (Use m)) (g , false) ≡ val m g
  Compute m g = refl

  stable : (f : Map Δ Γ) (m : Tm Γ (λ g → P (g , false))) (d : El Δ) →
    val (sub f (Use m)) d ≡
    (val (sub f m) d , default (pull (lift f) P (d , true)))
  stable f m d = refl

-- A small Tarski universe. No code for the universe itself is required.
-- In particular, the rule naming a small product along U is internal.
B : Obj
B = obj Tree (λ _ → ⊤) (λ x → x) (λ x → x) (λ _ → refl)

data Code : Set where
  unit trees : Code
  product : Code → Code → Code

decode : Code → Obj
decode unit = U
decode trees = B
decode (product a b) = Pair (decode a) (decode b)

Universe : Obj
Universe = obj Code (λ _ → ⊤) encode parse cancel
  where
  encode : Code → Tree
  encode unit = tip
  encode trees = fork tip tip
  encode (product a b) = fork (fork (encode a) (encode b)) tip
  parse : Tree → Code
  parse tip = unit
  parse (fork tip _) = trees
  parse (fork (fork a b) _) = product (parse a) (parse b)
  cancel : ∀ c → parse (encode c) ≡ c
  cancel unit = refl
  cancel trees = refl
  cancel (product a b) rewrite cancel a | cancel b = refl

small-Pi : Tm (Ext Γ) (λ _ → Universe) → Tm Γ (λ _ → Universe)
small-Pi t = term (λ g → product (val t (g , false)) (val t (g , true))) (λ _ _ → tt)

decodes : (t : Tm (Ext Γ) (λ _ → Universe)) (g : El Γ) →
  decode (val (small-Pi t) g) ≡ Pi {Γ} (λ z → decode (val t z)) g
decodes t g = refl

-- The literal generic telescope. P ranges over *all* pairs of small
-- codes. The section is a value in the small product, available for
-- dependent extension of the context and for uses other than evaluation.
module B3 where
  Motive = Pair Universe Universe
  Method : Ty Motive
  Method p = decode (fst p)
  Base = Sum Motive Method

  P : Ty (Ext Base)
  P (g , false) = decode (fst (fst g))
  P (g , true) = decode (snd (fst g))

  S : Ty Base
  S g = decode (product (fst (fst g)) (snd (fst g)))

  s : Tm Base S
  s = Product.Use {Base} P (fresh {Motive} Method)

  equation : (g : El Base) → val (Product.open-at {Base} P s) (g , false) ≡ snd g
  equation g = refl

  -- Any well-formed dependent tail over the section can be pulled
  -- back, keeping the very same value. The argument is not erased.
  supply : Map Base (Sum Base S)
  supply = extend {A = S} identity s

  test : (D : Ty (Sum Base S)) → Tm (Sum Base S) D → Tm Base (λ g → D (g , val s g))
  test D d = sub supply d

  -- Pointwise beta does not collapse the underlying fresh variable.
  nonconstant : val (Product.open-at {Base} P s) (((unit , unit) , false) , true) ≡ true
  nonconstant = refl

-- Every underlying endomap of Tree is an actual map, even when it
-- depends on a proposed evaluator. No representation of all these maps
-- by a single object can have the application beta law.
flip : Tree → Tree
flip tip = fork tip tip
flip (fork _ _) = tip

apart : ∀ t → t ≡ flip t → ⊥
apart tip ()
apart (fork a b) ()

module Diagonal (E : Obj) (eval : El E → Tree → Tree) where
  missing : Map B B
  missing = map (λ t → flip (eval (read E t) t)) (λ _ _ → tt)

  misses : (e : El E) → (∀ t → eval e t ≡ run missing t) → ⊥
  misses e eq = apart (eval e (name E e)) (at (split E e) (eq (name E e)))
    where
    at : ∀ {x} → x ≡ e → eval e (name E e) ≡ flip (eval x (name E e)) →
         eval e (name E e) ≡ flip (eval e (name E e))
    at refl h = h

  no-curry : (pack : Map B B → El E) →
    (∀ f t → eval (pack f) t ≡ run f t) → ⊥
  no-curry pack law = misses (pack missing) (law missing)

-- Even dropping uniqueness and naturality does not repair the failure.
-- Ordinary dependent products over arbitrary domains would supply this
-- weak special case at the empty context, with constant codomain B.
record WeakArrow : Set₁ where
  field
    carrier : Obj
    app : Map (Sum carrier (λ _ → B)) B
    quote-map : Map B B → Map Top carrier
    beta : ∀ f t → run app (run (quote-map f) tt , t) ≡ run f t

no-arrow : WeakArrow → ⊥
no-arrow a = Diagonal.no-curry carrier (λ e t → run app (e , t))
               (λ f → run (quote-map f) tt) beta
  where open WeakArrow a

-- Congruence of reindexing needs only the pointwise equality of the
-- underlying substitutions. Even the transport of a term can be defined
-- one environment at a time, without equating proof components.
congruent : {A : Ty Γ} (f g : Map Δ Γ) → (∀ d → run f d ≡ run g d) →
  Tm Δ (pull f A) → Tm Δ (pull g A)
congruent {Γ} {Δ} {A} f g h t = term (λ d → value d _ (h d)) (λ d p → proof d _ (h d) p)
  where
  value : ∀ d x → run f d ≡ x → El (A x)
  value d _ refl = val t d
  proof : ∀ d x (e : run f d ≡ x) → Good Δ d → Good (A x) (value d x e)
  proof d _ refl p = valid t d p

open-natural : (P : Ty (Ext Γ)) (f : Map Δ Γ) (s : Tm Γ (Pi {Γ} P))
  (z : El (Ext Δ)) →
  val (sub (lift f) (Product.open-at {Γ} P s)) z ≡
  val (Product.open-at {Δ} (pull (lift f) P) (sub f s)) z
open-natural P f s (d , false) = refl
open-natural P f s (d , true) = refl

-- An explicit next universe names the first and its U-indexed motives.
-- No code here names the next universe itself.
module LevelOne where
  data Large : Set where
    small : Code → Large
    codes : Large
    prod : Large → Large → Large

  meaning : Large → Obj
  meaning (small a) = decode a
  meaning codes = Universe
  meaning (prod a b) = Pair (meaning a) (meaning b)

  universe₁ : Obj
  universe₁ = obj Large (λ _ → ⊤) encode parse cancel
    where
    encode : Large → Tree
    encode (small a) = fork tip (name Universe a)
    encode codes = tip
    encode (prod a b) = fork (fork (encode a) (encode b)) tip
    parse : Tree → Large
    parse tip = codes
    parse (fork tip t) = small (read Universe t)
    parse (fork (fork a b) _) = prod (parse a) (parse b)
    cancel : ∀ c → parse (encode c) ≡ c
    cancel (small a) rewrite split Universe a = refl
    cancel codes = refl
    cancel (prod a b) rewrite cancel a | cancel b = refl

  motive : meaning (prod codes codes) ≡ B3.Motive
  motive = refl
