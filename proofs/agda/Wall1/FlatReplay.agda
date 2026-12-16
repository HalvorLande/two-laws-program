{-# OPTIONS --safe --without-K #-}

module Wall1.FlatReplay where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)

open import Wall1.FlatHistory
import Wall1.FlatMachine as M
import Wall1.FlatPorts as P
import Wall1.FlatTypes as T
import Wall1.Founding as F
open import LawV2.SelfContainmentGenerativity using (c-iface; disp-derivable)
open import Wall1.Marginal using (here; there; Dec; Scaled; Count; never-self)
open import Wall1.TwoRegimes using (Agenda; Proposal; Survey; Cone; module Select)
open import Wall1.FlatControl
open import Wall1.FlatSelection

-- A fixed first-order language. At a positive stage every wire
-- carries the decoded response. Inputs are separate variables.
-- At the empty root the same circuit is external transition logic.
data Pin : Set where
  first second proposed₁ proposed₂ : Pin

data Circuit : Set where
  pin : Pin → Circuit
  lit : Bool → Circuit
  eq both : Circuit → Circuit → Circuit

Inputs : Set
Inputs = Pin → Bool

and : Bool → Bool → Bool
and true b = b
and false _ = false

eval : Circuit → Inputs → Bool
eval (pin i) env = env i
eval (lit z) env = z
eval (eq a b) env = T.test (eval a env) (eval b env)
eval (both a b) env = and (eval a env) (eval b env)

typed-eval : ∀ n → Circuit → (Pin → T.El {suc n} T.response) → T.El {suc n} T.response
typed-eval n = eval

-- Actual inherited inputs. No port for a future cell.
wire : State → Seal → Inputs
wire s a first = head (log s)
wire s a second = head (cursor s)
wire s a proposed₁ = tip a
wire s a proposed₂ = audit a

table : Circuit
table = both (eq (pin proposed₁) (pin first)) (eq (pin proposed₂) (pin second))

private
  and-true : ∀ x y → and x y ≡ true → (x ≡ true) × (y ≡ true)
  and-true false _ ()
  and-true true y p = refl , p

sound-table : ∀ s a → eval table (wire s a) ≡ true → Allowed s a
sound-table s (seal x y z) h with and-true (T.test x (head (log s))) (T.test y (head (cursor s))) h
... | p , q rewrite T.correct _ _ p | T.correct _ _ q = refl

complete-table : ∀ s a → Allowed s a → eval table (wire s a) ≡ true
complete-table s (seal x y z) ok rewrite cong tip ok | cong audit ok |
  T.complete (head (log s)) (head (log s)) refl |
  T.complete (head (cursor s)) (head (cursor s)) refl = refl

-- Batches fail without inspecting the rest of their content.
-- The selector examines at most two list constructors.
decide : State → List Seal → Bool
decide s (a ∷ []) = eval table (wire s a)
decide s _ = false

positive : ∀ s p as → decide s as ≡ true → Stage.Eligible s p as
positive s p [] ()
positive s p (a ∷ []) h = Stage.eligible s p a (sound-table s a h)
positive s p (_ ∷ _ ∷ _) ()

negative : ∀ s p as → Stage.Eligible s p as → decide s as ≡ true
negative s p as h with Stage.characterize s p h
... | b , refl = complete-table s (issue s b) refl

-- The two old wires are themselves readings of already available
-- cells, or the root sentinel. Each bit can be recovered by the
-- ordinary comparator with true. No random access is assumed.
private
  truth : ∀ b → T.test b true ≡ b
  truth true = refl
  truth false = refl

  lower : ∀ {h c} → Suffix c h →
    (head c ≡ false) ⊎
    Σ Nat (λ i → P.Ports (size h) (i , i) × (T.test (M.stored h i) true ≡ head c))
  lower {c = []} _ = inl refl
  lower {h} {x ∷ c} p = inr (size c , (refl , M.shorter p) ,
    trans (truth _) (M.address p))

available : ∀ h a i → ((i ≡ first) ⊎ (i ≡ second)) →
  (wire (load h) a i ≡ false) ⊎
  Σ Nat (λ k → P.Ports (height (load h)) (k , k) ×
                 (T.test (M.stored (log (load h)) k) true ≡ wire (load h) a i))
available h a .first (inl refl) = lower {h = log (load h)} same
available h a .second (inr refl) = lower (backed h)

-- A concrete partial self-description: each unary open body can
-- be retained extensionally in two response slots. A table is here
-- a pair of separate wires, not an object-language value.
choose : Bool → Bool → Bool → Bool
choose u v false = u
choose u v true = v

two-wires : ∀ t x → choose (T.run t false) (T.run t true) x ≡ T.run t x
two-wires t false = refl
two-wires t true = refl

-- Stronger: two literal bits and the ground comparator suffice
-- for re-execution, even if the original open body has been deleted.
rebuild : Bool → Bool → T.Body
rebuild false false = T.literal false
rebuild true true = T.literal true
rebuild false true = T.input
rebuild true false = T.compare false T.input

reflects : ∀ t x → T.run (rebuild (T.run t false) (T.run t true)) x ≡ T.run t x
reflects t false with T.run t false | T.run t true
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl
reflects t true with T.run t false | T.run t true
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl


-- The reader of the two stored answers also has ground syntax.
-- first, second are the two records; proposed₁ is the argument.
mux : Circuit
mux = eq (lit false)
         (both (eq (lit false) (both (pin first) (eq (pin proposed₁) (lit false))))
               (eq (lit false) (both (pin second) (pin proposed₁))))

trial : Bool → Bool → Bool → Inputs
trial u v x first = u
trial u v x second = v
trial u v x proposed₁ = x
trial u v x proposed₂ = false

routing : ∀ u v x → eval mux (trial u v x) ≡ choose u v x
routing false false false = refl
routing false false true = refl
routing false true false = refl
routing false true true = refl
routing true false false = refl
routing true false true = refl
routing true true false = refl
routing true true true = refl

execute : ∀ t x → eval mux (trial (T.run t false) (T.run t true) x) ≡ T.run t x
execute t x = trans (routing _ _ x) (two-wires t x)

-- One-slot self-description, even with an arbitrary external reader,
-- would entail precisely the finite representation refuted in FlatTypes.
one-impossible : ∀ {n} (A : T.Code n) (save : T.Body → T.El A)
                   (read : T.El A → Bool → Bool) →
                 ¬ (∀ t x → read (save t) x ≡ T.run t x)
one-impossible A save read law = T.no-functions A
  record { close = save ; apply = read ; beta = law }
