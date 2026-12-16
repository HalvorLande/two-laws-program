{-# OPTIONS --safe --without-K #-}

-- At opaque P every surviving call is forced to be before the change,
-- the change itself, or after it. The division is made in the open
-- derivation, before choosing any images of its extra operations.
module Wall1.BranchFlow where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (tt; ⊤)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (trans; sym; cong; ⊥; ⊥-elim; ¬_)
open import LawV2.WeakeningMarginalProvenance using (+-assoc; +-zero-right; +-suc-right)
open import Wall1.BranchMotive
open import Wall1.BranchPivot
open import Wall1.BranchWords using (Word; scan; scan-append)
open import Wall1.UnitFactors using (form; raw; up; pt; reduce)
open import Wall1.OpenNormalization hiding (necessary; sufficient)
open import Wall1.DirectedEvidence using
  (_↝_; reindex; cast; use; then-do; change; prune; _⊑_; bottom; mark)
import Wall1.DirectedEvidence as A
import Wall1.PointSyntax as P
import Wall1.SuffixSyntax as D
import Wall1.TerminalEvidence as E
import Wall1.OpenSection as O

private variable n : Nat

-- Compile a raw program, threading the (arbitrary) earlier evidence.
act : {a b : Term n} → a ↝ b → Sub n 0 → Out → Out
act (cast _) σ e = e
act (use B t) σ e = D.call (label (replace σ B)) e (E.index (sub σ t))
act (then-do h k) σ e = act k σ (act h σ e)

private
  changed : ∀ {c d : Term 0} (B : Body 0) (t : Term 0)
    (p : A.at B star ≡ c) (q : A.at B t ≡ d)
    (δ : ⊤ → T) (u : E.From.Out δ c) →
    fst (E.From.extend δ (change p q (use B t)) u) ≡ D.call (label B) (fst u) (E.index t)
  changed B t refl refl δ u = refl

  actual : {a b : Term n} (h : a ↝ b) (σ : Sub n 0) (δ : ⊤ → T)
    (u : E.From.Out δ (sub σ a)) →
    fst (E.From.extend δ (reindex σ h) u) ≡ act h σ (fst u)
  actual (cast _) σ δ u = refl
  actual (use B t) σ δ u = changed (replace σ B) (sub σ t) (sym (applied σ B star star))
    (sym (applied σ B t star)) δ u
  actual (then-do h k) σ δ u
    rewrite actual k σ δ (E.From.extend δ (reindex σ h) u) | actual h σ δ u = refl

seed : Out
seed = D.arg tt

real : (h : O.Open n) (σ : Sub n 0) → fst (E.build (reindex σ h)) ≡ act h σ seed
real h σ = actual h σ (λ _ → P.pt) (seed , D.input tt)

-- Newest letters first, as in BranchWords.
layer : Bool → Word → Out → Out
layer s [] e = e
layer s (b ∷ w) e = D.call (at s) (layer s w e) (E.index (raw b))

core : Out → Out
core e = D.call slot e (P.v tt)

normal : Word → Word → Out
normal a b = layer true b (core (layer false a seed))

data Span (n : Nat) : Bool → Bool → Set where
  still : (s : Bool) → List (Term n) → Span n s s
  cross : List (Term n) → List (Term n) → Span n false true

private variable i j k : Bool

price : Span n i j → Nat
price (still s xs) = len xs
price (cross xs ys) = len ys + suc (len xs)

view : Span n i j → Sub n 0 → Out → Out
view (still s xs) σ = layer s (scan σ xs)
view (cross xs ys) σ e = layer true (scan σ ys) (core (layer false (scan σ xs) e))

follow : Span n i j → Span n j k → Span n i k
follow (still s xs) (still .s ys) = still s (ys ++ xs)
follow (still false xs) (cross ys zs) = cross (ys ++ xs) zs
follow (cross xs ys) (still true zs) = cross xs (zs ++ ys)

plus : (p : Span n i j) (q : Span n j k) → price (follow p q) ≡ price q + price p
plus (still s xs) (still .s ys) = lengths ys xs
plus (still false xs) (cross ys zs)
  rewrite lengths ys xs | +-assoc (len zs) (suc (len ys)) (len xs) = refl
plus (cross xs ys) (still true zs)
  rewrite lengths zs ys = +-assoc (len zs) (len ys) (suc (len xs))

layers : ∀ s p q e → layer s (p ++ q) e ≡ layer s p (layer s q e)
layers s [] q e = refl
layers s (b ∷ p) q e rewrite layers s p q e = refl

compose-view : (p : Span n i j) (q : Span n j k) (σ : Sub n 0) (e : Out) →
  view q σ (view p σ e) ≡ view (follow p q) σ e
compose-view (still s xs) (still .s ys) σ e
  rewrite scan-append σ ys xs | layers s (scan σ ys) (scan σ xs) e = refl
compose-view (still false xs) (cross ys zs) σ e
  rewrite scan-append σ ys xs | layers false (scan σ ys) (scan σ xs) e = refl
compose-view (cross xs ys) (still true zs) σ e
  rewrite scan-append σ zs ys | layers true (scan σ zs) (scan σ ys)
    (core (layer false (scan σ xs) e)) = refl

index-at : {n : Nat} → Bool → Term n
index-at false = star
index-at true = z

record Account {a b : Term n} (h : a ↝ b) (i j : Bool) : Set where
  constructor explain
  field
    plan : Span n i j
    count : slots h ≡ price plan
    proof : (σ : Sub n 0) → image σ ≈ z → ∀ {e f} → e D.≃ f →
      act h σ e D.≃ view plan σ f
open Account public

private
  variable a b c : Term n

  -- Each intermediate index prunes from z, so must be point or z.
  prior : (h : a ↝ b) → b ≈ index-at j → Σ Bool (λ i → a ≈ index-at i)
  prior {a = a} {b = b} {j = j} h e = split j (prune (then-do h (cast e)))
    where
    split : ∀ j → nf a ⊑ nf (index-at j) → Σ Bool (λ i → a ≈ index-at i)
    split j p = decide (nf a) j refl p
      where
      decide : ∀ t j → nf a ≡ t → t ⊑ nf (index-at j) → Σ Bool (λ i → a ≈ index-at i)
      decide _ false e bottom = false , complete _ _ e
      decide _ true e bottom = false , complete _ _ e
      decide _ true e mark = true , complete _ _ e

  unique : index-at {n} i ≈ index-at j → i ≡ j
  unique {i = false} {false} p = refl
  unique {i = true} {true} p = refl
  unique {i = false} {true} p with sound p
  ... | ()
  unique {i = true} {false} p with sound p
  ... | ()

  image-side : (σ : Sub n 0) → image σ ≈ z → ∀ i →
               sub σ (index-at i) ≈ index-at i
  image-side σ g false = same
  image-side σ g true = g

  endpoint : (σ : Sub n 0) → image σ ≈ z → (B : Body n) (t : Term n) →
    A.at B t ≈ index-at i → label (replace σ B) D.[ E.index (sub σ t) ] P.≈ index i
  endpoint {i = i} σ g B t e rewrite indexed (replace σ B) (sub σ t) =
    P.chain (E.preserve (join (identical (sym (applied σ B t star)))
                   (join (along σ e) (image-side σ g i)))) (last i)
    where
    last : ∀ i → E.index (index-at i) P.≈ index i
    last false = P.same
    last true = P.same

  loop : ∀ s (B : Body 0) (t : Term 0) {e f} → e D.≃ f →
    label B D.[ P.pt ] P.≈ index s → label B D.[ E.index t ] P.≈ index s →
    D.call (label B) e (E.index t) D.≃ layer s (Wall1.BranchWords.add (form t) []) f
  loop s B t {e} {f} h p q with form t | reduce t
  ... | pt | t0 = D.via (D.inside P.same h (E.preserve t0)) D.compute
  ... | up a | ta = D.inside (stay s (label B) live p q) h (E.preserve ta)
    where
    live : ¬ (E.index t P.≈ P.pt)
    live g = Wall1.UnitFactors.active a (join (back ta) (join (identical (sym (E.back-index t))) (E.reflect g)))

  single : (B : Body n) (t : Term n) → A.at B star ≈ index-at i →
           A.at B t ≈ index-at j → Account (use B t) i j
  single {i = false} {false} B t p q = explain (still false (t ∷ [])) refl λ σ g h →
    loop false (replace σ B) (sub σ t) h (endpoint σ g B star p) (endpoint σ g B t q)
  single {i = true} {true} B t p q = explain (still true (t ∷ [])) refl λ σ g h →
    loop true (replace σ B) (sub σ t) h (endpoint σ g B star p) (endpoint σ g B t q)
  single {i = false} {true} B t p q = explain (cross [] []) refl bridge
    where
    bridge : ∀ σ → image σ ≈ z → ∀ {e f} → e D.≃ f →
      act (use B t) σ e D.≃ core f
    bridge σ g h with moves (label (replace σ B)) (endpoint σ g B star p) (endpoint σ g B t q)
    ... | m , x = D.inside m h x
  single {i = true} {false} B t p q with sound
    (join (back p) (A.cycle (then-do (use B t) (cast q)) (A.forward _)))
  ... | ()

  switch : {x y : Out} → x ≡ y → x D.≃ y
  switch refl = D.rid

  combine : {h : a ↝ b} {g : b ↝ c} → Account h i j → Account g j k →
            Account (then-do h g) i k
  combine {h = h} {g} (explain p ph hp) (explain q qg gq) =
    explain (follow p q) price-ok λ σ live eq →
      D.via (gq σ live (hp σ live eq)) (switch (compose-view p q σ _))
    where
    price-ok : slots (then-do h g) ≡ price (follow p q)
    price-ok rewrite lengths (calls g) (calls h) | ph | qg = sym (plus p q)

  analyze : (h : a ↝ b) → a ≈ index-at i → b ≈ index-at j → Account h i j
  analyze {i = i} (cast e) p q with unique (join (back p) (join e q))
  ... | refl = explain (still i []) refl (λ σ g h → h)
  analyze (use B t) p q = single B t p q
  analyze (then-do h k) p q with prior k q
  ... | s , u = combine (analyze h p u) (analyze k u q)

classify : (h : O.Open n) → Account h false true
classify h = analyze h same same

-- An unrestricted constructor law (all auxiliary operations still
-- opaque) fixes even the position that the Unit observation forgets.
module Frozen {n : Nat} (σ τ : Sub n 0) (u : image σ ≈ z) (v : image τ ≈ z) where
  open import Wall1.ObservedProgram using (run)
  open import Wall1.UnitFactors using (canonical)

  private
    same-term : {t : Term n} → O.NoAsk t → form (sub σ t) ≡ form (sub τ t)
    same-term O.pt = refl
    same-term O.arg = canonical (join u (back v))
    same-term (O.node p q) rewrite same-term p | same-term q = refl

    agree : (B : Body n) (t : Term n) (i j : Bool)
            (p : A.at B star ≈ index-at i) (q : A.at B t ≈ index-at j) →
            O.NoAsk t → ∀ e → view (plan (single B t p q)) σ e ≡ view (plan (single B t p q)) τ e
    agree B t false false p q h e rewrite same-term h = refl
    agree B t true true p q h e rewrite same-term h = refl
    agree B t false true p q h e = refl
    agree B t true false p q h e with sound
      (join (back p) (A.cycle (then-do (use B t) (cast q)) (A.forward _)))
    ... | ()

    compare : {x y : Term n} (h : x ↝ y) → y ≈ index-at j → (d : Term n) →
              O.NoAsk (run h d) → Σ (O.NoAsk d) (λ _ →
                ∀ {e f} → e D.≃ f → act h σ e D.≃ act h τ f)
    compare (cast _) q d h = h , λ e → e
    compare {j = j} (use B t) q d (O.node a b) with prior (use B t) q
    ... | i , p = a , λ {e} {f} eq →
      D.via (proof (single B t p q) σ u eq)
        (D.via (switch (agree B t i j p q b f)) (D.rev (proof (single B t p q) τ v D.rid)))
    compare (then-do h k) q d r with prior k q | compare k q (run h d) r
    ... | i , p | l , ke with compare h p d l
    ...   | a , he = a , λ eq → ke (he eq)

  forced : (h : O.Open n) → O.Compute h → fst (E.build (reindex σ h)) D.≃ fst (E.build (reindex τ h))
  forced h law = D.via (switch (real h σ))
    (D.via (snd (compare {j = true} h same star (O.no-asks h law)) D.rid)
           (D.rev (switch (real h τ))))

-- Public entry points for arbitrary intervals of the same program.
previous : {a b : Term n} (h : a ↝ b) → b ≈ index-at j → Σ Bool (λ i → a ≈ index-at i)
previous = prior

interval : {a b : Term n} (h : a ↝ b) → a ≈ index-at i → b ≈ index-at j → Account h i j
interval = analyze
