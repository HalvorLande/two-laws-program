{-# OPTIONS --safe --without-K #-}

module Wall1.BranchOpaque where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; Injective; fin-inj-le; trans; sym; cong; _≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.BranchPivot
open import Wall1.BranchWords using (Word; scan)
open import Wall1.BranchPlan using (merge; fields; first-bank; second-bank; recover; assign; module Build)
open import Wall1.BranchMarked
open import Wall1.BranchSelectors using (chosen; module Table; send; receive; round)
open import Wall1.BranchSearch using (add-mono)
open import Wall1.BitRequests using (power)
open import Wall1.UnitFactors using (canonical)
open import Wall1.OpenNormalization hiding (necessary; sufficient; stable)
import Wall1.OpenSection as O
import Wall1.SuffixSyntax as D
import Wall1.BranchGuard as G
import Wall1.BranchFlow

private variable n l r m k : Nat

remap : (σ : Sub n k) → List (Term n) → List (Term k)
remap σ [] = []
remap σ (t ∷ ts) = sub σ t ∷ remap σ ts

length : (σ : Sub n k) (ts : List (Term n)) → len (remap σ ts) ≡ len ts
length σ [] = refl
length σ (t ∷ ts) rewrite length σ ts = refl

-- No need for a full equality between substitutions, which are
-- functions. Use termwise comparison, so nonliteral projections count.
congruent : (p q : Sub n zero) → (∀ t → sub p t ≈ sub q t) →
            (ts : List (Term n)) → scan p ts ≡ scan q ts
congruent p q h [] = refl
congruent p q h (t ∷ ts) rewrite canonical (h t) | congruent p q h ts = refl

via : (σ : Sub n k) (τ : Sub k 0) (ρ : Sub n 0) →
      (∀ t → sub (compose σ τ) t ≡ sub ρ t) →
      (ts : List (Term n)) → scan τ (remap σ ts) ≡ scan ρ ts
via σ τ ρ h [] = refl
via σ τ ρ h (t ∷ ts)
  rewrite composes σ τ t | h t | via σ τ ρ h ts = refl

readout : (h : O.Open n) (σ : Sub n 0) → Marked
readout h σ = mark (scan σ (earlier (split h))) (scan σ (later (split h)))

observe : (h : O.Open n) (σ : Sub n 0) → image σ ≈ z →
  ∀ {p} → out h σ D.≃ show p → readout h σ ≡ p
observe h σ v {p} e = unique {p = readout h σ} {q = p}
  (D.via (D.rev (agrees (split h) σ v)) e)

module Menu (w : Fin (suc m) → Marked) where
  record Reader (n : Nat) : Set where
    field
      program : O.Open n
      input : Fin (suc m) → Sub n 0
      fresh : ∀ i → image (input i) ≈ z
      correct : ∀ i → out program (input i) D.≃ show (w i)
  open Reader

  cost-of : Reader n → Nat
  cost-of d = slots (program d)

  FitsAll : Nat → Nat → Set
  FitsAll l r = ∀ i → Room l r (w i)

  -- Lower bound against arbitrary operations with the ambient z fixed.
  lower : (d : Reader n) → Σ Nat λ l → Σ Nat λ r →
    Σ (FitsAll l r) λ _ → cost-of d ≡ r + suc l
  lower d = len (earlier p) , len (later p) ,
    (λ i → necessary (program d) (input d i) (fresh d i) (correct d i)) , count-all p
    where p = split (program d)

  -- Independently, even syntactically different bodies passing the
  -- projection test cannot buy additional bits.
  bits : Injective w → (d : Reader k) → (∀ i → G.Guarded (input d i)) → suc m ≤ power k
  bits {k} distinct d law = fin-inj-le save inject
    where
    h = program d
    module R (i : Fin (suc m)) = G.Recovery (input d i) (law i) (fresh d i)
    save : Fin (suc m) → Fin (power k)
    save i = R.code i
    restore : Fin (power k) → Marked
    restore j = readout h (chosen k j)
    eq : ∀ i → restore (save i) ≡ w i
    eq i = trans change (observe h (input d i) (fresh d i) (correct d i))
      where
      change : restore (save i) ≡ readout h (input d i)
      change rewrite congruent (input d i) (chosen k (save i)) (R.same-term i) (earlier (split h))
                   | congruent (input d i) (chosen k (save i)) (R.same-term i) (later (split h)) = refl
    inject : Injective save
    inject {i} {j} e = distinct (trans (sym (eq i)) (trans (cong restore e) (eq j)))

  module Make (capacity : suc m ≤ power k) (fits : FitsAll l r) where
    module B = Build l r
    decode-row = receive capacity fzero

    a : Fin (suc m) → Fin l → Term 0
    a i = fields (before (w i)) (enough-before (fits i))
    b : Fin (suc m) → Fin r → Term 0
    b i = fields (after (w i)) (enough-after (fits i))

    row : Fin (suc m) → Sub (l + r) zero
    row i = assign (merge (a i) (b i))

    module T = Table k B.evaluator (λ d → row (decode-row d)) (λ _ → refl)
    pre-list = remap T.s B.lefts
    post-list = remap T.s B.rights
    h = layout pre-list post-list
    σ = chosen k

    proof : ∀ d → out h (σ d) D.≃ show (w (decode-row d))
    proof d = D.via (delivers pre-list post-list (σ d) refl) (cast-out end)
      where
      i = decode-row d
      end : Wall1.BranchFlow.normal (scan (σ d) pre-list) (scan (σ d) post-list) ≡ show (w i)
      end rewrite via T.s (σ d) (row i) (T.same-image d) B.lefts
                | via T.s (σ d) (row i) (T.same-image d) B.rights
                | recover (Wall1.BranchPlan.early l r) (merge (a i) (b i)) (before (w i))
                    (enough-before (fits i)) (first-bank (a i) (b i))
                | recover (Wall1.BranchPlan.late l r) (merge (a i) (b i)) (after (w i))
                    (enough-after (fits i)) (second-bank (a i) (b i)) = refl

    reader : Reader k
    program reader = h
    input reader i = σ (send capacity i)
    fresh reader i = same
    correct reader i = D.via (proof (send capacity i))
      (cast-out (cong (λ j → show (w j)) (round capacity fzero i)))

    guards : ∀ i → G.Guarded (input reader i)
    guards i = G.selected k (send capacity i)

    exact : cost-of reader ≡ r + suc l
    exact = trans (width pre-list post-list) dims
      where
      dims : len post-list + suc (len pre-list) ≡ r + suc l
      dims rewrite length T.s B.rights | length T.s B.lefts
                 | Wall1.BranchPlan.number r (Wall1.BranchPlan.late l r)
                 | Wall1.BranchPlan.number l (Wall1.BranchPlan.early l r) = refl

  -- Obligation with fully opaque operations is stricter than agreement
  -- on every earlier assignment admitted by the guard.
  unguarded : (d : Reader k) → O.Compute (program d) → ∀ i j → w i ≡ w j
  unguarded d h i j = unique (D.via (D.rev (correct d i)) (D.via
    (Wall1.BranchFlow.Frozen.forced (input d i) (input d j) (fresh d i) (fresh d j) (program d) h)
    (correct d j)))

-- Finite maxima come with indices at which they are attained.
record Peak (f : Fin (suc m) → Nat) : Set where
  constructor peak
  field
    arg : Fin (suc m)
    bound : ∀ i → f i ≤ f arg
open Peak public

open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)

order : ∀ n m → (m ≤ n) ⊎ (suc n ≤ m)
order n zero = inl z≤n
order zero (suc m) = inr (s≤s z≤n)
order (suc n) (suc m) with order n m
... | inl p = inl (s≤s p)
... | inr p = inr (s≤s p)

compare : (f : Fin (suc m) → Nat) → Peak f
compare {zero} f = peak fzero (λ { fzero → ≤-refl })
compare {suc n} f with compare (λ i → f (fsuc i))
... | peak j h with order (f fzero) (f (fsuc j))
...   | inl p =
  peak fzero (λ { fzero → ≤-refl ; (fsuc i) → ≤-trans (h i) p })
...   | inr p =
  peak (fsuc j) (λ { fzero → ≤-trans (inc _) p ; (fsuc i) → h i })
  where
  inc : ∀ i → i ≤ suc i
  inc zero = z≤n
  inc (suc i) = s≤s (inc i)

module Minimum (w : Fin (suc m) → Marked) where
  open Menu w
  a b : Fin (suc m) → Nat
  a i = len (before (w i))
  b i = len (after (w i))
  L = a (arg (compare a))
  Rmax = b (arg (compare b))

  window : FitsAll L Rmax
  window i = room (bound (compare a) i) (bound (compare b) i)

  least : (d : Reader k) → Rmax + suc L ≤ cost-of d
  least d with lower d
  ... | l , r , ok , e rewrite e = add-mono
    (enough-after (ok (arg (compare b)))) (s≤s (enough-before (ok (arg (compare a)))))

  module With (capacity : suc m ≤ power k) where
    open Make {k = k} capacity window public

-- Two distinct opaque replies with *identical* specialized words.
module Collision where
  open import Wall1.UnitFactors using (eye)
  open import LawV2.SelfContainmentGenerativity using (¬_)

  pair : Fin 2 → Marked
  pair fzero = mark [] (eye ∷ [])
  pair (fsuc fzero) = mark (eye ∷ []) []

  different : Injective pair
  different {fzero} {fzero} eq = refl
  different {fzero} {fsuc fzero} ()
  different {fsuc fzero} {fzero} ()
  different {fsuc fzero} {fsuc fzero} eq = refl

  same-word : erase (pair fzero) ≡ erase (pair (fsuc fzero))
  same-word = refl

  module M = Menu pair
  module Opt = Minimum pair
  module Impl = Opt.With {k = 1} ≤-refl

  needs-three : (d : M.Reader k) → 3 ≤ M.cost-of d
  needs-three = Opt.least

  three-suffice : M.cost-of Impl.reader ≡ 3
  three-suffice = Impl.exact

  cannot-compute-open : (d : M.Reader k) → ¬ O.Compute (M.Reader.program d)
  cannot-compute-open d hall with M.unguarded d hall fzero (fsuc fzero)
  ... | ()
