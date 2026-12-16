{-# OPTIONS --safe --without-K #-}

module Wall1.SelectorLimit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import LawV2.SelfContainmentGenerativity using
  (¬_; fzero; cong; sym; subst; _≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.OpenNormalization using
  (Term; star; z; R; ask; _≈_; same; join; beta; nf; contract
  ; Body; apply; sub; images)
open import Wall1.SelectorCost using
  (size; _∈_; here; there; _⊆_; Distinct; nil; add; _occurs_; head; base; arg; left
  ; Free; unit; mark; use; elim; convert; Schedule; start; pay; lift; lower
  ; values; same-size; count)
import Wall1.FixedNeutral as F

-- One selector name throughout. The charged resource is the number of
-- live applications needed to produce one generic result. No bound on
-- stored information, free computation, or choice of schedule is used.
private
  T = Term 1

  impossible : ∀ k → ¬ (suc k ≤ k)
  impossible zero ()
  impossible (suc k) (s≤s h) = impossible k h

  weaken : ∀ {i j} → i ≤ j → i ≤ suc j
  weaken z≤n = z≤n
  weaken (s≤s h) = s≤s (weaken h)

  -- A simple syntactic measurement distinguishes the required calls.
  measure : T → Nat
  measure star = zero
  measure z = zero
  measure (R _ q) = suc (measure q)
  measure (ask _ p _) = suc (measure p)

ledger : (Nat → Term 1) → Nat → List (Term 1)
ledger f zero = []
ledger f (suc k) = f k ∷ ledger f k

length : ∀ f k → size (ledger f k) ≡ k
length f zero = refl
length f (suc k) = cong suc (length f k)

private
  module Count (f : Nat → T) (measured : ∀ i → measure (f i) ≡ suc i) where
    bounded : ∀ {t} k → t ∈ ledger f k → measure t ≤ k
    bounded zero ()
    bounded (suc k) here rewrite measured k = ≤-refl
    bounded (suc k) (there m) = weaken (bounded k m)

    fresh : ∀ k → ¬ (f k ∈ ledger f k)
    fresh k m = impossible k (subst (_≤ k) (measured k) (bounded k m))

    distinct : ∀ k → Distinct (ledger f k)
    distinct zero = nil
    distinct (suc k) = add (fresh k) (distinct k)

    cost : ∀ {l p} k → Schedule l → Free l p →
           (∀ {t} → t ∈ ledger f k → t occurs nf p) → k ≤ size l
    cost {l} k s d occurs = result
      where
      subset : ledger f k ⊆ values l
      subset m = lower s d (occurs m)

      result : k ≤ size l
      result = subst (_≤ size l) (length f k)
        (subst (size (ledger f k) ≤_) (same-size l) (count (distinct k) subset))

-- Nested calls. No constructor redex removes any of them.
chain : Nat → Term 1
chain zero = z
chain (suc k) = ask fzero (chain k) star

nested : Nat → List (Term 1)
nested = ledger (λ j → chain (suc j))

private
  chain-height : ∀ k → measure (chain k) ≡ k
  chain-height zero = refl
  chain-height (suc k) = cong suc (chain-height k)

  module Deep = Count (λ j → chain (suc j)) (λ j → chain-height (suc j))

  chain-normal : ∀ k → nf (chain k) ≡ chain k
  chain-normal zero = refl
  chain-normal (suc k) rewrite chain-normal k = refl

  chain-live : ∀ k {t} → t ∈ nested k → t occurs chain k
  chain-live (suc k) here = head
  chain-live (suc k) (there m) = left (chain-live k m)

chain-lower : ∀ k {l} → Schedule l → Free l (chain k) → k ≤ size l
chain-lower k s d = Deep.cost k s d
  (λ {t} m → subst (t occurs_) (sym (chain-normal k)) (chain-live k m))

chain-result : ∀ k → Free (nested k) (chain k)
chain-result zero = mark
chain-result (suc k) = use here

chain-schedule : ∀ k → Schedule (nested k)
chain-schedule zero = start
chain-schedule (suc k) = pay (chain-schedule k) (chain-result k) unit

chain-exact : ∀ k → size (nested k) ≡ k
chain-exact = length (λ j → chain (suc j))

-- Instantiating the same selector at every occurrence produces an
-- arbitrary finite iterate in a new open context. z is carried intact.
iterate : ∀ {n} → Body n → Nat → Term n
iterate b zero = z
iterate b (suc k) = apply b (iterate b k) star

specialize : ∀ {n} (b : Body n) k →
             sub (images z (λ _ → b)) (chain k) ≡ iterate b k
specialize b zero = refl
specialize b (suc k) rewrite specialize b k = refl

-- Depth one also suffices for unbounded demand. Each argument is
-- selector-free, so the calls can be made independently. The right
-- spine ends at z, ensuring none of the branches is lost to beta.
tag : Nat → Term 1
tag zero = z
tag (suc k) = R star (tag k)

atom : Nat → Term 1
atom k = ask fzero (tag k) star

flat : Nat → Term 1
flat zero = z
flat (suc k) = R (atom k) (flat k)

parallel : Nat → List (Term 1)
parallel = ledger atom

private
  max : Nat → Nat → Nat
  max zero k = k
  max (suc i) zero = suc i
  max (suc i) (suc k) = suc (max i k)

-- Expose the same maximum for inversion of the selector-depth bound.
depth-max : Nat → Nat → Nat
depth-max = max

depth : Term 1 → Nat
depth star = zero
depth z = zero
depth (R a t) = max (depth a) (depth t)
depth (ask i p q) = suc (max (depth p) (depth q))

private
  tag-depth : ∀ k → depth (tag k) ≡ zero
  tag-depth zero = refl
  tag-depth (suc k) = tag-depth k

  tag-height : ∀ k → measure (tag k) ≡ k
  tag-height zero = refl
  tag-height (suc k) = cong suc (tag-height k)

  module Wide = Count atom (λ k → cong suc (tag-height k))

  tag-step : ∀ k → contract star (tag k) ≡ R star (tag k)
  tag-step zero = refl
  tag-step (suc k) = refl

  tag-normal : ∀ k → nf (tag k) ≡ tag k
  tag-normal zero = refl
  tag-normal (suc k) rewrite tag-normal k = tag-step k

  spine : ∀ a k → contract a (flat k) ≡ R a (flat k)
  spine a zero = refl
  spine a (suc k) = refl

  flat-normal : ∀ k → nf (flat k) ≡ flat k
  flat-normal zero = refl
  flat-normal (suc k) rewrite tag-normal k | flat-normal k = spine (atom k) k

  flat-live : ∀ k {t} → t ∈ parallel k → t occurs flat k
  flat-live (suc k) here = base head
  flat-live (suc k) (there m) = arg (flat-live k m)

depth-one : ∀ k → depth (flat (suc k)) ≡ 1
depth-one zero = refl
depth-one (suc k) rewrite depth-one k | tag-depth k = refl

independent : ∀ k → Free [] (tag k)
independent zero = mark
independent (suc k) = elim unit (independent k)

flat-lower : ∀ k {l} → Schedule l → Free l (flat k) → k ≤ size l
flat-lower k s d = Wide.cost k s d
  (λ {t} m → subst (t occurs_) (sym (flat-normal k)) (flat-live k m))

flat-result : ∀ k → Free (parallel k) (flat k)
flat-result zero = mark
flat-result (suc k) = elim (use here) (lift there (flat-result k))

flat-schedule : ∀ k → Schedule (parallel k)
flat-schedule zero = start
flat-schedule (suc k) = pay (flat-schedule k) (lift (λ ()) (independent k)) unit

flat-exact : ∀ k → size (parallel k) ≡ k
flat-exact = length atom

-- Control: k + 1 occurrences with identical arguments can all reuse
-- one live call. Copying a result is free in the given schedule model.
copies : Nat → Term 1
copies zero = z
copies (suc k) = R (atom zero) (copies k)

reuse : ∀ k → Free (parallel 1) (copies k)
reuse zero = mark
reuse (suc k) = elim (use here) (reuse k)

private
  copy-normal : ∀ k → nf (copies k) ≡ copies k
  copy-normal zero = refl
  copy-normal (suc zero) = refl
  copy-normal (suc (suc k)) rewrite copy-normal (suc k) = refl

  needed : ∀ k → atom zero occurs nf (copies (suc k))
  needed k = subst (atom zero occurs_) (sym (copy-normal (suc k))) (base head)

copy-lower : ∀ k {l} → Schedule l → Free l (copies (suc k)) → 1 ≤ size l
copy-lower k {[]} s d with lower s d (needed k)
... | ()
copy-lower k {_ ∷ _} s d = s≤s z≤n

-- Any optimal single result must have exactly this normal form.
unique-result : ∀ k r → Schedule (r ∷ []) → Free (r ∷ []) (copies (suc k)) →
                nf r ≡ atom zero
unique-result k r s d = only (lower s d (needed k))
  where
  only : ∀ {p q : Term 1} → p ∈ (q ∷ []) → q ≡ p
  only here = refl
  only (there ())

-- In particular the canonical minimal schedule has these exact costs.
import Wall1.SelectorCost as C

private
  equal : ∀ {i j} → i ≤ j → j ≤ i → i ≡ j
  equal z≤n z≤n = refl
  equal (s≤s p) (s≤s q) = cong suc (equal p q)

chain-cost : ∀ k → C.cost (chain k) ≡ k
chain-cost k = equal
  (subst (C.cost (chain k) ≤_) (chain-exact k)
         (C.minimum (chain k) (chain-schedule k) (chain-result k)))
  (chain-lower k (C.order (chain k)) (C.attains (chain k)))

flat-cost : ∀ k → C.cost (flat k) ≡ k
flat-cost k = equal
  (subst (C.cost (flat k) ≤_) (flat-exact k)
         (C.minimum (flat k) (flat-schedule k) (flat-result k)))
  (flat-lower k (C.order (flat k)) (C.attains (flat k)))

copies-cost : ∀ k → C.cost (copies (suc k)) ≡ 1
copies-cost k = equal (C.minimum _ (flat-schedule 1) (reuse (suc k)))
  (copy-lower k (C.order (copies (suc k))) (C.attains (copies (suc k))))

-- The encoder and the stored set are arbitrary. Only on used codes
-- must the returned expression actually have a schedule. It must be
-- ONE expression before choosing either of the two fixed probes.
module Return {Code : Set} (save : Term 1 → Code) (reply : Code → Term 1)
              (calls : Code → List (Term 1))
              (scheduled : ∀ t → Schedule (calls (save t)))
              (produces : ∀ t → Free (calls (save t)) (reply (save t))) where

  amount : Term 1 → Nat
  amount t = size (calls (save t))

  module Generic (law : ∀ t → reply (save t) ≈ t) where
    requires : ∀ t → C.cost t ≤ amount t
    requires t = C.minimum t (scheduled t) (convert (produces t) (law t))

    nested-bound : ∀ k → k ≤ amount (chain k)
    nested-bound k = subst (_≤ amount (chain k)) (chain-cost k) (requires (chain k))

    independent-bound : ∀ k → k ≤ amount (flat k)
    independent-bound k = subst (_≤ amount (flat k)) (flat-cost k) (requires (flat k))

    no-cap : ∀ k → ¬ (∀ t → amount t ≤ k)
    no-cap k cap = impossible k (≤-trans (nested-bound (suc k)) (cap (chain (suc k))))

    no-cap-depth-one : ∀ k → ¬ (∀ t → depth t ≡ 1 → amount t ≤ k)
    no-cap-depth-one k cap = impossible k
      (≤-trans (independent-bound (suc k)) (cap (flat (suc k)) (depth-one k)))

  module Constructor (law : ∀ t → reply (save t) ≈ R t star) where
    open Generic (λ t → join (law t) (beta t)) public

  module Both (plain : ∀ t → sub F.plain (reply (save t)) ≈ sub F.plain t)
              (tagged : ∀ t → sub F.tagged (reply (save t)) ≈ sub F.tagged t) where
    open Generic (λ t → F.separates (reply (save t)) t (plain t) (tagged t)) public

-- Two independent lookups after the probe is known do not meet that
-- common-return premise. Both responses may simply be stored outright.
module Lookup where
  open import LawV2.SelfContainmentGenerativity using (_×_; _,_)
  open _×_ using (proj₁; proj₂)

  store : Term 1 → Term zero × Term zero
  store t = sub F.plain t , sub F.tagged t

  plain : ∀ t → proj₁ (store t) ≈ sub F.plain t
  plain t = same

  tagged : ∀ t → proj₂ (store t) ≈ sub F.tagged t
  tagged t = same

  free : ∀ (t : Term zero) → Free [] t
  free star = unit
  free z = mark
  free (R p q) = elim (free p) (free q)
