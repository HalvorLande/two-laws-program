{-# OPTIONS --safe --without-K #-}

module Wall1.FlatSelection where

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
open import Wall1.Marginal using (_⊑_; Gain; Productive)

-- Replaying the enlarged record is a different verification tariff
-- from maintaining the verified cursors incrementally. For a batch,
-- charge for every intermediate seal at its own predecessor.
data Policy : Set where
  local replay : Policy

profile : Policy → Nat → P.Test → Set
profile local  = P.Ports
profile replay = P.Pairs

price : Policy → Nat → Nat
price local n = 1
price replay n = suc n

bill : Policy → Nat → Nat → Nat
bill p n zero = 0
bill p n (suc k) = price p n + bill p (suc n) k

private
  plus0 : ∀ n → n + 0 ≡ n
  plus0 zero = refl
  plus0 (suc n) = cong suc (plus0 n)

  room : ∀ {n} → n ≤ suc n
  room {zero} = z≤n
  room {suc n} = s≤s room

  below : ∀ n k → n ≤ k + n
  below n zero = ≤-refl
  below n (suc k) = ≤-trans (below n k) room

inclusion : ∀ p n k → profile p n ⊑ profile p (k + n)
inclusion local n k = P.ports-wk (below n k)
inclusion replay n k = P.pairs-wk (below n k)

-- Integration realizes precisely the proposed enlarged profile.
width : ∀ s as → height (integrate s as) ≡ size as + height s
width s [] = refl
width s (a ∷ as) rewrite width (push s (fresh a)) as | strict s (fresh a) =
  shift (size as) (height s)
  where
  shift : ∀ i j → i + suc j ≡ suc (i + j)
  shift zero j = refl
  shift (suc i) j = cong suc (shift i j)

data Part : List Seal → List Seal → Set where
  empty : ∀ {a as} → Part [] (a ∷ as)
  keep : ∀ {a as bs} → Part as bs → Part (a ∷ as) (a ∷ bs)

cone : ∀ s p → Cone (ledger s)
cone s p = record
  { X = List Seal ; offer = proposal s ; Part = Part
  ; Test = P.Test ; before = profile p (height s)
  ; after = λ as → profile p (size as + height s)
  ; weakening = λ as → inclusion p (height s) (size as)
  ; burden = λ as → bill p (height s) (size as)
  ; Critical = Scaled P.Apart 1 }

count : ∀ p n → Count P.Apart (Gain (profile p n) (profile p (suc n))) (price p n)
count local = P.ports-count
count replay = P.pairs-count

gained : ∀ p n → Productive (profile p n) (profile p (suc n))
gained local = P.ports-gain
gained replay = P.pairs-gain

clears : ∀ p n → Scaled P.Apart 1 (Gain (profile p n) (profile p (suc n))) (bill p n 1)
clears p n = _×_.proj₂ (Count.exact (count p n) 1 (bill p n 1)) ≤-refl

single : Seal → List Seal
single a = a ∷ []

module Stage (s : State) (p : Policy) where
  open Select (survey s) (cone s p) public

  enough : ∀ a → Allowed s a → Enough (single a)
  enough a ok = extend (clear s) (ok , tt) (gained p (height s) , clears p (height s))

  legal : ∀ {as} → Enough as → Legal s as
  legal (extend _ ok _) = ok
  legal (settle live _ _) = ⊥-elim (no-live s live)

  idle : ¬ Enough []
  idle = alias-excluded {[]} (clear s) (λ _ h → h)

  prime : ∀ a → Allowed s a → PrimeBase (single a)
  prime a ok = (enough a ok , tt) , λ { [] empty → idle ; (_ ∷ _) (keep ()) }

  bundle : ∀ {a b as} → ¬ PrimeBase (a ∷ b ∷ as)
  bundle {a} ((e , _) , pr) =
    pr (single a) (keep empty) (enough a (_×_.proj₁ (legal e)))

  -- Covers arbitrary finite rivals, with no search cutoff.
  eligible : ∀ a → Allowed s a → Eligible (single a)
  eligible a ok = admit (complete s) (prime a ok) λ
    { [] ((e , _) , _) _ → idle e
    ; (b ∷ []) _ (_ , d) → never-self _ _ d
    ; (b ∷ c ∷ as) base _ → bundle {b} {c} {as} base }

  characterize : ∀ {as} → Eligible as → Σ Bool (λ b → as ≡ single (issue s b))
  characterize {[]} e = ⊥-elim (idle (fst (_×_.proj₁ (Eligible.prime-base e))))
  characterize {a ∷ []} e =
    fresh a , cong single (_×_.proj₁ (legal (fst (_×_.proj₁ (Eligible.prime-base e)))))
  characterize {a ∷ b ∷ as} e = ⊥-elim (bundle {a} {b} {as} (Eligible.prime-base e))

  winner : ∀ b → Eligible (single (issue s b))
  winner b = eligible _ refl

  no-halt : ¬ Halt
  no-halt h = stops-exclude-steps h _ (winner false)

always : ∀ f n p → Stage.Eligible (path f n) p (single (issue (path f n) (f n)))
always f n p = Stage.winner (path f n) p (f n)

updates : ∀ f n → integrate (path f n) (single (issue (path f n) (f n))) ≡ path f (suc n)
updates f n = refl

-- Negative control, changing only the price, not the ports.
-- After d writes, rescanning for one independent port fails
-- the fixed d-for-one threshold at every later single write.
private
  rate : ∀ d → d * 1 ≡ d
  rate zero = refl
  rate (suc d) = cong suc (rate d)
  larger : ∀ {n} → ¬ (suc n ≤ n)
  larger (s≤s p) = larger p

reject : ∀ n d → d ≤ n →
  ¬ (Scaled P.Apart d (Gain (P.Ports n) (P.Ports (suc n))) (price replay n))
reject n d p h = larger (≤-trans (_×_.proj₁ (Count.exact (P.ports-count n) d _ ) h)
                                (subst (λ k → k ≤ n) (sym (rate d)) p))
