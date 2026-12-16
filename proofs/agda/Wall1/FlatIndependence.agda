{-# OPTIONS --safe --without-K #-}

module Wall1.FlatIndependence where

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
import Wall1.FlatReplay as R
import Wall1.FlatCapacity as B
import Wall1.FlatResidual as L
import Wall1.FlatStress as S
import Wall1.FlatTransport as V
import Wall1.FlatRecurrence as A
open import Wall1.Marginal using (Gain)

-- Joint replay by the restricted ground operations. These are
-- obligations on an implementation, not fields declaring milestones
-- forbidden or asserting that a particular limit is never reached.
record Replay (s : State) : Set where
  field
    contracts : (k : Contract) → Served s k
    control : ∀ p as → (R.decide s as ≡ true → Stage.Eligible s p as) ×
                       (Stage.Eligible s p as → R.decide s as ≡ true)
    slots : ∀ w q → P.Pairs (height s) q →
      Σ (T.Code (height s)) (λ A → Σ (T.El A) λ v →
        Σ (T.El A → Bool) λ show → show v ≡ answer s w q)
    -- The evaluator itself is an open ground expression with
    -- two separate input wires for a stored unary table.
    report : ∀ t x →
      R.eval R.mux (R.trial (T.run t false) (T.run t true) x) ≡ T.run t x

direct : ∀ s → Replay s
direct s = record
  { contracts = fulfil s ; slots = typed s ; report = R.execute
  ; control = λ p as → R.positive s p as , R.negative s p as }

-- Any deletion-sound trigger for the listed uses must be false.
-- It is substantive that one replay works with all four absent.
-- A policy demanding extra clients is outside this implication.
deletion : (Active : State → Set) → (∀ s → Active s → ¬ Replay s) →
           ∀ s → ¬ Active s
deletion Active sound s trigger = sound s trigger (direct s)

-- The stored outcome of an actual write can be read again via
-- its new port. Use a probe consisting entirely of true cells.
private
  ones : Nat → Bool
  ones _ = true

  eq-true : ∀ b → T.test b true ≡ b
  eq-true true = refl
  eq-true false = refl

read-new : ∀ s x →
  answer (push s x) (P.take (suc (height s)) ones) (height s , height s) ≡ x
read-new s x = trans (P.singleton (height s) (port (push s x) w))
  (trans (cong (T.test (M.stored (log (push s x)) (height s)))
               (P.prefix (suc (height s)) ones (height s) ≤-refl))
         (trans (eq-true _) (M.puts s x)))
  where w = P.take (suc (height s)) ones

-- The fresh service cannot be old computation in disguise even
-- at the actual successor register, for either branch.
fresh-service : ∀ s x →
  Σ Word (λ u → Σ Word λ v →
    P.Same (height s) (port (push s x) u) (port (push s x) v) ×
      ¬ (answer (push s x) u (height s , height s)
        ≡ answer (push s x) v (height s , height s)))
fresh-service s x with P.finite-loss (height s) (M.stored (log (push s x)))
  (P.ports-pairs _ (P.frontier (height s)))
... | u , v , _ , _ , old , apart =
  u , v , (λ i p → trans (matches t u i) (trans (old i p) (sym (matches t v i)))) ,
  λ e → apart (trans (sym (sound t u q available)) (trans e (sound t v q available)))
  where
  t = push s x
  q = height s , height s
  available : P.Pairs (height t) q
  available rewrite strict s x = ≤-refl , ≤-refl

record Step (s : State) (x : Bool) (t : State) : Set where
  field
    licensed : ∀ p → Stage.Eligible s p (single (issue s x))
    happens : integrate s (single (issue s x)) ≡ t
    old-kept : pop (log t) ≡ log s
    higher : height t ≡ suc (height s)
    never-live : ¬ Agenda.Live (ledger t)
    usable : Replay t
    measured : ∀ p → Count P.Apart (Gain (profile p (height s)) (profile p (height t)))
                                  (price p (height s))
    permanent-choice : ∀ y → ¬ (x ≡ y) → ∀ b → ¬ Allowed t (issue (push s y) b)
    -- At the ACTUAL successor stage, no small carrier can supply
    -- even the four Boolean functions or the four point pairs.
    no-pi : ¬ (T.Products (height t))
    no-sigma : ¬ (T.Sums (height t))
    fixed : ∀ (A : T.Code (height t)) (u : T.El A) (p : u ≡ u) → p ≡ refl

private
  next-tip : ∀ s x → head (log (push s x)) ≡ x
  next-tip s x rewrite written s x = refl

  different : ∀ s x y → ¬ (x ≡ y) → ∀ b → ¬ Allowed (push s x) (issue (push s y) b)
  different s x y apart b permission =
    apart (trans (sym (next-tip s x)) (trans (sym (cong tip permission)) (next-tip s y)))

  rate : ∀ s x p →
    Count P.Apart (Gain (profile p (height s)) (profile p (height (push s x))))
                  (price p (height s))
  rate s x p rewrite strict s x = count p (height s)

step : ∀ s x → Step s x (push s x)
step s x = record
  { licensed = λ p → Stage.winner s p x
  ; happens = refl ; old-kept = cong pop (written s x) ; higher = strict s x
  ; never-live = no-live _ ; usable = direct _ ; measured = rate s x
  ; permanent-choice = different s x
  ; no-pi = subst (λ n → ¬ (T.Products n)) (sym (strict s x)) T.no-product
  ; no-sigma = subst (λ n → ¬ (T.Sums n)) (sym (strict s x)) T.no-sum
  ; fixed = λ A u p → T.paths A u u p refl }

-- One coherent infinite sequence, not just arbitrarily long
-- separately chosen finite runs. All bit streams are allowed.
record History (f : Nat → Bool) : Set where
  field
    initial : path f 0 ≡ root
    finite : ∀ n → height (path f n) ≡ n
    certified : ∀ n → load (log (path f n)) ≡ path f n
    continues : ∀ n → Step (path f n) (f n) (path f (suc n))
    revisited : ∀ n i → i < n → Σ Nat λ m →
      (n ≤ m) × (A.Stream.pos f m ≡ suc i) ×
      (∀ a → Allowed (path f m) a → audit a ≡ f i)
    hardware : ∀ n → M.Heads (path f n)

independence : ∀ f → History f
independence f = record
  { initial = refl ; finite = depth f ; certified = reachable f
  ; continues = λ n → step (path f n) (f n)
  ; revisited = A.Stream.binding f
  ; hardware = λ n → subst M.Heads (reachable f n) (M.placement (log (path f n))) }

-- Hide the two claims AND the chosen bit. A reader sees just a
-- single Boolean outcome of the seal (agreement of both inputs
-- with true). Every event can be silent. Whether the joint test
-- can succeed is constrained by a specific arbitrarily old bit.
flash : Seal → Bool
flash (seal _ true x) = x
flash (seal _ false _) = false

Visible : State → Policy → Bool → Set
Visible s p y = Σ Seal λ a → Stage.Eligible s p (single a) × (flash a ≡ y)

quiet : ∀ s p → Visible s p false
quiet s p = issue s false , Stage.winner s p false , off (head (log s)) (head (cursor s))
  where
  off : ∀ t u → flash (seal t u false) ≡ false
  off _ false = refl
  off _ true = refl

private
  position : ∀ f g m → A.Stream.pos f m ≡ A.Stream.pos g m
  position f g m =
    trans (sym (cong rank (reachable f m)))
      (trans (L.sync {h = log (path f m)} {k = log (path g m)}
                     (trans (depth f m) (sym (depth g m))))
             (cong rank (reachable g m)))
    where
    rank : State → Nat
    rank s = size (cursor s)

  reading : ∀ f m i → i < m → A.Stream.pos f m ≡ suc i →
            head (cursor (path f m)) ≡ f i
  reading f m i lt pos = trans (sym (M.address rooted))
    (trans (cong (M.cell (log s)) pos) (A.Stream.record-at f m i lt))
    where
    s = path f m
    rooted : Suffix (cursor s) (log s)
    rooted = subst (λ t → Suffix (cursor t) (log t)) (reachable f m) (backed (log s))

  enabled : ∀ s p → head (cursor s) ≡ true → Visible s p true
  enabled s p e = issue s true , Stage.winner s p true ,
    cong (λ u → flash (seal (head (log s)) u true)) e

  required : ∀ s p → Visible s p true → head (cursor s) ≡ true
  required s p (a , ok , on) =
    trans (sym (cong audit permitted)) (need a on)
    where
    open Stage s p
    permitted : Allowed s a
    permitted = _×_.proj₁ (legal (fst (_×_.proj₁ (Eligible.prime-base ok))))
    need : ∀ a → flash a ≡ true → audit a ≡ true
    need (seal _ true _) _ = refl

-- Crucial quantifier order: one time works on ALL possible paths.
-- Earlier silent flashes, if required, can always be arranged by
-- choosing false until that time. Neither policy changes the menu.
shared-window : ∀ n i → i < n → Σ Nat λ m → (n ≤ m) ×
  (∀ f p → (Visible (path f m) p true → f i ≡ true) ×
           (f i ≡ true → Visible (path f m) p true))
shared-window n i lt with A.Stream.visits ones n i lt
... | m , late , visit = m , late , λ f p →
  (λ yes → trans (sym (readAt f)) (required (path f m) p yes)) ,
  (λ e → enabled (path f m) p (trans (readAt f) e))
  where
  readAt : ∀ f → head (cursor (path f m)) ≡ f i
  readAt f = reading f m i (≤-trans lt late) (trans (position f ones m) visit)
