{-# OPTIONS --safe --without-K #-}

-- What if the receiver may read the early receipt only after reindexing?
-- All answer comparisons here are modulo the one Unit computation.
module Wall1.ContextualReceipt where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (_×_; _,_; fzero; ¬_; cong; sym; trans)
open import Wall1.OpenNormalization hiding (necessary)
import Wall1.MovingNeutral as M
import Wall1.ProbeBranch as B
import Wall1.SelectorReceiver as P
import Wall1.SelectorCost as C
import Wall1.FixedNeutral as F

private
  variable
    n m k : Nat

-- At a fixed request, allow any fixed family of ground fields, even
-- infinitely many. The receiver sees only their post-change values.
module Ground {n : Nat} {I : Set} (issue : Term 1 → I → Term zero)
              (σ : Sub 1 n) (gone : image σ ≈ star) where
  old : Sub zero n
  old = images (image σ) (λ ())

  stored : Term 1 → I → Term n
  stored p i = sub old (issue p i)

  Equal : (I → Term n) → (I → Term n) → Set
  Equal a b = ∀ i → a i ≈ b i

  indistinguishable : ∀ p q → Equal (stored p) (stored q)
  indistinguishable p q i = join (B.collapse old (sound gone) (issue p i))
                             (back (B.collapse old (sound gone) (issue q i)))

  -- The same late operation and mark are available in each run.
  Works : Set
  Works = Σ ((I → Term n) → Term n) λ read →
            (∀ a b → Equal a b → read a ≈ read b) ×
            (∀ p → read (stored p) ≈ sub σ p)

  Trivial : Set
  Trivial = apply (body σ fzero) star star ≈ star

  only : Works → Trivial
  only (read , ext , ok) =
    join (back (ok B.probe)) (join (ext _ _ (indistinguishable B.probe star)) (ok star))

  enough : Trivial → Works
  enough h = (λ _ → star) , (λ _ _ _ → same) , all
    where
    all : ∀ p → star ≈ sub σ p
    all star = same
    all z = back gone
    all (R a t) = join (back (beta star)) (under (all a) (all t))
    all (ask fzero a b) = join (back h) (respects (body σ fzero) (all a) (all b))

-- Erase the OLD mark, then let a LATE body return a fresh neutral.
-- Erasing a common target mark after fixing the operation would be
-- a different experiment.
fresh : Sub 1 zero
fresh = images star (λ _ → neutral)

ground-fails : ∀ {I : Set} (issue : Term 1 → I → Term zero) →
               ¬ (Ground.Works issue fresh same)
ground-fails issue h with sound (Ground.only issue fresh same h)
... | ()

-- A single local argument survives. All code bodies ignore their
-- second formal parameter, every ambient selector and the ambient mark.
local : Term zero → Body n
local star = point
local z = first
local (R a t) = rec (local a) (local t)

code : Term 1 → Body n
code p = local (sub M.Simple.code p)

at : Term n → Sub zero n
at x = images x (λ ())

local-law : ∀ (τ : Sub n m) t x y →
  apply (replace τ (local t)) x y ≡ sub (at x) t
local-law τ star x y = refl
local-law τ z x y = refl
local-law τ (R a t) x y rewrite local-law τ a x y | local-law τ t x y = refl

private
  embedded-map : ∀ (τ : Sub n m) t → replace τ (embed t) ≡ embed (sub τ t)
  embedded-map τ star = refl
  embedded-map τ z = refl
  embedded-map τ (R a t) rewrite embedded-map τ a | embedded-map τ t = refl
  embedded-map τ (ask i p q) rewrite embedded-map τ p | embedded-map τ q =
    fill-embed (body τ i) (sub τ p) (sub τ q)
    where
    fill-embed : ∀ (b : Body m) x y → fill b (embed x) (embed y) ≡ embed (apply b x y)
    fill-embed first x y = refl
    fill-embed second x y = refl
    fill-embed point x y = refl
    fill-embed neutral x y = refl
    fill-embed (rec a t) x y rewrite fill-embed a x y | fill-embed t x y = refl
    fill-embed (call j a t) x y rewrite fill-embed a x y | fill-embed t x y = refl

  untouched : ∀ (t : Term n) x y → fill (embed t) x y ≡ embed t
  untouched star x y = refl
  untouched z x y = refl
  untouched (R a t) x y rewrite untouched a x y | untouched t x y = refl
  untouched (ask i p q) x y rewrite untouched p x y | untouched q x y = refl

  twice : ∀ (b : Body n) u v x y →
    fill (fill b u v) x y ≡ fill b (fill u x y) (fill v x y)
  twice first u v x y = refl
  twice second u v x y = refl
  twice point u v x y = refl
  twice neutral u v x y = refl
  twice (rec a t) u v x y rewrite twice a u v x y | twice t u v x y = refl
  twice (call i a t) u v x y rewrite twice a u v x y | twice t u v x y = refl

  through : ∀ (τ : Sub n m) b x y →
    replace τ (fill b x y) ≡ fill (replace τ b) (replace τ x) (replace τ y)
  through τ first x y = refl
  through τ second x y = refl
  through τ point x y = refl
  through τ neutral x y = sym (untouched (image τ) _ _)
  through τ (rec a t) x y rewrite through τ a x y | through τ t x y = refl
  through τ (call i a t) x y rewrite through τ a x y | through τ t x y =
    sym (twice (body τ i) (replace τ a) (replace τ t) (replace τ x) (replace τ y))

body-composes : ∀ (σ : Sub n m) (τ : Sub m k) b →
                replace τ (replace σ b) ≡ replace (compose σ τ) b
body-composes σ τ first = refl
body-composes σ τ second = refl
body-composes σ τ point = refl
body-composes σ τ neutral = embedded-map τ (image σ)
body-composes σ τ (rec a t) rewrite body-composes σ τ a | body-composes σ τ t = refl
body-composes σ τ (call i a t) rewrite through τ (body σ i) (replace σ a) (replace σ t)
  | body-composes σ τ a | body-composes σ τ t = refl

-- This is a condition on an admissible representative. The reader
-- takes neither its proof nor the original p as input.
Carries : Body n → Term 1 → Set
Carries {n} b p = ∀ {m} (τ : Sub n m) x y →
                  apply (replace τ b) x y ≈ sub (at x) (sub M.Simple.code p)

issued : ∀ p → Carries {n} (code p) p
issued p τ x y = identical (local-law τ (sub M.Simple.code p) x y)

moves : ∀ (σ : Sub n m) {b p} → Carries b p → Carries (replace σ b) p
moves σ {b} h τ x y rewrite body-composes σ τ b = h (compose σ τ) x y

erase : Sub n zero
erase = images star (λ _ → point)

read : Body n → Term 1
read b = M.Simple.decode 1 (nf (apply (replace erase b) z star))

home : ∀ (t : Term zero) → sub (at z) t ≡ t
home star = refl
home z = refl
home (R a t) rewrite home a | home t = refl

recovers : ∀ {b : Body n} {p} → Carries b p → read b ≡ nf p
recovers {b = b} {p} h = trans (cong (M.Simple.decode 1) (sound (h erase z star)))
    (trans (cong (λ t → M.Simple.decode 1 (nf t)) (home (sub M.Simple.code p)))
           (M.Simple.recover p))

prepare : Body n → P.Plan
prepare b = P.issue (read b)

-- Only the first-order field is inspected. The late operation is
-- subsequently called through the opaque plan interface.
correct : ∀ {b : Body n} {p} → Carries b p → (σ : Sub 1 m) →
          P.terminal σ (prepare b) ≈ sub σ p
correct {b = b} {p} h σ = join (P.always (read b) σ)
    (along σ (join (identical (recovers {b = b} {p} h)) (back (reduces p))))

optimal : ∀ {b : Body n} {p} → Carries b p → P.budget (prepare b) ≡ C.cost p
optimal {b = b} {p} h = trans (P.optimal (read b))
    (C.invariant (join (identical (recovers {b = b} {p} h)) (back (reduces p))))

-- The largest domain on which THIS reader keeps the same decoded
-- meaning under arbitrary changes to the receipt context. Late requests
-- may be chosen independently after the change.
Stable : Body n → Set
Stable {n} b = ∀ {m} (σ : Sub n m) → read (replace σ b) ≈ read b

preserved : ∀ (b : Body n) → Stable b → (σ : Sub n m) → Stable (replace σ b)
preserved b h σ τ rewrite body-composes σ τ b = join (h (compose σ τ)) (back (h σ))

-- Every concrete selector-free body qualifies, even with ambient z,
-- both formal arguments, or a spelling outside the encoder's image.
private
  concrete : (σ : Sub zero zero) → image σ ≈ star → (b : Body zero) →
    apply (replace σ b) z star ≈ apply (replace erase b) z star
  concrete σ h first = same
  concrete σ h second = same
  concrete σ h point = same
  concrete σ h neutral = join (identical (embedded (image σ) z star)) h
  concrete σ h (rec a t) = under (concrete σ h a) (concrete σ h t)

all-early : (b : Body zero) → Stable b
all-early b σ rewrite body-composes σ erase b =
  identical (cong (M.Simple.decode 1)
    (sound (concrete (compose σ erase) (gone (image σ)) b)))
  where
  gone : ∀ {j} (t : Term j) → sub erase t ≈ star
  gone star = same
  gone z = same
  gone (R a t) = join (under (gone a) (gone t)) (beta star)
  gone (ask i a t) = same

-- Two independent requests suffice to characterize this domain.
agrees : ∀ (b : Body n) → Stable b → (σ : Sub n m) (τ : Sub 1 k) →
  P.terminal τ (prepare (replace σ b)) ≈ sub τ (read b)
agrees b h σ τ = join (P.always (read (replace σ b)) τ) (along τ (h σ))

detect : (b : Body n) →
         (∀ {m} (σ : Sub n m) → P.Matches (read b) (prepare (replace σ b))) →
         Stable b
detect b h σ = join (back (P.attains (read (replace σ b))))
                    (P.generic (read b) (prepare (replace σ b)) (h σ))

-- An independently variable early premise need not be in this domain.
placeholder : Body 1
placeholder = call fzero first second

missing : ¬ Stable placeholder
missing h with sound (h (images star (λ _ → code {zero} z)))
... | ()

-- Using an actual late operation in the SAME world commutes with
-- further substitution. No premise about the implementation of that
-- operation is inspected by the reader.
natural : ∀ (b : Body n) → Stable b → (σ : Sub 1 n) (τ : Sub n m) →
  sub τ (P.terminal σ (prepare b)) ≈
    P.terminal (compose σ τ) (prepare (replace τ b))
natural b h σ τ = join (along τ (P.always (read b) σ))
    (join (identical (composes σ τ (read b))) (back (agrees b h τ (compose σ τ))))

-- A separate question: can the verifier trust that an untrusted
-- body computes the answers owed by the *old* source? Only a trusted
-- export and the proposed body are available after the old z is lost.
module Verification where
  forget : Sub 1 1
  forget = images star (λ i → call i first second)

  residual : Term 1 → Term 1
  residual p = nf (sub forget p)

  -- After forgetting, even one fixed fresh test reflects all remaining
  -- distinctions. Its own neutral did not occur in the erased fields.
  probe : Sub 1 zero
  probe = compose forget M.Simple.code

  reflects : ∀ p q → sub probe p ≈ sub probe q → residual p ≡ residual q
  reflects p q e = sound (M.Simple.separates (sub forget p) (sub forget q)
    (join (identical (composes forget M.Simple.code p))
      (join e (back (identical (composes forget M.Simple.code q))))))

  covers : ∀ p q → residual p ≡ residual q → (τ : Sub 1 n) →
           sub (compose forget τ) p ≈ sub (compose forget τ) q
  covers p q e τ = join (back (identical (composes forget τ p)))
    (join (along τ (complete (sub forget p) (sub forget q) e))
          (identical (composes forget τ q)))

  -- The checking relation need not be deterministic or decidable.
  -- It must accept the honest body. Every accepted body must deliver
  -- the answer owed at this one fixed request. No bound on proof size.
  module Lower {D : Set} (save : Term 1 → D) (Accept : D → Body zero → Set)
               (honest : ∀ p → Accept (save p) (code p))
               (safe : ∀ p b → Accept (save p) b →
                       P.terminal probe (prepare b) ≈ sub probe p) where
    necessary : ∀ p q → save p ≡ save q → residual p ≡ residual q
    necessary p q e = reflects p q
      (join (back (safe p (code q) (transport e (honest q))))
            (safe q (code q) (honest q)))
      where
      transport : ∀ {a b r} → a ≡ b → Accept b r → Accept a r
      transport refl h = h

    distinguishes : ¬ (save star ≡ save B.probe)
    distinguishes h with necessary star B.probe h
    ... | ()

  -- The matching upper bound checks a finite normal form, allowing
  -- a different spelling or even a different pre-erasure source.
  Check : Term 1 → Body zero → Set
  Check key b = residual (read b) ≡ key

  honest : ∀ p → Check (residual p) (code p)
  honest p = sound (along forget (join
    (identical (recovers {b = code {zero} p} {p} (issued p))) (back (reduces p))))

  accept : ∀ p b → Check (residual p) b → (τ : Sub 1 n) →
           P.terminal (compose forget τ) (prepare b) ≈ sub (compose forget τ) p
  accept p b h τ = join (P.always (read b) (compose forget τ)) (covers (read b) p h τ)

  -- This check is complete for semantic agreement at the single
  -- fresh test, even when the proposed body lies outside the image.
  exact : ∀ p b → P.terminal probe (prepare b) ≈ sub probe p →
          Check (residual p) b
  exact p b h = reflects (read b) p (join (back (P.always (read b) probe)) h)

  merged : residual star ≡ residual z
  merged = refl

  separates : ¬ (residual star ≡ residual B.probe)
  separates ()
