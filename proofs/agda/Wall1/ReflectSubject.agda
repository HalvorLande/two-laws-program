{-# OPTIONS --safe --without-K #-}

-- Reduction of arbitrary well-typed stock images, followed by
-- observation at a fresh dependent telescope.
module Wall1.ReflectSubject where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
import Wall1.CompositionSyntax as C
import Wall1.ConsumerReplay as R
import Wall1.ReflectEta as E
import Wall1.SpecializeDiamond as S
import Wall1.ReflectReduction as D
open import Wall1.ReflectBackend using (Lookup; add; _×_; split; Has)
open D using (Strict; change)
open S using (_≈_; _↠_; _⇒_; Normal; meet; via; step; stop; stay; same; by-eq; back)

private variable
  V : Set
  n : Nat

private
  -- The same inversion as for Pi, now for the two projection cases.
  record SumHead (t : KTm V) : Set where
    constructor head
    field
      dom : KTm V
      cod : KTm (Lift V)
      eq : t ≡ k-sigma dom cod

  parts : ∀ {A : KTm V} {B t} → k-sigma A B ↠ t →
          Σ (SumHead t) (λ p → (A ↠ SumHead.dom p) × (B ↠ SumHead.cod p))
  parts stop = head _ _ refl , stop , stop
  parts (step (S.sig p q) r) with parts r
  ... | u , a , b = u , step p a , step q b

  split-sum : ∀ {A C : KTm V} {B D} → k-sigma A B ≈ k-sigma C D → (A ≈ C) × (B ≈ D)
  split-sum (meet _ p q) with parts p | parts q
  ... | head _ _ refl , a , b | head _ _ refl , c , d = meet _ a c , meet _ b d

  eq : ∀ {a b : KTm V} → a ⇒ b → a ≈ b
  eq p = S.forward (step p stop)

  sub : ∀ (B : KTm (Lift V)) {a b} → a ⇒ b → C.cut a B ≈ C.cut b B
  sub B p = eq (S.single (stay B) p)

-- Parallel stock reduction also changes annotations and arguments.
-- When an argument moves, transport the dependent result type. When
-- a binder moves, change its local lookup before rebuilding the term.
parallel : ∀ {L : Lookup V} {t u A} → Strict L t A → t ⇒ u → Strict L u A
parallel h S.sort = h
parallel h S.var = h
parallel h S.star = h
parallel h S.unitTy = h
parallel h S.glob = h
parallel (D.pi a b h) (S.pi p q) =
  D.pi (parallel a p) (D.context (eq p) (parallel b q)) h
parallel (D.sig a b h) (S.sig p q) =
  D.sig (parallel a p) (D.context (eq p) (parallel b q)) h
parallel (D.lam a b h) (S.lam p q) =
  D.lam (parallel a p) (D.context (eq p) (parallel b q))
    (via (back (eq (S.pi p (stay _)))) h)
parallel (D.app {B = B} f a h) (S.app p q) =
  D.app (parallel f p) (parallel a q) (via (back (sub B q)) h)
parallel (D.pair {B = B} d e a b h) (S.pair p q r) =
  D.pair (parallel d p) (via (back (eq p)) e) (parallel a q)
    (change (parallel b r) (sub B q)) h
parallel (D.first d h) (S.first p) = D.first (parallel d p) h
parallel (D.second {B = B} d h) (S.second p) =
  D.second (parallel d p) (via (back (sub B (S.first p))) h)
parallel (D.app {B = B} (D.lam _ b e) a h) (S.beta p q) with split e
... | dom , cod = change (D.cut (parallel b p) (change (parallel a q) (back dom)))
  (via (S.move (C.one _) cod) (via (back (sub B q)) h))
parallel (D.first (D.pair _ _ a _ e) h) (S.fstβ p) with split-sum e
... | dom , _ = change (parallel a p) (via dom h)
parallel (D.second {B = B} (D.pair {D} {a} {b} _ _ _ d e) h) (S.sndβ p) with split-sum e
... | _ , cod = change (parallel d p) (via (S.move (C.one a) cod)
  (via (back (sub B (S.fstβ {A = D} {u = b} (stay a)))) h))

reduce : ∀ {L : Lookup V} {t u A} → Strict L t A → t ↠ u → Strict L u A
reduce d stop = d
reduce d (step p q) = reduce (parallel d p) q

-- Subject expansion is not assumed. Conversion to a normal expression
-- gives a directed reduction to it, by the common reduct definition.
expose : ∀ {L : Lookup V} {t u A} → Strict L t A → t ≈ u → Normal u → Strict L u A
expose d (meet _ p q) n with R.stays n (S.to-stock q)
... | refl = reduce d p

fresh : ∀ {L : Lookup V} {f A B} → Strict L f (k-pi A B) →
        Strict (add L A) (k-app (C.up f) C.here) B
fresh {B = B} d = D.app (D.wk d) (D.var same same)
  (by-eq (trans (S.bridge (rename (lift-ren free) B) C.here) (R.cancel B)))

-- Apply successively before later data are chosen. The full telescope
-- is available at the final body and in its result type.
extend : Lookup V → Tel V n → Lookup (LiftN n V)
extend L tnil = L
extend L (tcons A T) = extend (add L A) T

product : Tel V n → KTm (LiftN n V) → KTm V
product tnil B = B
product (tcons A T) B = k-pi A (product T B)

opened : ∀ (T : Tel V n) {L f B} → Strict L f (product T B) →
         Strict (extend L T) (E.probe n f) B
opened tnil d = d
opened (tcons A T) d = opened T (fresh d)

-- Only the generic body is required to have a normal presentation.
-- The original map may never present itself as a lambda.
presented : ∀ (T : Tel V n) {L f B b U} → Strict L f (product T B) →
            E.probe n f ≈ b → Normal b → B ≈ U → Has (extend L T) b U
presented T d p h e = D.embed (change (expose (opened T d) p h) e)

-- Check the domain annotations only when a new closure must be typed.
-- Opening a given map above does not require this separate hypothesis.
data Formed {V : Set} (L : Lookup V) : ∀ {n} → Tel V n → Set where
  nil : Formed L tnil
  cons : ∀ {n i A} {T : Tel (Lift V) n} →
         Strict L A (k-sort i) → Formed (add L A) T → Formed L (tcons A T)

bind : ∀ {L : Lookup V} {T : Tel V n} {b B} → Formed L T →
       Strict (extend L T) b B → Strict L (E.close T b) (product T B)
bind nil d = d
bind (cons a t) d = D.lam a (bind t d) same

rebuild : ∀ {L : Lookup V} {T : Tel V n} {f B b} → Formed L T →
          Strict L f (product T B) → E.probe n f ≈ b → Normal b →
          Strict L (E.close T b) (product T B)
rebuild {T = T} h d p m = bind h (expose (opened T d) p m)
