{-# OPTIONS --safe --without-K #-}

-- Joint tests for n binary selectors on P(*). The row may keep
-- a selector neutral or replace it by an arbitrary public body.
-- If every row misses at least one input somewhere, the same hidden
-- term passes all tests, even against a single fixed public control.
module Wall1.CoverJoint where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectFixed using (Public; extend; name; feed)
open import Wall1.ReflectSelector using (Outside)
open import Wall1.ReflectAssignment using (app-cong)
open import Wall1.CoverBody using (Both)
open import Wall1.CoverErase using (Index; here; there; Erases; decide; module Erase)
open import Wall1.CoverForward using (Allowed; Presented)
open import Wall1.CoverGuard using (Safe; point-data; preserve; reflect)
open import Wall1.CoverImage using (Run)
import Wall1.CoverImage as I
import Wall1.CoverForward as F
import Wall1.ReflectFixed as Q
import Wall1.ReflectReduction as D
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeDiamond as R
open R using (_≈_; Normal; same)

-- No fixed positive lower bound on either dimension of a panel.
private
  all-or-witness : ∀ {k} {A B : Index k → Set} → (∀ i → A i ⊎ B i) →
    (∀ i → A i) ⊎ Σ _ (λ i → B i)
  all-or-witness {zero} d = inl (λ ())
  all-or-witness {suc k} {A} {B} d with d here
  ... | inr b = inr (here , b)
  ... | inl a with all-or-witness {k} {λ i → A (there i)} {λ i → B (there i)}
                     (λ i → d (there i))
  ...   | inl tail = inl (λ { here → a ; (there i) → tail i })
  ...   | inr (i , b) = inr (there i , b)

module Data (n : Nat) where
  data Slot : Set where
    P v w : Slot
    S : Index n → Slot
    z b : Slot

  ar : Slot → Nat
  ar P = 1
  ar (S i) = 2
  ar _ = 0

  base = k-app (k-var P) k-unit
  selector = k-pi base (k-pi (C.up base) (C.up (C.up base)))

  type-of : Slot → KTm Slot
  type-of P = k-pi k-unit-ty (k-sort 0)
  type-of v = base
  type-of w = base
  type-of (S i) = selector
  type-of z = k-unit-ty
  type-of b = k-app (k-var P) (k-var z)

  L : Slot → KTm Slot → Set
  L x A = type-of x ≡ A

  ref : ∀ x → D.Strict L (k-var x) (type-of x)
  ref x = D.var refl same

  -- The function-valued motive from the return example, in the
  -- enlarged context. No selector occurs inside the hidden payload.
  arrow = k-pi (k-app (k-var (free P)) (k-var bound)) (C.up (C.up base))
  motive = k-lam k-unit-ty arrow
  identity = k-lam base (k-var bound)
  hidden = k-app (K.use motive identity (k-var z)) (k-var b)

  payload : D.Strict L hidden base
  payload = D.app
    (D.app (D.app (D.app (D.global same) family same) method same) (ref z)
      (R.forward (R.step (R.beta (R.stay _) R.var) R.stop)))
    (ref b) same
    where
    formed : D.Strict L base (k-sort 0)
    formed = D.app (ref P) (D.point same) same

    family : D.Strict L motive (type-of P)
    family = D.lam (D.owner same)
      (D.pi (D.app (D.wk (ref P)) (D.var same same) same)
            (D.wk (D.wk formed)) same) same

    method : D.Strict L identity (k-app motive k-unit)
    method = D.lam formed (D.var same same) (R.back
      (R.forward (R.step (R.beta (R.stay _) R.star) R.stop)))

  hidden-normal : Normal hidden
  hidden-normal (K.ap₂ ())
  hidden-normal (K.ap₁ (K.ap₂ ()))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ (K.ap₁ ())))))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ (K.ap₂ ())))))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ ()))))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₁ ()))))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ())))))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.pi₁ (K.ap₁ ())))))))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.pi₁ (K.ap₂ ())))))))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.pi₂ (K.ap₁ ())))))))
  hidden-normal (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.pi₂ (K.ap₂ ())))))))

  hidden-bad : Public ar 0 hidden → K.Empty
  hidden-bad (feed (feed (feed (feed () _) _) _) _)

  select : Index n → KTm Slot → KTm Slot → KTm Slot
  select i a d = k-app (k-app (k-var (S i)) a) d

  -- A right turn followed by a left turn at each selector. The path
  -- visits both input positions of every selector exactly once.
  wrap : ∀ {k} → (Index k → Index n) → KTm Slot → KTm Slot
  wrap {zero} j x = x
  wrap {suc k} j x =
    select (j here) (k-var v) (select (j here) (wrap (j ∘ there) x) (k-var w))

  long = wrap id hidden
  mask = wrap id (k-var v)

  private
    select-ok : ∀ i {a d} → D.Strict L a base → D.Strict L d base →
                D.Strict L (select i a d) base
    select-ok i a d = D.app (D.app (ref (S i)) a same) d same

    wrap-ok : ∀ {k} (j : Index k → Index n) {x} →
              D.Strict L x base → D.Strict L (wrap j x) base
    wrap-ok {zero} j h = h
    wrap-ok {suc k} j h = select-ok (j here) (ref v)
      (select-ok (j here) (wrap-ok (j ∘ there) h) (ref w))

    select-normal : ∀ i {a d} → Normal a → Normal d → Normal (select i a d)
    select-normal i h k (K.ap₁ (K.ap₁ ()))
    select-normal i h k (K.ap₁ (K.ap₂ p)) = h p
    select-normal i h k (K.ap₂ p) = k p

    normal : ∀ {k} (j : Index k → Index n) → Normal (wrap j hidden)
    normal {zero} j = hidden-normal
    normal {suc k} j = select-normal (j here) (λ ())
      (select-normal (j here) (normal (j ∘ there)) (λ ()))

    bad : ∀ {k} (j : Index k → Index n) → Public ar 0 (wrap j hidden) → K.Empty
    bad {zero} j h = hidden-bad h
    bad {suc k} j (feed _ (feed (feed _ h) _)) = bad (j ∘ there) h

    good : ∀ {k} (j : Index k → Index n) → Public ar 0 (wrap j (k-var v))
    good {zero} j = name v
    good {suc k} j = feed (feed (name (S (j here))) (name v))
      (feed (feed (name (S (j here))) (good (j ∘ there))) (name w))

  long-checks : D.Strict L long base
  long-checks = wrap-ok id payload

  mask-checks : D.Strict L mask base
  mask-checks = wrap-ok id (ref v)

  visible : Public ar 0 mask
  visible = good id

  invisible : Outside ar long
  invisible p e with R.unique (normal id) (Q.normal p) e
  ... | refl = bad id p

  different : long ≈ mask → K.Empty
  different = invisible visible

  -- Replacement terms can mention any permanent name, including the
  -- target copies of selector names. No recursive expansion is used.
  Template = KTm (Lift (Lift Slot))
  Body = Public (extend (extend ar)) 0

  data Entry : Set where
    retain : Entry
    supply : Template → Entry

  data Valid : Entry → Set where
    neutral : Valid retain
    body : ∀ {T} → Body T → Valid (supply T)

  data Covered : Entry → Set where
    kept : Covered retain
    both : ∀ {T} → Both ar T → Covered (supply T)

  data Missing : Entry → Set where
    absent : ∀ {T} → Body T → Erases T → Missing (supply T)

  classify : ∀ {e} → Valid e → Covered e ⊎ Missing e
  classify neutral = inl kept
  classify (body p) with decide p
  ... | inl h = inl (both h)
  ... | inr h = inr (absent p h)

  Row = Index n → Entry

  image : Index n → Entry → KTm Slot
  image i retain = k-var (S i)
  image i (supply T) = k-lam base (k-lam (C.up base) T)

  install : Row → Sub Slot Slot
  install r (S i) = image i (r i)
  install r x = k-var x

  Admitted Covers : Row → Set
  Admitted r = ∀ i → Valid (r i)
  Covers r = ∀ i → Covered (r i)

  Misses : Row → Set
  Misses r = Σ _ (λ i → Missing (r i))

  classify-row : ∀ {r} → Admitted r → Covers r ⊎ Misses r
  classify-row {r} p = all-or-witness {n} {λ i → Covered (r i)} {λ i → Missing (r i)}
    (λ i → classify (p i))

  -- Shape tests alone need no typing of λ-images. If all supplied
  -- implementations check, the row is a typed simultaneous map.
  typed : ∀ {r} → (∀ i → D.Strict L (image i (r i)) selector) → D.Typed L L (install r)
  typed h {P} refl = ref P
  typed h {v} refl = ref v
  typed h {w} refl = ref w
  typed h {S i} refl = h i
  typed h {z} refl = ref z
  typed h {b} refl = ref b

  allowed : ∀ {r} → Admitted r → Allowed ar (install r)
  allowed h P = F.keep
  allowed h v = F.keep
  allowed h w = F.keep
  allowed {r} h (S i) with r i | h i
  ... | retain | neutral = F.keep
  ... | supply T | body p = F.replace refl p
  allowed h z = F.keep
  allowed h b = F.keep

  private
    mark : Slot → Set
    mark x = Σ _ (λ i → x ≡ S i)

    safe : Safe L mark id
    safe .(S i) (i , refl) = point-data {L = L} {x = S i} {A = base} {B = C.up base} {p = P}
      (λ { refl → same })

    run : ∀ {r} → Covers r → Run ar mark (install r)
    run h P = I.keep
    run h v = I.keep
    run h w = I.keep
    run {r} h (S i) with r i | h i
    ... | retain | kept = I.keep
    ... | supply T | both p = I.change (i , refl) refl p
    run h z = I.keep
    run h b = I.keep

  reflects : ∀ {r t A} → Covers r → D.Strict L t A →
             Presented ar (subst (install r) t) → Presented ar t
  reflects {r} {t} h d = reflect {σ = install r} {t = t} safe (run {r} h) d

  private
    -- Every common outer operation preserves a comparison. An
    -- erasing operation also produces one from unrelated inners.
    through : ∀ {k} (j : Index k → Index n) (r : Row) (i : Index k) →
      Missing (r (j i)) →
      subst (install r) (wrap j hidden) ≈ subst (install r) (wrap j (k-var v))
    through {zero} j r ()
    through {suc k} j r here h with r (j here) | h
    ... | supply T | absent p (inl miss) =
      app-cong same (Erase.first {A = base} {C.up base} p miss _ _ _)
    ... | supply T | absent p (inr miss) =
      Erase.second {A = base} {C.up base} p miss _ _ _
    through {suc k} j r (there i) h =
      app-cong same (app-cong (app-cong same (through (j ∘ there) r i h)) same)

  concealed : ∀ {r} → Misses r → subst (install r) long ≈ subst (install r) mask
  concealed {r} (i , h) = through id r i h

  delivered : ∀ {r} → Admitted r → Misses r → Presented ar (subst (install r) long)
  delivered {r} p h with F.forward (allowed {r} p) visible
  ... | u , q , k = u , q , via′
    where
    via′ : subst (install r) long ≈ u
    via′ = R.via (concealed {r} h) k

  module Panel {J : Set} (test : J → Row) (valid : ∀ j → Admitted (test j)) where
    Reflects = ∀ {t T} → D.Strict L t T →
      (∀ j → Presented ar (subst (install (test j)) t)) → Presented ar t

    forward : ∀ {t} → Presented ar t → ∀ j → Presented ar (subst (install (test j)) t)
    forward {t} p j = preserve {σ = install (test j)} {t = t} (allowed {test j} (valid j)) p

    sufficient : Σ J (λ j → Covers (test j)) → Reflects
    sufficient (j , h) d seen = reflects {r = test j} h d (seen j)

    fails : (∀ j → Misses (test j)) → Reflects → K.Empty
    fails miss h with h long-checks (λ j → delivered {test j} (valid j) (miss j))
    ... | u , p , e = invisible p e

  module Finite {m : Nat} (test : Index m → Row) (valid : ∀ j → Admitted (test j)) where
    open Panel test valid public

    necessary : Reflects → Σ _ (λ j → Covers (test j))
    necessary h with all-or-witness {m} {λ j → Misses (test j)} {λ j → Covers (test j)}
      (λ j → swap (classify-row {test j} (valid j)))
      where
      swap : ∀ {A B : Set} → A ⊎ B → B ⊎ A
      swap (inl a) = inr a
      swap (inr d) = inl d
    ... | inr ok = ok
    ... | inl miss with fails miss h
    ...   | ()
