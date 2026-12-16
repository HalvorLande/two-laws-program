{-# OPTIONS --safe --without-K #-}

-- The universal erasure witness of CoverErase applies to every
-- stock-checked public body written with P,v,w and inputs x,y.
module Wall1.CoverPrefixPanel where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.CoverBody using (Uses; hit; left; right; below)
open import Wall1.CoverPrefix using (Name; P; v; w; x; y; prefix; ar; A; weight; count; exactly-one)
open import Wall1.ReflectBackend using (_×_; add)
open import Wall1.ReflectFixed using (Public; extend)
open import Wall1.SpecializeDiamond using (_≈_; same; via)
import Wall1.CoverErase as E
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.ReflectFixed as F
import Wall1.ReflectReduction as D
import Wall1.ReflectSelector as S
import Wall1.SpecializeDiamond as R

private variable
  V W : Set
  n : Nat
  α ω : V → Nat
  t : KTm V
  i j : V

private
  zero-left : ∀ {a b} → a + b ≡ 0 → a ≡ 0
  zero-left {zero} _ = refl
  zero-left {suc _} ()

  zero-right : ∀ {a b} → a + b ≡ 0 → b ≡ 0
  zero-right {zero} e = e
  zero-right {suc _} ()

  split : ∀ a b → a + b ≡ 1 → ((a ≡ 0) × (b ≡ 1)) ⊎ ((a ≡ 1) × (b ≡ 0))
  split zero b e = inl (refl , e)
  split (suc zero) .zero refl = inr (refl , refl)
  split (suc (suc _)) b ()

  none : ω i ≡ 1 → count ω t ≡ 0 → Uses i t → K.Empty
  none p q hit with trans (sym p) q
  ... | ()
  none {ω = ω} p q (left {a = a} u) = none p (zero-left {b = count ω a} q) u
  none {ω = ω} p q (right {f = f} u) = none p (zero-right {a = count ω f} q) u
  none {ω = ω} p q (below {A} u) =
    none {ω = extend ω} p (zero-right {a = count ω A} q) u

  Separate : V → V → Set
  Separate {V} i j = ∀ (a : V) → (a ≡ i → K.Empty) ⊎ (a ≡ j → K.Empty)

  above : Separate i j → Separate (free i) (free j)
  above d bound = inl (λ ())
  above d (free a) with d a
  ... | inl h = inl (λ { refl → h refl })
  ... | inr h = inr (λ { refl → h refl })

  miss : Separate i j → ω i ≡ 1 → ω j ≡ 1 → Public α n t → count ω t ≡ 1 →
         (Uses i t → K.Empty) ⊎ (Uses j t → K.Empty)
  miss d p q F.level ()
  miss d p q F.star ()
  miss d p q F.unit ()
  miss d p q (F.name k) _ with d k
  ... | inl h = inl (λ { hit → h refl })
  ... | inr h = inr (λ { hit → h refl })
  miss {ω = ω} d p q (F.motive m) e with miss {ω = extend ω} (above d) p q m e
  ... | inl h = inl (λ { (left ()) ; (right (below u)) → h u })
  ... | inr h = inr (λ { (left ()) ; (right (below u)) → h u })
  miss {ω = ω} d p q (F.feed {f = f} {a = a} b c) e
    with split (count ω f) (count ω a) e
  ... | inl (z , o) with miss {ω = ω} d p q c o
  ...   | inl h = inl (λ { (left u) → none p z u ; (right u) → h u })
  ...   | inr h = inr (λ { (left u) → none q z u ; (right u) → h u })
  miss {ω = ω} d p q (F.feed b c) e | inr (o , z) with miss {ω = ω} d p q b o
  ...   | inl h = inl (λ { (left u) → h u ; (right u) → none p z u })
  ...   | inr h = inr (λ { (left u) → h u ; (right u) → none q z u })

  recount : ∀ {δ : W → Nat} {ρ : V → W} → (∀ a → δ (ρ a) ≡ ω a) →
            Public α n t → count δ (rename ρ t) ≡ count ω t
  recount h F.level = refl
  recount h F.unit = refl
  recount h F.star = refl
  recount h (F.name a) = h a
  recount {ω = ω} {δ = δ} {ρ} h (F.motive m) =
    recount {ω = extend ω} {δ = extend δ} {lift-ren ρ}
      (λ { bound → refl ; (free a) → h a }) m
  recount {δ = δ} {ρ} h (F.feed f a) =
    cong₂ _+_ (recount {δ = δ} {ρ} h f) (recount {δ = δ} {ρ} h a)

-- Place the two formal arguments under their own binders. The earlier
-- names do not depend on S or on the later z,b.
place : Name → Lift (Lift S.Slot)
place P = free (free S.P)
place v = free (free S.v)
place w = free (free S.w)
place x = free bound
place y = bound

template : KTm Name → E.Template
template = rename place

public-body : ∀ {e} → Public ar 0 e → E.Body (template e)
public-body = F.ren place (λ { P → refl ; v → refl ; w → refl ; x → refl ; y → refl })

-- The count may come either from stock checking or from the
-- contextual derivation with authorized changes of type.
one-erases : ∀ {e} → Public ar 0 e → count weight e ≡ 1 → E.Erases (template e)
one-erases h n = miss {ω = score} diff refl refl (public-body h)
  (trans (recount {δ = score} {place} scores h) n)
  where
  score : Lift (Lift S.Slot) → Nat
  score (free (free S.P)) = 0
  score _ = 1

  scores : ∀ i → score (place i) ≡ weight i
  scores P = refl
  scores v = refl
  scores w = refl
  scores x = refl
  scores y = refl

  diff : Separate {Lift (Lift S.Slot)} (free bound) bound
  diff bound = inl (λ ())
  diff (free _) = inr (λ ())

erases : ∀ {e} → Public ar 0 e → D.Strict prefix e A → E.Erases (template e)
erases h d = one-erases h (exactly-one h d)

-- The actual two-lambda replacement checks in the complete example.
-- This is a typed weakening of the literal prefix, not a new role for S.
private
  later = add (add E.L E.base) (C.up E.base)

  names : D.Names prefix later place
  names {P} q = _ , (_ , (_ , refl , same) , same) , R.respect (R.ren place) q
  names {v} q = _ , (_ , (_ , refl , same) , same) , R.respect (R.ren place) q
  names {w} q = _ , (_ , (_ , refl , same) , same) , R.respect (R.ren place) q
  names {x} q = _ , (_ , same , same) , R.respect (R.ren place) q
  names {y} q = _ , same , R.respect (R.ren place) q

  formed : D.Strict E.L E.base (k-sort 0)
  formed = D.app (E.ref S.P) (D.point same) same

checked : ∀ {e} → D.Strict prefix e A → D.Strict E.L (E.closure (template e)) E.selector
checked h = D.lam formed (D.lam (D.wk formed) (D.ren names h) same) same

-- Quantify over the entire class. A selector may ignore a different
-- argument on every test, or refer to a constant v or w instead.
record Replacement : Set where
  constructor replace
  field
    term : KTm Name
    visible : Public ar 0 term
    valid : D.Strict prefix term A
open Replacement

test : Replacement → E.Template
test r = template (term r)

typed : ∀ r → D.Typed E.L E.L (E.install (test r))
typed r = E.typed (checked (valid r))

module All = E.Panel test (λ r → public-body (visible r)) (λ r → erases (visible r) (valid r))

-- Every subfamily fails by the same pair of generic terms.
module Tests {I : Set} (select : I → Replacement) where
  module Subfamily = E.Panel (test ∘ select)
    (λ i → public-body (visible (select i)))
    (λ i → erases (visible (select i)) (valid (select i)))

  open Subfamily public

-- Change only the prefix by admitting d:[P(*)]U. Certify the
-- two-binder version of CoverPrefix.WithReadout.body directly
-- against the coverage predicate and the typed assignment checker.
module Readout where
  open import Wall1.CoverBody using (Both; covers)
  private module W = Wall1.CoverPrefix.WithReadout

  Z = Lift S.Slot
  base = C.up E.base

  arity : Z → Nat
  arity bound = 1
  arity (free i) = S.ar i

  ty : Z → KTm Z
  ty bound = k-pi base k-unit-ty
  ty (free i) = C.up (E.type-of i)

  Γ = λ i T → ty i ≡ T

  here : Lift Name → Lift (Lift Z)
  here bound = free (free bound)
  here (free i) = lift-ren (lift-ren free) (place i)

  body = rename here W.body

  covers-both : Both arity body
  covers-both = covers (F.ren here h W.visible) (left (right hit)) (right (right hit))
    where
    h : ∀ i → W.arity i ≡ extend (extend arity) (here i)
    h bound = refl
    h (free P) = refl
    h (free v) = refl
    h (free w) = refl
    h (free x) = refl
    h (free y) = refl

  private
    lookup : ∀ i → D.Strict Γ (k-var i) (ty i)
    lookup _ = D.var refl same

    result = C.up (C.up base)
    args = add (add Γ base) (C.up base)

    base-check : D.Strict Γ base (k-sort 0)
    base-check = D.app (lookup (free S.P)) (D.point same) same

    family-term = k-lam k-unit-ty (C.up result)
    index-term = k-app (k-var (free (free bound))) (C.here {V = Lift Z})

    motive : D.Strict args family-term Wall1.ReflectBackend.family
    motive = D.lam (D.owner same) (D.wk (D.wk (D.wk base-check))) same

    method : D.Strict args (C.up C.here) (k-app family-term k-unit)
    method = D.change (D.wk (D.var same same))
      (R.back (R.forward (R.step (R.beta (R.stay _) R.star) R.stop)))

    index-check : D.Strict args index-term k-unit-ty
    index-check = D.app (D.wk (D.wk (lookup bound))) (D.var same same) same

    body-check : D.Strict args body result
    body-check = D.app (D.app (D.app (D.global same) motive same) method same)
      index-check (R.forward (R.step (R.beta (R.stay _) (R.stay index-term)) R.stop))

  test-map : Sub Z Z
  test-map (free S.S) = k-lam base (k-lam (C.up base) body)
  test-map i = k-var i

  assignment : D.Typed Γ Γ test-map
  assignment {bound} refl = lookup bound
  assignment {free S.P} refl = lookup (free S.P)
  assignment {free S.v} refl = lookup (free S.v)
  assignment {free S.w} refl = lookup (free S.w)
  assignment {free S.S} refl = D.lam base-check (D.lam (D.wk base-check) body-check same) same
  assignment {free S.z} refl = lookup (free S.z)
  assignment {free S.b} refl = lookup (free S.b)
