{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectImageTotal where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.FunIndexBackend using (C; C-map; C-point; C-exact; C-agree)
open import Wall1.TransportJoin using (_≈_; same; via; back; forward; unique)
open import Wall1.TransportCongruence using (move; apps; ren; by-eq; respect; to-normal)
open import Wall1.FunIndexBackendClients using (Agree; sub)
open import Wall1.ConsumerSyntax using (Empty)
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectImage

open import Wall1.ProjectImageObservers using (Output; Syntax; module Classify; module Term; head)
open import Wall1.CompositionSyntax using (cut; one; up; drop; here)
import Wall1.FunIndexOpacity as Opaque
import Wall1.FunIndexRelation as R

private variable
  V W : Set
  A r t x y : KTm V

data Input : Set where
  type arg value : Input

-- An ordinary operation takes a carrier, an index and a term.
-- There is no information about a possible packet presentation.
send : KTm V → KTm V → KTm V → Sub Input V
send A r t type = A
send A r t arg = r
send A r t value = t

merge : Sub Input Key
merge = send (carrier generic) (index generic) (term generic)

module Extension (Y : Output) where
  open Output Y renaming (Y to Out)
  open Classify Y

  record Total : Set₁ where
    field
      get : ∀ {V} → KTm V → KTm V → KTm V → Out V
      commutes : ∀ {V W} (σ : Sub V W) A r t →
        map σ (get A r t) ∼ get (subst σ A) (subst σ r) (subst σ t)
  open Total public

  -- Any total natural operation is given by one generic value.
  code : Total → Out Input
  code H = get H (k-var type) (k-var arg) (k-var value)

  evaluate : ∀ H (A r t : KTm V) → map (send A r t) (code H) ∼ get H A r t
  evaluate H A r t = commutes H (send A r t) (k-var type) (k-var arg) (k-var value)

  congruent-total : ∀ H {A r t B s u : KTm V} → A ≈ B → r ≈ s → t ≈ u →
                    get H A r t ∼ get H B s u
  congruent-total H {A} {r} {t} {B} {s} {u} p q e =
    chain (rev (evaluate H A r t))
      (chain (pointwise {σ = send A r t} {send B s u}
        (λ { type → p ; arg → q ; value → e }) (code H)) (evaluate H B s u))

  realize : Out Input → Total
  get (realize h) A r t = map (send A r t) h
  commutes (realize h) σ A r t = chain (comp-law σ (send A r t) h)
    (pointwise {σ = σ ∘s send A r t} {send (subst σ A) (subst σ r) (subst σ t)}
      (λ { type → same ; arg → same ; value → same }) h)

  on-image : Total → Observer
  run (on-image H) a = get H (carrier a) (index a) (term a)
  respects (on-image H) a b (p , q , e) = congruent-total H p q e
  natural (on-image H) σ a = commutes H σ (carrier a) (index a) (term a)

  -- A single factorization through the generic packet is exact.
  Extends : Observer → Total → Set₁
  Extends h H = ∀ {V} (a : Image V) → run h a ∼ run (on-image H) a

  required-code : ∀ h H → Extends h H → sample h ∼ map merge (code H)
  required-code h H e = chain (e generic)
    (rev (evaluate H (carrier generic) (index generic) (term generic)))

  enough-code : ∀ h k → sample h ∼ map merge k → Extends h (realize k)
  enough-code h k p = unique-observer h (on-image (realize k)) p

  -- Forgetting the index is a stronger restriction. All terms
  -- belong to the point fibre. Consequently the point determines
  -- the answer on every represented term of an unindexed observer.
  Blind : Observer → Set₁
  Blind h = ∀ {V} (a b : Image V) → carrier a ≈ carrier b → term a ≈ term b →
            run h a ∼ run h b

  section : (A t : KTm V) → Image V
  section A t = pack A k-unit t t t (back (C-point same))

  forget : Observer → Total
  get (forget h) A r t = run h (section A t)
  commutes (forget h) σ A r t = chain (natural h σ (section A t))
    (respects h (act σ (section A t)) (section (subst σ A) (subst σ t)) refl-image′)
    where
    refl-image′ : act σ (section A t) ≃ section (subst σ A) (subst σ t)
    refl-image′ = same , same , same

  unindexed : ∀ h → Blind h → Extends h (forget h)
  unindexed h e a = e a (section (carrier a) (term a)) same same

  necessary : ∀ h → Blind h → sample h ∼ run h (section (carrier generic) (term generic))
  necessary h e = unindexed h e generic

  sufficient : ∀ h → sample h ∼ run h (section (carrier generic) (term generic)) → Blind h
  sufficient h e a b p q = chain (eq a) (chain
    (respects h (section (carrier a) (term a)) (section (carrier b) (term b)) (p , same , q))
    (rev (eq b)))
    where
    eq : Extends h (forget h)
    eq = unique-observer h (on-image (forget h)) e

module TermExt = Extension Syntax

-- Unindexed recovery would equate a bare variable with the
-- open packet containing it.
no-forget : TermExt.Blind head → Empty
no-forget h = fail (TermExt.necessary head h)
  where
  open import Wall1.FunIndexBackend using (view-C; hold; gone)
  import Wall1.TransportJoin as J
  fail : k-var x₀ ≈ term generic → Empty
  fail (J.join _ K.done q) with view-C q
  ... | gone _ (K.more () _)

-- For syntax as output, the generic value is an actual old term.
-- Indexing alone cannot make an *old* total operation recover the
-- first coordinate. This even rules out arbitrary natural meta-level
-- maps on all raw terms without any assumption of definability.
module Client (H : TermExt.Total) (p : V) (r : KTm V) where
  open TermExt using (code; get; evaluate)
  private
    B = R.A p

    D : KTm (Lift V)
    D = subst (send (up B) (up r) here) (code H)

    fitted : ∀ t → cut t D ≈ get H B r t
    fitted t = via (by-eq (trans (subst-comp (one t) (send (up B) (up r) here) (code H))
      (subst-cong {σ₂ = send B r t}
       (λ { type → drop t B ; arg → drop t r ; value → refl }) (code H))))
      (evaluate H B r t)

  forced : ∀ {x y : KTm V} {a} → Live r → get H B r (C B r x y) ≈ k-var a →
           ∀ t → get H B r t ≈ k-var a
  forced {x} {y} h q t = via (back (fitted t)) (forward
    (Opaque.independent {p = p} {z = r} {x = x} {y = y} D (λ _ u → h (forward u))
      (to-normal (λ ()) (via (fitted (C B r x y)) q)) t))

no-total-head : (H : TermExt.Total) → TermExt.Extends head H → Empty
no-total-head H e = bad (via (back at-x) at-y)
  where
  p = A₀
  B = R.A p
  z = k-var r₀
  f = k-var x₀
  g = k-var y₀
  live : Live z
  live h with unique (λ ()) (λ ()) h
  ... | ()

  at-x : TermExt.get H B z (C B z g f) ≈ f
  at-x = Client.forced H p z {x = f} {y = f} live
    (back (e (packet B z f f))) (C B z g f)

  at-y : TermExt.get H B z (C B z g f) ≈ g
  at-y = back (e (packet B z g f))

  bad : f ≈ g → Empty
  bad h with unique (λ ()) (λ ()) h
  ... | ()
