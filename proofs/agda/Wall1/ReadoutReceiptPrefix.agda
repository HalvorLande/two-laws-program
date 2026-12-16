{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutReceiptPrefix where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectBackend using (Lookup; add; _×_; split; result)
open import Wall1.ReflectReduction using (Strict)
open import Wall1.ReflectAssignment using (app-cong)
open import Wall1.CompositionSyntax using (here; up; cut; one; drop; under)
import Wall1.ReflectReduction as D
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S
open S using (_≈_; _↠_; via; same; by-eq; back; forward; respect; stop; step; stay; move)

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Wall1.ReadoutReceipt
open import Wall1.ReadoutReceiptObservation using (write-half)
open import Wall1.CoverPrefix using (Name; P; A; prefix; ar; weight; count; Valid; Entry;
  index; datum; valid; no-datum; no-datum-in-code) renaming (predicate to pred-entry)
open import Wall1.CoverBody using (Uses; hit; left; right; below)
open import Wall1.CoverErase using (agreement)
open import Wall1.CoverForward using (Presented)
open import Wall1.ReflectFixed using (Public; extend; normal)
import Wall1.ReflectSubject as H
import Wall1.CoverPrefix as N
private variable
  V W : Set
  n : Nat
  α ω : V → Nat
  i : V
  t : KTm V

-- A zero total count gives simultaneous syntactic independence from
-- every positively weighted name. This survives capture-avoiding
-- substitution beneath arbitrary local motives.
private
  none-l : ∀ {a b} → a + b ≡ 0 → a ≡ 0
  none-l {zero} _ = refl
  none-l {suc _} ()

  none-r : ∀ {a b} → a + b ≡ 0 → b ≡ 0
  none-r {zero} e = e
  none-r {suc _} ()

silent : count ω t ≡ 0 → Uses i t → ω i ≡ 0
silent h hit = h
silent {ω = ω} h (left {f} {a} u) = silent {ω = ω} (none-l {a = count ω f} h) u
silent {ω = ω} h (right {f} u) = silent {ω = ω} (none-r {a = count ω f} h) u
silent {ω = ω} h (below {A} u) = silent {ω = extend ω} (none-r {a = count ω A} h) u

independent : ∀ {σ τ : Sub V W} → Public α n t → count ω t ≡ 0 →
              (∀ i → ω i ≡ 0 → σ i ≡ τ i) → subst σ t ≡ subst τ t
independent {ω = ω} p h equal = agreement p (λ i u → equal i (silent {ω = ω} h u))

-- Add a new payload z:A to P,v,w,x,y. In the generic body z
-- contributes one to the count, whereas a local of type Unit
-- introduced inside a motive contributes zero.
load : Lift Name → Nat
load bound = 1
load (free i) = weight i

admissible : Valid (free P) (extend ar) load (add prefix A)
admissible {bound} e = datum e
admissible {free i} (_ , h , e) = change (valid {x = i} h) e
  where
  change : ∀ {j m n t u} → Entry P j m n t → up t ≈ u → Entry (free P) (free j) m n u
  change (pred-entry p) q = pred-entry (via (respect (S.ren free) p) q)
  change (index p) q = index (via (respect (S.ren free) p) q)
  change (datum p) q = datum (via (respect (S.ren free) p) q)

private
  erase : ∀ {u} → Public (extend ar) 0 u → count load u ≡ 0 → ∀ x y → cut x u ≡ cut y u
  erase p h x y = independent {ω = load} {σ = one x} {τ = one y} p h
     (λ { bound () ; (free i) _ → refl })

  plug-call : ∀ (F x : KTm Name) → cut x (k-app (up F) here) ≡ k-app F x
  plug-call F x = cong (λ f → k-app f x) (drop x F)

  zero-effect : ∀ {F u} → Public (extend ar) 0 u → count load u ≡ 0 →
                k-app (up F) here ≈ u → ∀ x y → k-app F x ≈ k-app F y
  zero-effect {F} p h e x y =
    via (by-eq (sym (plug-call F x)))
     (via (move (one x) e) (via (by-eq (erase p h x y))
       (via (back (move (one y) e)) (by-eq (plug-call F y)))))

-- Generic presentation is essential. No assumption about the syntax
-- or normality of the original implementation F itself is needed.
Open : KTm Name → Set
Open F = Presented (extend ar) (k-app (up F) here)

Insensitive : KTm Name → Set
Insensitive F = ∀ x y → k-app F x ≈ k-app F y

public-predicate : ∀ {F} → Strict prefix F (predicate A) → Open F → Insensitive F
public-predicate f (u , p , e) = zero-effect p
  (no-datum-in-code admissible refl p (D.embed (H.expose (H.fresh f) e (normal p)))) e

public-readout : ∀ {F} → Strict prefix F (arrow A k-unit-ty) → Open F → Insensitive F
public-readout f (u , p , e) = zero-effect p
  (no-datum admissible refl p (D.embed (H.expose (H.fresh f) e (normal p)))) e

-- Every generically public predicate in this prefix forgets which
-- left endpoint supplied the type of its incoming evidence. Even
-- the one-argument residual fails to identify that endpoint.
residual : ∀ {F} → Strict prefix F (predicate A) → Open F →
           ∀ l r → half A l F ≈ half A r F
residual f p l r = write-half (public-predicate f p l r)

carrier : Strict prefix A (k-sort 0)
carrier = D.app (D.var {x = P} same same) (D.point same) same

-- At any such predicate the requested post-application judgment
-- already checks by stock conversion if the input evidence checks.
specialized : ∀ {F l r d} → Strict prefix F (predicate A) → Open F →
              Strict prefix l A → Strict prefix d (k-app F l) →
              Strict prefix (run A l F d) (k-app F r)
specialized {l = l} {r} f p a d = deliver carrier a f d (public-predicate f p l r)

-- Generalizing to a new free head F:[A]Sort₀ is a true extension.
-- A neutral F reflects distinctions at one argument (see neutral
-- in ReadoutReceiptObservation), unlike all predicates just covered.
