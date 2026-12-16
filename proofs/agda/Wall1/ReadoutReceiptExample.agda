{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutReceiptExample where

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

open import Wall1.ReadoutReceipt
open import Wall1.ReadoutReceiptObservation
open import Wall1.ReadoutReceiptPrefix using (carrier)
open import Wall1.ReadoutReceiptFlow using (Flow; plain; send; app; settle; module Decorated)
open import Wall1.CoverPrefix using (Name; P; x; y; v; w; A; ar; count; weight; prefix; decl)
open import Wall1.ReflectFixed using (Public; name; feed; motive; star)
open import Wall1.ReflectBackend using (family; cancel)
import Wall1.TransportJoin as J
import Wall1.ReflectSubject as H

private variable
  V : Set
  L : Lookup V
  p m i : KTm V

-- The actual authenticated instance uses carrier p(*), including
-- any raw beta redex left by a lambda motive in the substituted type.
use-at : Strict L p family → Strict L m (k-app p k-unit) → Strict L i k-unit-ty →
         Strict L (K.use p m i) (k-app p i)
use-at {p = p} {m} {i} f b t =
  D.app (D.app (D.app (D.global same) f same) b same) t (by-eq (cancel p m i))

module Instance {V : Set} {L : Lookup V} {p m} (f : Strict L p family)
                (b : Strict L m (k-app p k-unit)) where
  T = k-app p k-unit
  left = K.use p m k-unit
  F = const T k-unit-ty

  formed-T : Strict L T (k-sort 0)
  formed-T = D.app f (D.point same) same

  checked-left : Strict L left T
  checked-left = use-at f b (D.point same)

  constant-predicate : Strict L F (predicate T)
  constant-predicate = D.lam formed-T (D.owner same) same

  goal : Strict L (claim T left m) (k-sort 1)
  goal = target formed-T checked-left b

  reflexive : Strict L (stored p m) (claim T left left)
  reflexive = source formed-T checked-left

  -- With the constant predicate, any input d:U already works at the
  -- target type, despite failure of the universal stock check below.
  value : KTm V → KTm V
  value d = run T left F d

  output : ∀ {d} → Strict L d k-unit-ty → Strict L (value d) (k-app F m)
  output h = deliver formed-T checked-left constant-predicate
    (D.change h (back (constant T k-unit-ty left)))
    (via (constant T k-unit-ty left) (back (constant T k-unit-ty m)))

  unit-output : ∀ {d} → Strict L d k-unit-ty → Strict L (value d) k-unit-ty
  unit-output h = D.change (output h) (constant T k-unit-ty m)

  returns : ∀ d → value d ↠ d
  returns d = twice T left F d

  -- Judgmental authorization at the constructor, if admitted, also
  -- removes the old source endpoint from the unspecialized annotation.
  at-constructor : stored p m J.≈ proof T m
  at-constructor = J.forward (K.more
    (K.lam₂ (K.lam₁ (K.ap₂ (K.compute refl)))) K.done)

direct : KTm Name
direct = k-var P

wrapped : KTm Name
wrapped = K.expand direct

fixed : KTm Name
fixed = const k-unit-ty A

direct-ok : Strict prefix direct family
direct-ok = D.var same same

wrapped-ok : Strict prefix wrapped family
wrapped-ok = D.lam (D.owner same) (D.app (D.wk direct-ok) (D.var same same) same) same

fixed-ok : Strict prefix fixed family
fixed-ok = D.lam (D.owner same) (D.wk carrier) same

method : Strict prefix (k-var y) A
method = D.var same same

eta-point : k-app wrapped k-unit ≈ A
eta-point = forward (step (S.beta (stay _) S.star) stop)

fixed-point : k-app fixed k-unit ≈ A
fixed-point = constant k-unit-ty A k-unit

module Direct = Instance direct-ok method
module Wrapped = Instance wrapped-ok (D.change method (back eta-point))
module Fixed = Instance fixed-ok (D.change method (back fixed-point))

-- A fresh predicate distinguishes the left from the right. No
-- acceptance by the stock checker at the universal target follows
-- from the specialized constant-predicate computation.
reject : ∀ p → Strict prefix (stored p (k-var y))
          (claim (k-app p k-unit) (K.use p (k-var y) k-unit) (k-var y)) → K.Empty
reject p h = impossible (requires h)
  where
  impossible : ∀ {p : KTm Name} → K.use p (k-var y) k-unit ≈ k-var y → K.Empty
  impossible h = mismatch (to-normal (λ ()) h)
    where
    open import Wall1.ForkLift using (to-normal)
    mismatch : ∀ {p : KTm Name} → K.use p (k-var y) k-unit ↠ k-var y → K.Empty
    mismatch (step (S.app (S.app (S.app S.glob u) S.var) S.star) r) = mismatch r

-- Stored direct and wrapped motives differ. Instantiating the
-- predicate at constantly Unit identifies their residual functions.
different : stored direct (k-var y) ≈ stored wrapped (k-var y) → K.Empty
different h = mismatch (to-normal (λ ()) (back (fst (read-stored h))))
  where
  open import Wall1.ForkLift using (to-normal)
  mismatch : ∀ {t : KTm Name} {b} → k-lam t b ↠ direct → K.Empty
  mismatch (step (S.lam _ _) q) = mismatch q

same-residual : half Direct.T Direct.left Direct.F ≈ half Wrapped.T Wrapped.left Wrapped.F
same-residual = forgotten Direct.T Direct.left Wrapped.T Wrapped.left k-unit-ty

-- Simultaneously eta-expand P while keeping all four payloads.
expand : Sub Name Name
expand P = wrapped
expand i = k-var i

typed : D.Typed prefix prefix expand
typed {P} e = D.change wrapped-ok (move expand e)
typed {v} e = D.change (D.var same same) (via (back eta-point) (move expand e))
typed {w} e = D.change (D.var same same) (via (back eta-point) (move expand e))
typed {x} e = D.change (D.var same same) (via (back eta-point) (move expand e))
typed {y} e = D.change method (via (back eta-point) (move expand e))

after : ∀ p → subst expand (stored p (k-var y)) ≡ stored (subst expand p) (k-var y)
after p = proof-sub expand (k-app p k-unit) (K.use p (k-var y) k-unit)

same-stored : subst expand (stored direct (k-var y)) ≈ subst expand (stored wrapped (k-var y))
same-stored = via (by-eq (after direct)) (via (write-stored e same) (back (by-eq (after wrapped))))
  where
  e : subst expand direct ≈ subst expand wrapped
  e = back (forward (step (S.lam S.unitTy (S.beta (stay _) S.var)) stop))

-- Substituting the raw expansion does not yet recover a literal
-- identity. The wrapped image has an additional beta redex. Composing
-- on the normalized images thus recovers the same stock goal.
not-literal : subst expand (stored direct (k-var y)) ≡
              subst expand (stored wrapped (k-var y)) → K.Empty
not-literal ()

same-goal : subst expand (claim Direct.T Direct.left (k-var y)) ≈
            subst expand (claim Wrapped.T Wrapped.left (k-var y))
same-goal = via (by-eq (claim-sub expand Direct.T Direct.left (k-var y)))
  (via (via (respect (λ a → S.pi (S.pi a S.sort) (stay _)) e)
            (respect (λ a → S.pi (stay _) (S.pi (S.app S.var (S.ren free a)) (stay _))) f))
       (back (by-eq (claim-sub expand Wrapped.T Wrapped.left (k-var y)))))
  where
  agree : proof (subst expand Direct.T) (subst expand Direct.left) ≈
          proof (subst expand Wrapped.T) (subst expand Wrapped.left)
  agree = via (back (by-eq (proof-sub expand Direct.T Direct.left)))
    (via same-stored (by-eq (proof-sub expand Wrapped.T Wrapped.left)))
  e = fst (read-proof agree)
  f = snd (read-proof agree)

-- The proposed selector uses the precise constant-motive constructor
-- receipt at y to supply its index. Its raw spelling counts both
-- inputs. Its unique stock-public result counts only x.
choose : KTm Name → KTm Name
choose = K.use fixed (k-var x)

raw = choose (Fixed.value k-unit)
clean = choose k-unit

admitted : ∀ {t} → Strict prefix t k-unit-ty → Strict prefix (choose t) A
admitted {t} h = D.change (use-at fixed-ok (D.change (D.var same same) (back fixed-point)) h)
  (constant k-unit-ty A t)

raw-checks : Strict prefix raw A
raw-checks = admitted (Fixed.unit-output (D.point same))

clean-checks : Strict prefix clean A
clean-checks = admitted (D.point same)

public-body : Public ar 0 clean
public-body = feed (feed (motive (feed (name (free P)) star)) (name x)) star

flow : Flow raw clean
flow = app (plain (K.section fixed (k-var x))) (send Fixed.T Fixed.left Fixed.F (plain k-unit))

reduces : raw ↠ clean
reduces = settle flow public-body

raw-count : count weight raw ≡ 2
raw-count = refl

clean-count : count weight clean ≡ 1
clean-count = refl

module Hidden = Decorated flow public-body clean-checks

-- The remaining E only computes by the separate constructor rule.
to-x : raw J.≈ k-var x
to-x = J.via (J.stock (forward reduces)) (J.forward (K.more (K.compute refl) K.done))
