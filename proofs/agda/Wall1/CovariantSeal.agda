{-# OPTIONS --safe --without-K #-}

module Wall1.CovariantSeal where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; cong; trans; sym; iso-to-inj; Iso)
open Iso
open _×_ using (proj₁; proj₂)
open import Wall1.Reconciliation using (identity; reverse; _then_)
open import Wall1.Marginal using (Recoding)
open import Wall1.TwoRegimes using (Agenda; Survey; Cone; module Select; module Invariance)

-- One sort of states, named old operations and fixed public readings.
-- The new generator is an endomap, not necessarily invertible.
record History (Ops Obs : Set) : Set₁ where
  field
    State : Set
    run : Ops → State → State
    read : State → Obs

open History
private
  variable
    K O : Set
    H J L : History K O

record Change {K O : Set} (H J : History K O) : Set where
  constructor change
  field
    map : Iso (State H) (State J)
    visible : ∀ u → read J (to map u) ≡ read H u
    old : ∀ k u → run J k (to map u) ≡ to map (run H k u)
open Change

same : Change H H
same = change identity (λ _ → refl) (λ _ _ → refl)

undo : Change H J → Change J H
undo {H = H} {J = J} (change a v o) =
  change (reverse a)
    (λ u → trans (sym (v (from a u))) (cong (read J) (to-from a u)))
    (λ k u → iso-to-inj a (trans (sym (o k (from a u)))
      (trans (cong (run J k) (to-from a u)) (sym (to-from a (run J k u))))))

compose : Change H J → Change J L → Change H L
compose (change a v o) (change b w p) =
  change (a then b) (λ u → trans (w (to a u)) (v u))
    (λ k u → trans (p k (to a u)) (cong (to b) (o k u)))

End : History K O → Set
End H = State H → State H

-- Equality of actions throughout is pointwise. In particular we do
-- not need equality of certificate records or any choice of proofs.
Square : Change H J → End H → End J → Set
Square a g k = ∀ u → k (to (map a) u) ≡ to (map a) (g u)

push : Change H J → End H → End J
push a g v = to (map a) (g (from (map a) v))

canonical : (a : Change H J) (g : End H) → Square a g (push a g)
canonical a g u = cong (λ z → to (map a) (g z)) (from-to (map a) u)

unique : (a : Change H J) (g : End H) (k : End J) → Square a g k →
         ∀ v → k v ≡ push a g v
unique a g k square v =
  trans (cong k (sym (to-from (map a) v))) (square (from (map a) v))

past : (a : Change H J) (b : Change J L) (g : End H) (k : End J) (l : End L) →
       Square a g k → Square b k l → Square (compose a b) g l
past a b g k l p q u = trans (q (to (map a) u)) (cong (to (map b)) (p u))

inverse : (a : Change H J) (g : End H) (k : End J) → Square a g k →
          Square (undo a) k g
inverse a g k p v = iso-to-inj (map a)
  (trans (sym (unique a g k p v)) (sym (to-from (map a) (k v))))

data Extended (K : Set) : Set where
  inherited : K → Extended K
  chosen : Extended K

integrate : (H : History K O) → End H → History (Extended K) O
State (integrate H g) = State H
read (integrate H g) = read H
run (integrate H g) (inherited k) = run H k
run (integrate H g) chosen = g

forget : {g : End H} {k : End J} → Change (integrate H g) (integrate J k) → Change H J
forget (change a v o) = change a v (λ k → o (inherited k))

-- The old recoding itself extends, with no second choice of map.
lift : (a : Change H J) (g : End H) (k : End J) → Square a g k →
       Change (integrate H g) (integrate J k)
lift (change a v o) g k square =
  change a v (λ { (inherited i) → o i ; chosen → square })

restrict : (a : Change H J) (g : End H) (k : End J) →
           (e : Change (integrate H g) (integrate J k)) →
           (∀ u → to (map e) u ≡ to (map a) u) → Square a g k
restrict a g k e point u =
  trans (cong k (sym (point u))) (trans (old e chosen u) (point (g u)))

sibling : (a : Change H J) (g : End H) →
          Change (integrate H g) (integrate J (push a g))
sibling a g = lift a g _ (canonical a g)

-- Specializing both directions to k = g gives the exact stabilizer.
Stays : (a : Change H H) (g : End H) → Set
Stays {H = H} a g = Σ (Change (integrate H g) (integrate H g))
                    (λ e → ∀ u → to (map e) u ≡ to (map a) u)

stabilizer : (a : Change H H) (g : End H) →
             (Stays a g → Square a g g) × (Square a g g → Stays a g)
stabilizer a g = (λ { (e , p) → restrict a g g e p }) ,
                 (λ p → lift a g g p , λ _ → refl)

-- Restrictions for globally natural operations have real content.
-- Every OLD named operation already commutes with each automorphism.
rigid-unseen : (a : Change H H) (g : End H) → Stays a g →
               ∀ x → read H (g (to (map a) x)) ≡ read H (g x)
rigid-unseen {H = H} a g keep x =
  trans (cong (read H) (proj₁ (stabilizer a g) keep x)) (visible a (g x))

-- Couple the integration square to the actual selector. The bridge
-- checks the laws, not membership of a chosen point in a fixed set.
module Law {A B : Agenda} (s : Survey A) (t : Survey B) (c : Cone A) (d : Cone B)
           (choices : Recoding (Cone.X c) (Cone.X d))
           (tests : Recoding (Cone.Test c) (Cone.Test d)) where
  module I = Invariance s t c d choices tests
  module Over (b : I.Bridge) {K O : Set} {H J : History K O} (a : Change H J)
              (left : Cone.X c → End H) (right : Cone.X d → End J)
              (acts : ∀ x y → I.X.Match x y → Square a (left x) (right y)) where
    module T = I.Transport b
    module Image (x : Cone.X c) (win : I.A.Eligible x) where
      y = fst (I.X.forward x)
      match = snd (I.X.forward x)
      approved : I.B.Eligible y
      approved = proj₁ (T.eligible x y match) win
      seal : Change (integrate H (left x)) (integrate J (right y))
      seal = lift a _ _ (acts x y match)
      observable : ∀ v → right y v ≡ push a (left x) v
      observable = unique a _ _ (acts x y match)
      same-cost : Cone.burden c x ≡ Cone.burden d y
      same-cost = I.Bridge.cost b x y match

-- Tie means neither eligible offer strictly beats the other in the
-- same cone. This alone implies neither equality nor comparability.
module Tie {A : Agenda} (s : Survey A) (c : Cone A) where
  open Select s c
  unbeaten : ∀ x y → Eligible x → Eligible y → ¬ Better x y
  unbeaten x y p q = Eligible.unbeaten q x (Eligible.prime-base p)
