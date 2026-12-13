{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.OpaqueAccess where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (ua; uaβ; ua→; ua→⁻)
open import Cubical.Data.Bool using (Bool; false; true; not; false≢true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; isPropPropTrunc)
open import Wall1.CovariantProps using (Four; turn; exchange; twice; preserves)

-- A receiver may know the entire isomorphism class. It is given
-- no chosen coordinates. The actual signature exports r and q.
record Signature : Type₁ where
  constructor api
  field
    State : Type₀
    r : State → Bool
    q : State → State
open Signature

model : Signature
model = api Four fst turn

Site : Type₁
Site = Σ[ s ∈ Signature ] ∥ model ≡ s ∥₁

here : Site
here = model , ∣ refl ∣₁

Y : Site → Type₀
Y s = State (fst s)

-- A genuine loop of the signature, respecting BOTH public operations.
chart : model ≡ model
State (chart i) = ua exchange i
r (chart i) = ua→ {e = exchange} {B = λ _ → Bool} {f₀ = fst} {f₁ = fst}
                 (λ x → sym (preserves x)) i
q (chart i) = ua→ {e = exchange} {B = λ j → ua exchange j} {f₀ = turn} {f₁ = turn}
                 (λ x → toPathP {A = λ j → ua exchange j} (uaβ exchange (turn x))) i

loop : here ≡ here
loop i = chart i , isProp→PathP {B = λ j → ∥ model ≡ chart j ∥₁}
                   (λ _ → isPropPropTrunc) ∣ refl ∣₁ ∣ refl ∣₁ i

-- Quantify over all uniform clients, without fixing a word grammar.
Reader = (s : Site) → Y s → Bool
Command = (s : Site) → Y s → Y s

invariant : (f : Reader) (z : Four) → f here z ≡ f here (turn z)
invariant f = ua→⁻ {e = exchange} {B = λ _ → Bool} {f₀ = f here} {f₁ = f here}
              (λ i → f (loop i))

factor : Reader → Bool → Bool
factor f v = f here (v , false)

factors : (f : Reader) (z : Four) → factor f (fst z) ≡ f here z
factors f (v , false) = refl
factors f (v , true) = invariant f (v , false)

realize : (Bool → Bool) → Reader
realize a s z = a (r (fst s) z)

complete : (a : Bool → Bool) (v : Bool) → factor (realize a) v ≡ a v
complete a v = refl

-- Any endomap chosen uniformly from the old signature commutes.
rigid : (g : Command) (z : Four) → turn (g here z) ≡ g here (turn z)
rigid g z = sym (uaβ exchange (g here z)) ∙
  fromPathP {A = λ j → ua exchange j}
    (ua→⁻ {e = exchange} {B = λ j → ua exchange j} {f₀ = g here} {f₁ = g here}
       (λ i → g (loop i)) z)

-- Add a named parameter. The receiver still has no access to a
-- construction body. An old reader weakens along the projection.
Marked = Σ[ s ∈ Site ] (Y s → Y s)
Client = (m : Marked) → Y (fst m) → Bool

keep : Reader → Client
keep f m = f (fst m)

use : Client
use ((s , _) , g) z = r s (g z)

-- Body visible only here, to exhibit one implementation.
rotate : Four → Four
rotate (false , b) = b , not b
rotate (true , b) = b , b

named : Marked
named = here , rotate

reads : (z : Four) → use named z ≡ snd z
reads (false , b) = refl
reads (true , b) = refl

-- No monotone change to the smaller API can forget an already
-- available second projection while retaining its results.
no-forgetting : (f : Reader) → ((z : Four) → f here z ≡ use named z) → ⊥
no-forgetting f agree = false≢true
  (sym (agree (false , false)) ∙ invariant f (false , false) ∙ agree (false , true))

-- A client of the extended signature remains uniform. Its old
-- symmetry moves the parameter to a sibling over the same old loop.
conjugate : (Four → Four) → Four → Four
conjugate g x = turn (g (turn x))

sibling : (g : Four → Four) → _≡_ {A = Marked} (here , g) (here , conjugate g)
sibling g i = loop i , ua→ {e = exchange} {B = λ j → ua exchange j}
  {f₀ = g} {f₁ = conjugate g}
  (λ z → toPathP {A = λ j → ua exchange j}
    (uaβ exchange (g z) ∙ cong (λ x → turn (g x)) (sym (twice z)))) i

covariant : (f : Client) (g : Four → Four) (z : Four) →
            f (here , g) z ≡ f (here , conjugate g) (turn z)
covariant f g = ua→⁻ {e = exchange} {B = λ _ → Bool} {f₀ = f (here , g)}
  {f₁ = f (here , conjugate g)} (λ i → f (sibling g i))
