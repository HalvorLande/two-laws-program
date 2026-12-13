{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.OrderReplay where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-comm)
open import Cubical.Data.Empty.Base using (⊥)
open import RecordGeometry.Routing using (module Orbit)

-- The public summary may, for example, be a vector of signed counts.
-- A schedule is encoded before the starting site and test are supplied.
-- All schedule-dependent data beyond the public summary belong in Code.
module Detached {Schedule Summary Code Site Test Answer : Type₀}
                (summary : Schedule → Summary) (save : Schedule → Code)
                (effect : Schedule → Site → Site) (read : Site → Test → Answer)
                (replay : Summary → Code → Site → Test → Answer)
                (correct : ∀ w x t →
                  replay (summary w) (save w) x t ≡ read (effect w x) t) where

  agree : ∀ u v → summary u ≡ summary v → save u ≡ save v →
          ∀ x t → read (effect u x) t ≡ read (effect v x) t
  agree u v p q x t = sym (correct u x t)
    ∙ cong₂ (λ h c → replay h c x t) p q ∙ correct v x t

  distinguish : ∀ u v → summary u ≡ summary v → ∀ x t →
                (read (effect u x) t ≡ read (effect v x) t → ⊥) →
                save u ≡ save v → ⊥
  distinguish u v p x t apart q = apart (agree u v p q x t)

  same-effect : (∀ y z → (∀ t → read y t ≡ read z t) → y ≡ z) →
                ∀ u v → summary u ≡ summary v → save u ≡ save v → effect u ≡ effect v
  same-effect separate u v p q = funExt λ x → separate _ _ (agree u v p q x)

-- A word contains exactly i copies of A and j of B, in any order.
-- As in function composition the outer letter acts last.
data Word : ℕ → ℕ → Type₀ where
  empty : Word zero zero
  a : ∀ {i j} → Word i j → Word (suc i) j
  b : ∀ {i j} → Word i j → Word i (suc j)

-- Number of A/B crossings when putting every B on the outside.
crossings : ∀ {i j} → Word i j → ℕ
crossings empty = zero
crossings (a {j = j} w) = j + crossings w
crossings (b w) = crossings w

module Calls (Site : Type₀) (A B : Site → Site) where
  open Orbit Site A renaming (power to apow) using ()
  open Orbit Site B renaming (power to bpow) using ()

  run : ∀ {i j} → Word i j → Site → Site
  run empty x = x
  run (a w) x = A (run w x)
  run (b w) x = B (run w x)

  Commute = (x : Site) → A (B x) ≡ B (A x)
  CountsOnly = Σ[ decode ∈ (ℕ → ℕ → Site → Site) ]
               (∀ {i j} (w : Word i j) x → decode i j x ≡ run w x)

  necessary : CountsOnly → Commute
  necessary (_ , ok) x = sym (ok (a (b empty)) x) ∙ ok (b (a empty)) x

  -- A single call commutes past any number of repetitions.
  slide : (F G : Site → Site) → (∀ x → F (G x) ≡ G (F x)) →
          ∀ n x → F (Orbit.power Site G n x) ≡ Orbit.power Site G n (F x)
  slide F G law zero x = refl
  slide F G law (suc n) x = law _ ∙ cong G (slide F G law n x)

  sufficient : Commute → CountsOnly
  sufficient law = (λ i j x → bpow j (apow i x)) , ok
    where
    ok : ∀ {i j} (w : Word i j) x → bpow j (apow i x) ≡ run w x
    ok empty x = refl
    ok (a {j = j} w) x = sym (slide A B law j _) ∙ cong A (ok w x)
    ok (b w) x = cong B (ok w x)

  -- No inverses or finite-order assumptions. A visible Z can change
  -- the destination. Retaining a crossing count permits replay, not
  -- necessarily delivery to the unswapped destination.
  module Central (Z : Site → Site)
                 (swap : ∀ x → A (B x) ≡ Z (B (A x)))
                 (az : ∀ x → A (Z x) ≡ Z (A x))
                 (bz : ∀ x → B (Z x) ≡ Z (B x)) where
    open Orbit Site Z renaming (power to zpow) using ()

    add : ∀ m n x → zpow m (zpow n x) ≡ zpow (m + n) x
    add zero n x = refl
    add (suc m) n x = cong Z (add m n x)

    row : ∀ j x → A (bpow j x) ≡ zpow j (bpow j (A x))
    row zero x = refl
    row (suc j) x = swap _ ∙ cong Z (cong B (row j x) ∙ slide B Z bz j _)

    next : ∀ j k x → A (zpow k (bpow j x)) ≡ zpow (j + k) (bpow j (A x))
    next j k x = slide A Z az k _ ∙ cong (zpow k) (row j x)
      ∙ add k j _ ∙ cong (λ n → zpow n (bpow j (A x))) (+-comm k j)

    rectangle : ∀ i j x → apow i (bpow j x) ≡ zpow (i · j) (bpow j (apow i x))
    rectangle zero j x = refl
    rectangle (suc i) j x = cong A (rectangle i j x) ∙ next j (i · j) _

    normal : ∀ {i j} (w : Word i j) x →
             run w x ≡ zpow (crossings w) (bpow j (apow i x))
    normal empty x = refl
    normal (a {j = j} w) x = cong A (normal w x) ∙ next j (crossings w) _
    normal (b w) x = cong B (normal w x) ∙ slide B Z bz (crossings w) _
