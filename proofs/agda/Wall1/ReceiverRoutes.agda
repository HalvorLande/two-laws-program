{-# OPTIONS --safe --without-K #-}

module Wall1.ReceiverRoutes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (¬_; sym; trans; cong; _×_; _,_; Iso; iso-to-inj; Injective; Fin; _≤_; fin-inj-le)
open _×_ using (proj₁; proj₂)
open Iso
import Wall1.SlotRoutes as R
import Wall1.SlotDelivery as D

-- Only these two readings are stipulated. Every adequate representation
-- admits a map to their joint values, unique on reachable states.
module Task {T V O : Set} (view : T → V) (owed : T → O) where
  joint : T → V × O
  joint t = view t , owed t

  module Store {C : Set} (write : T → C) (show : C → V) (read : C → O)
               (keeps : ∀ t → show (write t) ≡ view t)
               (ok : ∀ t → read (write t) ≡ owed t) where
    project : C → V × O
    project c = show c , read c

    exact : ∀ t → project (write t) ≡ joint t
    exact t = trans (cong (λ v → v , read (write t)) (keeps t))
                    (cong (λ o → view t , o) (ok t))

    least : ∀ t s → write t ≡ write s → joint t ≡ joint s
    least t s e = trans (sym (exact t)) (trans (cong project e) (exact s))

    unique : (p : C → V × O) → (∀ t → p (write t) ≡ joint t) →
             ∀ t → p (write t) ≡ project (write t)
    unique p good t = trans (good t) (sym (exact t))

  Isolated = Σ (V → O) (λ d → ∀ t → d (view t) ≡ owed t)
  Collision = Σ T (λ t → Σ T (λ s → (view t ≡ view s) × ¬ (owed t ≡ owed s)))

  obstruction : Collision → ¬ Isolated
  obstruction (t , s , same , apart) (d , ok) =
    apart (trans (sym (ok t)) (trans (cong d same) (ok s)))

  -- This includes changes of the history presentation and the two
  -- observation codomains. All maps have to respect the designated uses.
  module Recode {T′ V′ O′ : Set} (v : T′ → V′) (o : T′ → O′)
          (h : Iso T T′) (i : Iso V V′) (j : Iso O O′)
          (sv : ∀ t → v (to h t) ≡ to i (view t))
          (so : ∀ t → o (to h t) ≡ to j (owed t)) where
    move : Collision →
      Σ T′ (λ t → Σ T′ (λ s → (v t ≡ v s) × ¬ (o t ≡ o s)))
    move (t , s , same , apart) =
      to h t , to h s , trans (sv t) (trans (cong (to i) same) (sym (sv s))) ,
      λ e → apart (iso-to-inj j (trans (sym (so t)) (trans e (so s))))

    carry : Isolated → Σ (V′ → O′) (λ d → ∀ t → d (v t) ≡ o t)
    carry (d , ok) = d′ , λ t → trans (cong (λ y → d′ (v y)) (sym (to-from h t)))
      (trans (proof (from h t)) (cong o (to-from h t)))
      where
      d′ : V′ → O′
      d′ x = to j (d (from i x))
      proof : ∀ t → d′ (v (to h t)) ≡ o (to h t)
      proof t = trans (cong d′ (sv t))
        (trans (cong (λ x → to j (d x)) (from-to i (view t)))
               (trans (cong (to j) (ok t)) (sym (so t))))

  -- An arbitrary supplementary value may depend on the whole history.
  -- At a single fixed view it must separate all distinguishable answers.
  module Extra {C : Set} (tag : T → C) (read : V → C → O)
               (ok : ∀ t → read (view t) (tag t) ≡ owed t) where
    separates : ∀ t s → view t ≡ view s → tag t ≡ tag s → owed t ≡ owed s
    separates t s e f = trans (sym (ok t)) (trans (cong (λ v → read v (tag t)) e)
                            (trans (cong (read (view s)) f) (ok s)))

    bound : ∀ {m n} → Iso C (Fin n) → (t : Fin m → T) →
            (∀ a b → view (t a) ≡ view (t b)) → Injective (λ a → owed (t a)) → m ≤ n
    bound size t same diff = fin-inj-le (λ a → to size (tag (t a)))
      (λ {a} {b} e → diff (separates (t a) (t b) (same a b) (iso-to-inj size e)))

-- Each permitted route works on all inputs. Its inverse computes the
-- answer from the endpoint when the route is known. A single decoder
-- across routes exists exactly when every relative return preserves it.
module Routes {P X Y O : Set} (f : P → Iso X Y) (old : X → O) where
  module T = Task {T = P × X} (λ t → to (f (proj₁ t)) (proj₂ t)) (λ t → old (proj₂ t))
  back : P → Y → O
  back p y = old (from (f p) y)

  replay : ∀ p x → back p (to (f p) x) ≡ old x
  replay p x = cong old (from-to (f p) x)

  Invariant = ∀ p q x → back q (to (f p) x) ≡ old x

  necessary : T.Isolated → Invariant
  necessary (d , ok) p q x =
    trans (sym (ok (q , from (f q) (to (f p) x))))
          (trans (cong d (to-from (f q) (to (f p) x))) (ok (p , x)))

  sufficient : P → Invariant → T.Isolated
  sufficient q fixed = back q , λ t → fixed (proj₁ t) q (proj₂ t)

  trivial : Injective old → T.Isolated → ∀ p q x → to (f p) x ≡ to (f q) x
  trivial faithful d p q x = trans (sym (to-from (f q) (to (f p) x)))
    (cong (to (f q)) (faithful (necessary d p q x)))

  -- A label chosen before seeing the payload must determine the whole
  -- inverse observation function, not just its value at a particular y.
  module Labels {C : Set} (key : P → C) where
    Works = Σ (C → Y → O) (λ d → ∀ p x → d (key p) (to (f p) x) ≡ old x)
    Sufficient = ∀ p q → key p ≡ key q → ∀ y → back p y ≡ back q y

    identifies : Works → Sufficient
    identifies (d , ok) p q same y = trans (sym (compute p))
      (trans (cong (λ c → d c y) same) (compute q))
      where
      compute : ∀ r → d (key r) y ≡ back r y
      compute r = trans (sym (cong (d (key r)) (to-from (f r) y))) (ok r (from (f r) y))

    -- A chosen representative for each label avoids quotient choice.
    implement : (rep : C → P) → (∀ c → key (rep c) ≡ c) → Sufficient → Works
    implement rep hit enough = (λ c → back (rep c)) , λ p x →
      trans (enough (rep (key p)) p (hit (key p)) (to (f p) x)) (replay p x)

-- Apply the lower bound and give a matching two-label decoder for
-- every solution of the three delivery contracts, on any carrier
-- admitting distinct inputs. The two paths are programs, not assumed
-- to be simultaneous identifications of one fixed overlap.
module Triangle (ab bc ca : R.Contract) (X : Set) (x y : X) (ne : ¬ (x ≡ y)) where
  module N = R.Cycle ab bc ca X
  data Path : Set where single double : Path

  route : Path → Iso N.Slot N.Slot
  route single = N.direct
  route double = N.via
  module A = Routes route proj₁

  minimal : {C : Set} (tag : Path × N.Slot → C) (read : N.Slot → C → X) →
            (∀ p s → read (to (route p) s) (tag (p , s)) ≡ proj₁ s) →
            ¬ (tag (single , (x , y)) ≡ tag (double , (y , x)))
  minimal tag read good same = ne (E.separates (single , (x , y)) (double , (y , x)) refl same)
    where module E = A.T.Extra tag read (λ t → good (proj₁ t) (proj₂ t))

  module L = A.Labels (λ p → p)
  enough : L.Works
  enough = A.back , A.replay
