{-# OPTIONS --safe --without-K #-}

module RecordGeometry.ReturnCost where

-- Kernel of the physical return argument. There need be no
-- computable choice of shortest routes across all networks.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; _×_; _,_; _⊎_; inl; inr; _≤_; _<_; z≤n; s≤s; ≤-trans; ≤-refl
        ; cong; trans; sym; subst)

private
  plus : ∀ {a b} → a ≤ b → ∀ c → a + c ≤ b + c
  plus {b = zero} z≤n c = ≤-refl
  plus {b = suc n} z≤n c = ≤-trans (plus {b = n} z≤n c) (up (n + c))
    where
    up : ∀ m → m ≤ suc m
    up zero = z≤n
    up (suc m) = s≤s (up m)
  plus (s≤s p) c = s≤s (plus p c)

  decide : ∀ a b → (a < b) ⊎ (b ≤ a)
  decide a zero = inr z≤n
  decide zero (suc b) = inl (s≤s z≤n)
  decide (suc a) (suc b) with decide a b
  ... | inl p = inl (s≤s p)
  ... | inr q = inr (s≤s q)

  impossible : ∀ {n} → suc n ≤ n → ⊥
  impossible (s≤s e) = impossible e

module Test {Site Port : Set} (go : Site → Port → Site)
            (o : Site) (distance : Site → Nat) where
  Word = List Port

  size : Word → Nat
  size [] = 0
  size (_ ∷ w) = suc (size w)

  _then_ : Word → Word → Word
  [] then v = v
  (a ∷ u) then v = a ∷ (u then v)

  walk : Site → Word → Site
  walk x [] = x
  walk x (a ∷ w) = walk (go x a) w

  end = walk o

  chain : ∀ x u v → walk x (u then v) ≡ walk (walk x u) v
  chain x [] v = refl
  chain x (a ∷ u) v = chain (go x a) u v

  charge : ∀ u v → size (u then v) ≡ size u + size v
  charge [] v = refl
  charge (a ∷ u) v = cong suc (charge u v)

  -- The paper proves the existence of such root loops by elimination
  -- on the finite set of net counts. C pays their length alone.
  module Price (Balanced : Word → Set)
               (geodesic : ∀ x → Σ Word (λ v → (end v ≡ x) × (size v ≡ distance x)))
               (lower : ∀ u → distance (end u) ≤ size u)
               (C : Nat)
               (close : ∀ w → Balanced w → ∀ v → end v ≡ end w →
                        Σ Word (λ u → (end u ≡ o) × Balanced (u then v)
                                       × (size u ≤ C * size v))) where

    -- No claims about the cost of discovering or certifying a route.
    price : Nat → Nat
    price m = C * m + m

    short : ∀ w → Balanced w →
            Σ Word (λ t → (end t ≡ end w) × Balanced t × (size t ≤ price (distance (end w))))
    short w ok with geodesic (end w)
    ... | v , e , l with close w ok v e
    ...   | u , loop , net , bound =
      (u then v) , trans (chain o u v) (trans (cong (λ x → walk x v) loop) e) ,
      net , subst (λ n → size (u then v) ≤ price n) l
                  (subst (λ n → n ≤ price (size v)) (sym (charge u v)) (plus bound (size v)))

    -- One threshold for one strict slope suffices. The inequality
    -- follows from o(length) at this base for any fixed C.
    Saving : Nat → Set
    Saving N = ∀ t → Balanced t → N ≤ size t → price (distance (end t)) < size t

    confined : ∀ N → Saving N → ∀ w → Balanced w → distance (end w) < N
    confined N saves w ok with short w ok | decide (distance (end w)) N
    ... | _ | inl small = small
    ... | t , e , net , cost | inr big = ⊥-elim (impossible (≤-trans strict cost))
      where
      far : N ≤ size t
      far = ≤-trans big (subst (λ x → distance x ≤ size t) e (lower t))
      strict : price (distance (end w)) < size t
      strict = subst (λ x → price (distance x) < size t) e (saves t net far)

    -- Lift the inverse of a short quotient route from a desired endpoint.
    -- Only its initial defect (a site in the base fibre) needs repair.
    lift : ∀ N → Saving N → ∀ w → Balanced w → ∀ v →
           distance (walk (end w) v) ≤ N + size v
    lift N saves w ok v with geodesic (end w)
    ... | u , e , l = subst (λ x → distance x ≤ N + size v) finish bound
      where
      finish = trans (chain o u v) (cong (λ x → walk x v) e)
      small : size u ≤ N
      small = subst (λ n → n ≤ N) (sym l) (relax (confined N saves w ok))
        where
        relax : ∀ {a b} → a < b → a ≤ b
        relax {zero} p = z≤n
        relax {suc n} (s≤s p) = s≤s (relax p)
      bound = ≤-trans (lower (u then v))
               (subst (λ n → n ≤ N + size v) (sym (charge u v)) (plus small (size v)))
