{-# OPTIONS --safe --without-K #-}

module Wall1.OverlapCycle where

-- The data at an edge are two readings of a shared key. Every realized
-- reading can be matched from either side, with witnesses. The local
-- readings separate the possible poses of their respective owners.
-- No chosen comparison of the owners or ambient key surjectivity.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; Injective; Iso; iso;
         iso-to-inj; iso-from-inj)
open Iso
open import Wall1.Reconciliation using (module Pair; reverse; _then_)
open import Wall1.ComparisonData using (Data)

Lift : {L R K : Set} → (L → K) → (R → K) → Set
Lift {L} {R} p q = (u : L) → Σ R (λ v → q v ≡ p u)

module Edge {L R K : Set} (p : L → K) (q : R → K)
            (left : Injective p) (right : Injective q)
            (across : Lift p q) (back : Lift q p) where
  forward : ∀ u v → q v ≡ p u → fst (across u) ≡ v
  forward u v h = right (trans (snd (across u)) (sym h))

  backward : ∀ v u → p u ≡ q v → fst (back v) ≡ u
  backward v u h = left (trans (snd (back v)) (sym h))

  link : Iso L R
  link = iso (λ u → fst (across u)) (λ v → fst (back v))
    (λ v → forward _ v (sym (snd (back v))))
    (λ u → backward _ u (sym (snd (across u))))

  -- Any other implementation of the shared reading has the same
  -- observable action, regardless of which matching evidence it uses.
  determined : (f : L → R) → ((u : L) → q (f u) ≡ p u) → (u : L) → to link u ≡ f u
  determined f reads u = forward u (f u) (reads u)

module Cycle {A B C AB BC CA : Set}
             (aB : A → AB) (bA : B → AB)
             (bC : B → BC) (cB : C → BC)
             (cA : C → CA) (aC : A → CA)
             (inj-aB : Injective aB) (inj-bA : Injective bA)
             (inj-bC : Injective bC) (inj-cB : Injective cB)
             (inj-cA : Injective cA) (inj-aC : Injective aC)
             (ab : Lift aB bA) (ba : Lift bA aB)
             (bc : Lift bC cB) (cb : Lift cB bC)
             (ca : Lift cA aC) (ac : Lift aC cA) where
  module E = Edge aB bA inj-aB inj-bA ab ba
  module F = Edge bC cB inj-bC inj-cB bc cb
  module G = Edge cA aC inj-cA inj-aC ca ac

  direct via : Iso A B
  direct = E.link
  via = reverse G.link then reverse F.link

  loop : Iso A A
  loop = direct then F.link then G.link

  target : A → B
  target = to direct

  third : A → C
  third = from G.link

  -- Each one-edge reading can be realized. From a fixed x, both
  -- adjacent pairs can even be realized with the same x. Only the
  -- remaining compatibility on BC needs checking.
  adjacent : (x : A) → (bA (target x) ≡ aB x) × (cA (third x) ≡ aC x)
  adjacent x = snd (ab x) , snd (ac x)

  Triple : A → Set
  Triple x = Σ B (λ y → Σ C (λ z →
    (bA y ≡ aB x) × (cB z ≡ bC y) × (cA z ≡ aC x)))

  -- Uniqueness on poses, without any equality of equality witnesses.
  coordinates : ∀ x → (t : Triple x) → (target x ≡ fst t) × (third x ≡ fst (snd t))
  coordinates x (y , z , p , q , r) = E.forward x y p , G.backward x z r

  compatible : ∀ x → Triple x → cB (third x) ≡ bC (target x)
  compatible x t@(y , z , p , q , r) with coordinates x t
  ... | u , v = trans (cong cB v) (trans q (sym (cong bC u)))

  assemble : ∀ x → cB (third x) ≡ bC (target x) → Triple x
  assemble x h = target x , third x , snd (ab x) , h , snd (ac x)

  triple-fixed : ∀ x → Triple x → to loop x ≡ x
  triple-fixed x (y , z , p , q , r) =
    trans (cong (λ w → to G.link (to F.link w)) (E.forward x y p))
      (trans (cong (to G.link) (F.forward y z q)) (G.forward z x (sym r)))

  fixed-triple : ∀ x → to loop x ≡ x → Triple x
  fixed-triple x p = target x , z , snd (ab x) , snd (bc (target x)) ,
    trans (sym (snd (ca z))) (cong aC p)
    where z = to F.link (target x)

  triple-agree : ∀ x → Triple x → to via x ≡ target x
  triple-agree x t = F.backward (third x) (target x) (sym (compatible x t))

  agree-triple : ∀ x → to via x ≡ target x → Triple x
  agree-triple x h = assemble x (trans (sym (snd (cb (third x)))) (cong bC h))

  moved : ∀ x → ¬ Triple x → ¬ (to loop x ≡ x)
  moved x missing p = missing (fixed-triple x p)

  diff : ∀ x → ¬ Triple x → ¬ (to via x ≡ target x)
  diff x missing p = missing (agree-triple x p)

  -- The comparison experiment retains precisely these two routes, up
  -- to pointwise implementation. The alleged split is at one pair of
  -- marked endpoints. The target mark is itself obtained by matching.
  -- Executability of both routes is the operational scope of this menu.
  open Pair A B
  allow : B → Link → Set
  allow _ f = Pointwise f direct ⊎ Pointwise f via

  module Menu (x : A) = Policy.At allow x (target x)

  split : (x : A) → ¬ Triple x → Menu.Split x
  split x n = Menu.split (direct , inl (λ _ → refl)) (via , inr (λ _ → refl))
                refl (diff x n)

  diagram : (x : A) → ¬ Triple x → Data A B (Menu.Op x) x (target x)
  diagram x n = Menu.Split.diagram x (split x n)

  all-hit : (x : A) → Triple x → (m : Menu.Op x) → Menu.Yes x m
  all-hit x t (f , inl p) = p x
  all-hit x t (f , inr p) = trans (p x) (triple-agree x t)

  no-split : ∀ x → Triple x → ¬ Menu.Split x
  no-split x t s = Menu.Split.misses s (all-hit x t (Menu.Split.apart s))

  split-excludes : ∀ x → Menu.Split x → ¬ Triple x
  split-excludes x s t = no-split x t s

  -- General completeness check. Instead of assuming a list of maps,
  -- let a walk take any matching pair in either direction. With an
  -- anchored triple, every such walk lands on its assigned coordinate.
  data Pose : Set where
    here : A → Pose
    next : B → Pose
    last : C → Pose

  data Match : Pose → Pose → Set where
    first : ∀ {x y} → bA y ≡ aB x → Match (here x) (next y)
    second : ∀ {y z} → cB z ≡ bC y → Match (next y) (last z)
    third-edge : ∀ {z x} → aC x ≡ cA z → Match (last z) (here x)

  data Walk (s : Pose) : Pose → Set where
    stay : Walk s s
    go : ∀ {p q} → Walk s p → Match p q → Walk s q
    back : ∀ {p q} → Walk s q → Match p q → Walk s p

  module Anchored (x : A) (y : B) (z : C)
                  (p : bA y ≡ aB x) (q : cB z ≡ bC y) (r : cA z ≡ aC x) where
    At : Pose → Set
    At (here u) = u ≡ x
    At (next v) = v ≡ y
    At (last w) = w ≡ z

    onward : ∀ {u v} → Match u v → At u → At v
    onward (first h) refl = inj-bA (trans h (sym p))
    onward (second h) refl = inj-cB (trans h (sym q))
    onward (third-edge h) refl = inj-aC (trans h r)

    reverse-step : ∀ {u v} → Match u v → At v → At u
    reverse-step (first h) refl = inj-aB (trans (sym h) p)
    reverse-step (second h) refl = inj-bC (trans (sym h) q)
    reverse-step (third-edge h) refl = inj-cA (trans (sym h) (sym r))

    lands : ∀ {t} → Walk (here x) t → At t
    lands stay = refl
    lands (go w e) = onward e (lands w)
    lands (back w e) = reverse-step e (lands w)

  AllReturns : A → Set
  AllReturns x = (u : A) → Walk (here x) (here u) → u ≡ x

  harmless : ∀ x → Triple x → AllReturns x
  harmless x (y , z , p , q , r) u w = Anchored.lands x y z p q r w

  triangle : ∀ x → Walk (here x) (here (to loop x))
  triangle x = go (go (go stay (first (snd (ab x)))) (second (snd (bc (target x)))))
                  (third-edge (snd (ca (to F.link (target x)))))

  returns-triple : ∀ x → AllReturns x → Triple x
  returns-triple x all = fixed-triple x (all _ (triangle x))

  -- A stronger reading of public agreement: all matching pairs are
  -- *simultaneously* identified in one chart of the joint realization.
  -- This has an exact existence test. Preserving every route as an
  -- operation does not require this extra identification.
  record Chart : Set₁ where
    field
      D : Set
      i : A → D
      j : B → D
      k : C → D
      keepA : Injective i
      keepB : Injective j
      keepC : Injective k
      onAB : ∀ x y → bA y ≡ aB x → i x ≡ j y
      onBC : ∀ y z → cB z ≡ bC y → j y ≡ k z
      onCA : ∀ z x → aC x ≡ cA z → k z ≡ i x

  chart-triples : Chart → (x : A) → Triple x
  chart-triples h x = fixed-triple x (keepA (sym
    (trans (onAB x y (snd (ab x)))
      (trans (onBC y z (snd (bc y))) (onCA z (to loop x) (snd (ca z)))))))
    where
    open Chart h
    y = target x
    z = to F.link y

  triples-chart : ((x : A) → Triple x) → Chart
  triples-chart all = record
    { D = A ; i = λ u → u ; j = from E.link ; k = to G.link
    ; keepA = λ p → p ; keepB = iso-from-inj E.link ; keepC = iso-to-inj G.link
    ; onAB = λ x y p → sym (E.backward y x (sym p))
    ; onBC = middle
    ; onCA = G.forward }
    where
    middle : ∀ y z → cB z ≡ bC y → from E.link y ≡ to G.link z
    middle y z p = trans (sym (triple-fixed x (all x)))
      (cong (to G.link) (trans (cong (to F.link) (to-from E.link y)) (F.forward y z p)))
      where x = from E.link y
