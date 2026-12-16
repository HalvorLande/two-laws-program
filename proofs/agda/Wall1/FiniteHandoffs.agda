{-# OPTIONS --safe --without-K #-}

-- Terminal tests for one direction of evidence transfer. Equality and
-- transfer in both directions have much smaller separating suites.
module Wall1.FiniteHandoffs where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _×_; _,_; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans;
   ¬_; ⊥; ⊥-elim; cong; sym; trans)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence using
  (_↝_; cast; map-R; then-do; change; forward; prune; _⊑_; skip; keep; pair)
import Wall1.ReverseOrder as O

private
  variable
    n i j k d : Nat
    x y a b : Term zero
    t s : Body zero

-- Count right edges on a route to either formal argument. A left
-- edge costs nothing, even through arbitrarily many nested R nodes.
data Route : Body zero → Nat → Set where
  one : Route first zero
  two : Route second zero
  left : ∀ {A B i} → Route A i → Route (rec A B) i
  right : ∀ {A B i} → Route B i → Route (rec A B) (suc i)

Constant : Body zero → Set
Constant A = ∀ (a b x y : Term zero) → apply A a b ≡ apply A x y

data Case (A : Body zero) : Set where
  fixed : Constant A → Case A
  route : ∀ i → Route A i → Case A

choose : (A : Body zero) → Case A
choose first = route zero one
choose second = route zero two
choose point = fixed (λ _ _ _ _ → refl)
choose neutral = fixed (λ _ _ _ _ → refl)
choose (rec A B) with choose A | choose B
... | route i h | _ = route i (left h)
... | fixed _ | route i h = route (suc i) (right h)
... | fixed f | fixed g = fixed both
  where
  both : Constant (rec A B)
  both a b x y rewrite f a b x y | g a b x y = refl

data Fits (A : Body zero) (d : Nat) : Set where
  insensitive : Constant A → Fits A d
  near : ∀ {i} → Route A i → i ≤ d → Fits A d

L : Nat → Term n → Term n
L zero x = x
L (suc j) x = R star (L j x)

-- A linear chain suffices. The same base u appears once at each level.
stack : Nat → Term n → Term n
stack zero u = u
stack (suc j) u = R u (stack j u)

private
  grow : x ↝ y → ∀ a → x ↝ R y a
  grow {y = y} h a = then-do h
    (then-do (cast (back (beta y))) (map-R (cast same) (forward a)))

  below : ∀ (u : Term zero) → j ≤ d → L j u ↝ stack d u
  below {d = zero} u z≤n = cast same
  below {d = suc d} u z≤n = grow (cast same) (stack d u)
  below u (s≤s h) = map-R (forward u) (below u h)

  -- A right edge uses one L wrapper. On reaching an argument, the
  -- remaining wrappers are all absorbed by the same stack.
  follow : Route t i → i ≤ j → j ≤ d → ∀ u →
           L j u ↝ apply t (stack d u) (stack d u)
  follow one _ hi u = below u hi
  follow two _ hi u = below u hi
  follow (left h) lo hi u = grow (follow h lo hi u) _
  follow (right h) (s≤s lo) hi u =
    map-R (forward _) (follow h lo (≤-trans O.inc hi) u)

  lift : ∀ A → x ↝ a → y ↝ b → apply A x y ↝ apply A a b
  lift first h k = h
  lift second h k = k
  lift point h k = cast same
  lift neutral h k = cast same
  lift (rec A B) h k = map-R (lift A h k) (lift B h k)

-- The pair is independent of the mark, so terminal tests may send
-- the old mark anywhere, including to the constructor.
S : Term 1 → Term 1 → Term 1
S = ask fzero

u : Term 1
u = S star star

source target : Nat → Term 1
source d = S (L d u) star
target d = S (S (stack d u) (stack d u)) star

Pass : Nat → Sub 1 zero → Set
Pass d σ = sub σ (source d) ↝ sub σ (target d)

private
  map-L : (σ : Sub 1 n) (j : Nat) → sub σ (L j u) ≡ L j (sub σ u)
  map-L σ zero = refl
  map-L σ (suc j) rewrite map-L σ j = refl

  map-stack : (σ : Sub 1 n) (j : Nat) → sub σ (stack j u) ≡ stack j (sub σ u)
  map-stack σ zero = refl
  map-stack σ (suc j) rewrite map-stack σ j = refl

  view : ∀ (A : Body zero) (d : Nat) (v : Term zero) → Fits A d →
    apply A (L d v) star ↝ apply A (apply A (stack d v) (stack d v)) star
  view A d v (insensitive f) = cast (identical (f _ _ _ _))
  view A d v (near h lo) = lift A (follow h lo ≤-refl v) (cast same)

passes : ∀ d (σ : Sub 1 zero) → Fits (body σ fzero) d → Pass d σ
passes d σ h = change
  (cong (λ t → apply A t star) (sym (map-L σ d)))
  (cong (λ t → apply A (apply A t t) star) (sym (map-stack σ d)))
  (view A d (sub σ u) h)
  where A = body σ fzero

-- With S still a placeholder the first arguments have incompatible
-- heads. This remains true after setting the old mark to the point.
private
  normal : (j : Nat) → nf (L j u) ≡ L j u
  normal zero = refl
  normal (suc j) rewrite normal j = expose j
    where
    expose : ∀ i → contract star (L i u) ≡ R star (L i u)
    expose zero = refl
    expose (suc i) = refl

  blocked : ∀ d → ¬ (nf (source (suc d)) ⊑ nf (target (suc d)))
  blocked d rewrite normal d = no d
    where
    no : ∀ i → ¬ (S (contract star (L i u)) star ⊑ nf (target (suc i)))
    no zero (pair _ () _)
    no (suc i) (pair _ () _)

refute : ∀ d → ¬ (source (suc d) ↝ target (suc d))
refute d h = blocked d (prune h)

after : ∀ d (w : Term 1) →
  ¬ (sub (images w (body identity)) (source (suc d)) ↝
     sub (images w (body identity)) (target (suc d)))
after d w rewrite map-L (images w (body identity)) d
                | map-stack (images w (body identity)) d = refute d

private
  max : Nat → Nat → Nat
  max zero j = j
  max (suc i) zero = suc i
  max (suc i) (suc j) = suc (max i j)

  low : ∀ i j → i ≤ max i j
  low zero j = z≤n
  low (suc i) zero = ≤-refl
  low (suc i) (suc j) = s≤s (low i j)

  high : ∀ i j → j ≤ max i j
  high zero j = ≤-refl
  high (suc i) zero = z≤n
  high (suc i) (suc j) = s≤s (high i j)

  count : Case t → Nat
  count (fixed _) = zero
  count (route i h) = i

  fits : (c : Case t) → count c ≤ d → Fits t d
  fits (fixed h) _ = insensitive h
  fits (route i h) p = near h p

height : Body zero → Nat
height first = zero
height second = zero
height point = zero
height neutral = zero
height (rec A B) = max (height A) (suc (height B))

private
  within : Route t i → i ≤ height t
  within one = z≤n
  within two = z≤n
  within (left h) = ≤-trans (within h) (low _ _)
  within (right h) = ≤-trans (s≤s (within h)) (high _ _)

  short-route : Case t → height t ≤ d → Fits t d
  short-route (fixed h) _ = insensitive h
  short-route (route i h) hi = near h (≤-trans (within h) hi)

bounded : ∀ d (σ : Sub 1 zero) → height (body σ fzero) ≤ d → Pass d σ
bounded d σ h = passes d σ (short-route (choose _) h)

Suite : Nat → Set
Suite n = Fin n → Sub 1 zero

budget : Suite n → Nat
budget {zero} suite = zero
budget {suc n} suite = max (count (choose (body (suite fzero) fzero)))
  (budget (λ i → suite (fsuc i)))

enough : ∀ (suite : Suite n) i → count (choose (body (suite i) fzero)) ≤ budget suite
enough {suc n} suite fzero = low _ _
enough {suc n} suite (fsuc i) = ≤-trans (enough (λ j → suite (fsuc j)) i) (high _ _)

finite : (suite : Suite n) →
  Σ Nat λ d → (¬ (source (suc d) ↝ target (suc d))) ×
              (∀ i → Pass (suc d) (suite i))
finite suite = budget suite , refute _ ,
  (λ i → passes _ (suite i) (fits (choose _) (≤-trans (enough suite i) O.inc)))

-- Sharp even for TOTAL right depth. The sole argument occurrence in
-- L^d(R(z,first)) is at depth d+1. Every body of total right depth at
-- most d either ignores both arguments or has a route of length ≤ d.
module Sharp where
  wrap : Nat → Body zero
  wrap zero = rec neutral first
  wrap (suc i) = rec point (wrap i)

  locate : ∀ i → Route (wrap i) (suc i)
  locate zero = right one
  locate (suc i) = right (locate i)

  exact-height : ∀ d → height (wrap d) ≡ suc d
  exact-height zero = refl
  exact-height (suc d) = cong suc (exact-height d)

  request : Nat → Sub 1 zero
  request i = images star (λ _ → wrap i)

  private
    emit : Nat → Term zero → Term zero
    emit d x = L d (R z x)

    run : ∀ d x y → apply (wrap d) x y ≡ emit d x
    run zero x y = refl
    run (suc d) x y = cong (R star) (run d x y)

    -- All terms in the reduced comparison are normal with a neutral
    -- at the end of the right spine.
    record Live (x : Term zero) : Set where
      constructor live
      field
        done-nf : nf x ≡ x
        stays : ∀ a → contract a x ≡ R a x
    open Live

    leaf : Live z
    leaf = live refl (λ _ → refl)

    node : nf a ≡ a → Live b → Live (R a b)
    node {a} {b} ha hb = live eq (λ _ → refl)
      where
      eq : nf (R a b) ≡ R a b
      eq rewrite ha | done-nf hb = stays hb a

    tower-live : ∀ i → Live x → Live (L i x)
    tower-live zero h = h
    tower-live (suc i) h = node refl (tower-live i h)

    stack-live : ∀ i → Live x → Live (stack i x)
    stack-live zero h = h
    stack-live (suc i) h = node (done-nf h) (stack-live i h)

    cancel : ∀ i → L i x ⊑ L i y → x ⊑ y
    cancel zero h = h
    cancel (suc i) (skip ())
    cancel (suc i) (keep _ h) = cancel i h

    unequal : i < j → ¬ (L i (z {zero}) ⊑ L j z)
    unequal {zero} (s≤s _) (skip ())
    unequal {suc i} (s≤s _) (skip ())
    unequal {suc i} (s≤s h) (keep _ p) = unequal h p

    -- No tower shorter than k can occur as a pruning of a stack
    -- built over a base of height k, regardless of stack length.
    gap : ∀ j → i < k → ¬ (L i (z {zero}) ⊑ stack j (L k z))
    gap zero ik h = unequal ik h
    gap {i = zero} (suc j) ik (skip h) = unequal ik h
    gap {i = suc i} (suc j) ik (skip h) = unequal ik h
    gap {i = suc i} (suc j) ik (keep _ h) = gap j (≤-trans (s≤s O.inc) ik) h

    seed : Nat → Term zero
    seed d = L d z

    inner : ∀ d → 1 ≤ d →
      ¬ (L d (seed d) ⊑ emit d (stack d (seed d)))
    inner (suc d) _ h with cancel (suc d) h
    ... | skip ()
    ... | keep _ k = gap (suc d) ≤-refl k

    outer : ∀ d → 1 ≤ d →
      ¬ (emit d (L d (seed d)) ⊑ emit d (emit d (stack d (seed d))))
    outer d pos h with cancel d h
    ... | skip ()
    ... | keep _ k = inner d pos k

    emit-live : ∀ d → Live x → Live (emit d x)
    emit-live d h = tower-live d (node refl h)

    fails : ∀ d → 1 ≤ d →
      ¬ (emit d (L d (seed d)) ↝ emit d (emit d (stack d (seed d))))
    fails d pos h with prune h
    ... | k rewrite done-nf (emit-live d (tower-live d (tower-live d leaf)))
                  | done-nf (emit-live d (emit-live d (stack-live d
                                              (tower-live d leaf)))) = outer d pos k

    map-tower : ∀ d → x ≈ y → L d x ≈ L d y
    map-tower zero e = e
    map-tower (suc d) e = under same (map-tower d e)

    map-base : ∀ d → x ≈ y → stack d x ≈ stack d y
    map-base zero e = e
    map-base (suc d) e = under e (map-base d e)

    emit-eq : ∀ d → x ≈ a → apply (wrap d) x y ≈ emit d a
    emit-eq {x} {a} {y} d e =
      join (identical (run d x y)) (map-tower d (under same e))

    seed-law : ∀ d → sub (request d) u ≈ seed d
    seed-law d = join (identical (run d star star)) (map-tower d (beta z))

    source-law : ∀ d → sub (request d) (source d) ≈ emit d (L d (seed d))
    source-law d = emit-eq d (join (identical (map-L (request d) d))
                                (map-tower d (seed-law d)))

    target-law : ∀ d → sub (request d) (target d) ≈ emit d (emit d (stack d (seed d)))
    target-law d = emit-eq d (emit-eq d (join (identical (map-stack (request d) d))
                                          (map-base d (seed-law d))))

  fails-next : ∀ d → 1 ≤ d → ¬ Pass d (request d)
  fails-next d pos h = fails d pos (then-do (cast (back (source-law d)))
    (then-do h (cast (target-law d))))

  sharp : ∀ d → 1 ≤ d → ¬ Fits (wrap d) d
  sharp d pos h = fails-next d pos (passes d (request d) h)
