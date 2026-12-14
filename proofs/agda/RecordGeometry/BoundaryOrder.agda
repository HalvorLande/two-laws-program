{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.BoundaryOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; discreteℕ)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-refl; ≤-trans; ≤-k+; ≤-·k; ≤SumLeft; ≤SumRight
  ; ≤-sucℕ; suc-≤-suc; pred-≤-pred; ≤→<; <≤-trans; ≤<-trans
  ; <-weaken; <-+k; ≤-+k-cancel; ¬-<-zero; <Dec; splitℕ-<)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (yes; no)

-- Prefix heights l,c,r encode cell energies c-l and r-c. A direction
-- is proposed in both runs. Feasibility is checked separately in each.
data Sign : Type₀ where
  plus minus : Sign

data Up (l c r : ℕ) : ℕ → Type₀ where
  rise : c < 3 + l → c < r → Up l c r (suc c)
  stay+ : (c < 3 + l → c < r → ⊥) → Up l c r c

data Down : ℕ → ℕ → ℕ → ℕ → Type₀ where
  fall : ∀ {l c r} → l < suc c → r < 3 + suc c → Down l (suc c) r c
  stay- : ∀ {l c r} → (l < c → r < 3 + c → ⊥) → Down l c r c

Move : Sign → ℕ → ℕ → ℕ → ℕ → Type₀
Move plus = Up
Move minus = Down

decide : ∀ s l c r → Σ[ v ∈ ℕ ] Move s l c r v
decide plus l c r with <Dec c (3 + l) | <Dec c r
... | yes x | yes y = suc c , rise x y
... | no f  | _     = c , stay+ (λ x _ → f x)
... | _     | no f  = c , stay+ (λ _ y → f y)
decide minus l zero r = 0 , stay- (λ x _ → ¬-<-zero x)
decide minus l (suc c) r with <Dec l (suc c) | <Dec r (3 + suc c)
... | yes x | yes y = c , fall x y
... | no f  | _     = suc c , stay- (λ x _ → f x)
... | _     | no f  = suc c , stay- (λ _ y → f y)

-- The only potentially crossing moves would start at equal centers.
order : ∀ s {l c r l′ c′ r′ u v} → l ≤ l′ → c ≤ c′ → r ≤ r′ →
        Move s l c r u → Move s l′ c′ r′ v → u ≤ v
order plus L C R (rise _ _) (rise _ _) = suc-≤-suc C
order plus L C R (stay+ _) (rise _ _) = ≤-trans C ≤-sucℕ
order plus L C R (stay+ _) (stay+ _) = C
order plus {l′ = l′} {r′ = r′} L C R (rise a b) (stay+ f) =
  ≤→< C λ p → f (subst (_< 3 + l′) p (<≤-trans a (≤-k+ L)))
                (subst (_< r′) p (<≤-trans b R))
order minus L C R (fall _ _) (fall _ _) = pred-≤-pred C
order minus L C R (fall _ _) (stay- _) = ≤-trans ≤-sucℕ C
order minus L C R (stay- _) (stay- _) = C
order minus {l = l} {r = r} L C R (stay- f) (fall a b) =
  pred-≤-pred (≤→< C λ p → f (subst (l <_) (sym p) (≤<-trans L a))
                             (subst (λ t → r < 3 + t) (sym p) (≤<-trans R b)))

translate : ∀ d s {l c r u} → Move s l c r u →
            Move s (l + d) (c + d) (r + d) (u + d)
translate d plus (rise a b) = rise (<-+k a) (<-+k b)
translate d minus (fall a b) = fall (<-+k a) (<-+k b)
translate d plus (stay+ f) = stay+ (λ a b → f (≤-+k-cancel a) (≤-+k-cancel b))
translate d minus (stay- f) = stay- (λ a b → f (≤-+k-cancel a) (≤-+k-cancel b))

-- n cells, fixed total E, and arbitrary interventions confined to the
-- first k cells. Only indices 0 through n are used. A controller action
-- in one run may be paired with a pass in the other.
module PathModel (n E k : ℕ) where
  record Profile : Type₀ where
    field
      S : ℕ → ℕ
      origin : S 0 ≡ 0
      total : S n ≡ E
      slopes : ∀ i → i < n → (S i ≤ S (suc i)) × (S (suc i) ≤ 3 + S i)
  open Profile

  bound : ∀ x i → i ≤ n → S x i ≤ i · 3
  bound x zero _ = 0 , origin x
  bound x (suc i) p = ≤-trans (snd (slopes x i p)) (≤-k+ (bound x i (<-weaken p)))

  data Event : Type₀ where
    boundary : Event
    attempt : Sign → ℕ → Event

  Step : Event → Profile → Profile → Type₀
  Step boundary x y = ∀ i → k ≤ i → i ≤ n → S x i ≡ S y i
  Step (attempt s j) x y =
    (suc j < n) × Move s (S x j) (S x (suc j)) (S x (suc (suc j))) (S y (suc j)) ×
    (∀ i → (i ≡ suc j → ⊥) → i ≤ n → S x i ≡ S y i)

  pass : ∀ {x} → Step boundary x x
  pass _ _ _ = refl

  width : ℕ → ℕ
  width zero = zero
  width (suc r) = r · 3

  inside : ∀ {i j} → i < j → i · 3 ≤ width j
  inside {j = zero} q = Cubical.Data.Empty.Base.rec (¬-<-zero q)
  inside {j = suc r} q = ≤-·k (pred-≤-pred q)

  Below : Profile → Profile → Type₀
  Below x y = ∀ i → i ≤ n → S x i ≤ S y i + width k

  one : ∀ e x y x′ y′ → Step e x x′ → Step e y y′ → Below x y → Below x′ y′
  one boundary x y x′ y′ f g h i p with splitℕ-< i k
  ... | inl q = ≤-trans (bound x′ i p) (≤-trans (inside q) ≤SumRight)
  ... | inr q = subst2 (λ a b → a ≤ b + width k) (f i q p) (g i q p) (h i p)
  one (attempt s j) x y x′ y′ (b , u , f) (_ , v , g) h i p with discreteℕ i (suc j)
  ... | no neq = subst2 (λ a b → a ≤ b + width k) (f i neq p) (g i neq p) (h i p)
  ... | yes eq = subst (λ t → S x′ t ≤ S y′ t + width k) (sym eq)
      (order s (h j (<-weaken (<-weaken b))) (h (suc j) (<-weaken b))
             (h (suc (suc j)) b) u (translate (width k) s v))

  Trace : List Event → Profile → Profile → Type₀
  Trace [] x y = x ≡ y
  Trace (e ∷ es) x y = Σ[ u ∈ Profile ] Step e x u × Trace es u y

  maintain : ∀ es x y x′ y′ → Trace es x x′ → Trace es y y′ → Below x y → Below x′ y′
  maintain [] x y x′ y′ p q = subst2 Below p q
  maintain (e ∷ es) x y x′ y′ (u , a , as) (v , b , bs) h =
    maintain es u v x′ y′ as bs (one e x y u v a b h)

  -- From the same initial word, the gap at every prefix is at most 3(k-1) for k ≥ 1,
  -- independently of the controls, the number of proposals, and their order.
  discrepancy : ∀ es x y z → Trace es x y → Trace es x z → Below y z × Below z y
  discrepancy es x y z u v = maintain es x x y z u v (λ _ _ → ≤SumLeft) ,
                             maintain es x x z y v u (λ _ _ → ≤SumLeft)
