{-# OPTIONS --safe --without-K #-}

module Wall1.RoutesSeed where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (Bool; true; false)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; Iso; iso-to-inj; sym; cong; trans; Fin; fzero≠fsuc)
open Iso
open import Wall1.ImageUnit using (Dec; yes; no; Equality)
open import Wall1.ActionBare using (twist; involutive; equivariant; first; last)

-- Both reductions use the SAME motive, with the SAME point operation
-- w. In particular this is the constant-motive instance of the problem.
-- A client is classified by c. Pulling c back along w gives lift c.
module One {X C : Set} (w : X → X) (lift : C → C)
           (E : C → X → Set)
           (at : ∀ c y → E (lift c) y ≡ E c (w y))
           (t : ∀ c y → E c (w y) → E c y) where
  cast : {A B : Set} → A ≡ B → A → B
  cast refl v = v

  flip : {A B : Set} → A ≡ B → B ≡ A
  flip refl = refl

  module At (c : C) (b : X) where
    Start = E c (w (w b))
    under : Start → E c (w b)
    under u = cast (at c b) (t (lift c) b (cast (flip (at c (w b))) u))

    Outer Inner : Start → E c b
    Outer u = t c b (t c (w b) u)
    Inner u = t c b (under u)

    Stable = ∀ u → t c (w b) u ≡ under u
    Commutes = ∀ u → Outer u ≡ Inner u

    enough : Stable → Commutes
    enough h u = cong (t c b) (h u)

    required : (∀ u v → t c b u ≡ t c b v → u ≡ v) → Commutes → Stable
    required inj h u = inj _ _ (h u)

-- A restricted test with PUBLIC marks. Earlier clients have a common
-- coordinate system for evidence and a mark at each seed. Renaming the
-- marks or recoding the evidence uniformly does not change the test.
-- The fibers are Fin n. The mark distinguishes displayed presentations
-- as part of the client's data, not by inspecting its syntax.
module Marked {X M : Set} (eq : Equality X) (em : Equality M) (w : X → X) where
  Client = X → M
  lift : Client → Client
  lift D y = D (w y)

  flag : Client → X → Bool
  flag D y with eq (w (w y)) (w y) | em (D y) (D (w y))
  ... | yes _ | no _ = true
  ... | _ | yes _ = false
  ... | no _ | no _ = false

  move : Bool → (n : Nat) → Fin n → Fin n
  move false n v = v
  move true n v = twist n v

  t : (n : Nat) → Client → X → Fin n → Fin n
  t n D y = move (flag D y) n

  module S (n : Nat) = One w lift (λ _ _ → Fin n) (λ _ _ → refl) (t n)

  inverse : ∀ n D y v → t n D y (t n D y v) ≡ v
  inverse n D y v with flag D y
  ... | false = refl
  ... | true = involutive n v

  unchanged : ∀ n D y → D y ≡ D (w y) → ∀ v → t n D y v ≡ v
  unchanged n D y h v with eq (w (w y)) (w y) | em (D y) (D (w y))
  ... | yes _ | yes _ = refl
  ... | no _ | yes _ = refl
  ... | _ | no k = ⊥-elim (k h)

  constant : ∀ n m y v → t n (λ _ → m) y v ≡ v
  constant n m y = unchanged n (λ _ → m) y refl

  stationary : ∀ n D y → w y ≡ y → ∀ v → t n D y v ≡ v
  stationary n D y h = unchanged n D y (cong D (sym h))

  -- Any ordinary reassignment of the earlier context acts by
  -- precomposition. This includes noninjective maps and weakenings.
  open-action : ∀ {Γ : Set} (n : Nat) → (Γ → Client) → (Γ → X) →
                (Γ → Fin n) → Γ → Fin n
  open-action n d b v γ = t n (d γ) (b γ) (v γ)

  reindex : ∀ {Γ Δ : Set} (s : Δ → Γ) n d b v δ →
    open-action n d b v (s δ) ≡
    open-action n (λ z → d (s z)) (λ z → b (s z)) (λ z → v (s z)) δ
  reindex _ _ _ _ _ _ = refl

module Rename {X Y M N : Set} (dx : Equality X) (dy : Equality Y)
              (dm : Equality M) (dn : Equality N)
              (w : X → X) (u : Y → Y) (D : X → M) (F : Y → N)
              (e : Iso X Y) (g : Iso M N)
              (seed : ∀ y → to e (w y) ≡ u (to e y))
              (mark : ∀ y → to g (D y) ≡ F (to e y)) where
  module L = Marked dx dm w
  module R = Marked dy dn u

  private
    carry : ∀ {A B} (f : Iso A B) {x y v z} → to f x ≡ v → to f y ≡ z →
            x ≡ y → v ≡ z
    carry f a b h = trans (sym a) (trans (cong (to f) h) b)

    back : ∀ {A B} (f : Iso A B) {x y v z} → to f x ≡ v → to f y ≡ z →
           v ≡ z → x ≡ y
    back f a b h = iso-to-inj f (trans a (trans h (sym b)))

  same : ∀ y → L.flag D y ≡ R.flag F (to e y)
  same y with dx (w (w y)) (w y) | dm (D y) (D (w y)) |
              dy (u (u (to e y))) (u (to e y)) | dn (F (to e y)) (F (u (to e y)))
  ... | yes p | no h | yes q | no k = refl
  ... | yes p | no h | _ | yes k = ⊥-elim (h (back g (mark y)
    (trans (mark (w y)) (cong F (seed y))) k))
  ... | yes p | no h | no q | no k = ⊥-elim (q (carry e
    (trans (seed (w y)) (cong u (seed y))) (seed y) p))
  ... | yes _ | yes h | yes _ | yes k = refl
  ... | yes _ | yes h | no _ | yes k = refl
  ... | no _ | yes h | yes _ | yes k = refl
  ... | no _ | yes h | no _ | yes k = refl
  ... | yes _ | yes h | no q | no k = refl
  ... | no _ | yes h | no q | no k = refl
  ... | _ | yes h | yes q | no k = ⊥-elim (k (carry g (mark y)
    (trans (mark (w y)) (cong F (seed y))) h))
  ... | no p | no h | no q | yes _ = refl
  ... | no p | no h | no q | no _ = refl
  ... | no p | no h | yes q | _ = ⊥-elim (p (back e
    (trans (seed (w y)) (cong u (seed y))) (seed y) q))

  uniform : ∀ {n m} (f : Iso (Fin n) (Fin m)) y v →
            to f (L.t n D y v) ≡ R.t m F (to e y) (to f v)
  uniform f y v rewrite same y with R.flag F (to e y)
  ... | true = equivariant f v
  ... | false = refl

module Failure where
  data Seed : Set where b a c : Seed

  d : Equality Seed
  d b b = yes refl
  d b a = no (λ ())
  d b c = no (λ ())
  d a b = no (λ ())
  d a a = yes refl
  d a c = no (λ ())
  d c b = no (λ ())
  d c a = no (λ ())
  d c c = yes refl

  w : Seed → Seed
  w b = a
  w a = c
  w c = c

  D : Seed → Seed
  D b = b
  D a = b
  D c = c

  module M = Marked d d w
  module T = M.S.At 2 D b

  outer : T.Outer first ≡ last
  outer = refl
  inner : T.Inner first ≡ first
  inner = refl
  different : T.Commutes → ⊥
  different h = fzero≠fsuc (sym (h first))

  -- w is not an invertible presentation change of the marked history.
  noninvertible : (f : Iso Seed Seed) → (∀ y → to f y ≡ w y) → ⊥
  noninvertible f h with iso-to-inj f (trans (h a) (sym (h c)))
  ... | ()

-- Sharp criterion using only the FORWARD orbit of the supplied seed.
-- No access to predecessors or unused states. The comparison may inspect
-- recurrence of the actual seed, not just the sequence of public marks.
module Orbit {X M : Set} (dx : Equality X) (dm : Equality M) (w : X → X) where
  open import Agda.Builtin.Nat using (zero; suc)
  open import Agda.Builtin.Bool using (false; true; Bool)
  open import LawV2.SelfContainmentGenerativity using (subst)

  run : X → Nat → X
  run x zero = x
  run x (suc i) = w (run x i)

  shift : ∀ x i → run (w x) i ≡ w (run x i)
  shift x zero = refl
  shift x (suc i) = cong w (shift x i)

  record Same {A : Set} (u v : Nat → A) : Set where
    constructor both
    field
      forth : ∀ i j → u i ≡ u j → v i ≡ v j
      back : ∀ i j → v i ≡ v j → u i ≡ u j

  read : (X → M) → X → Nat → M
  read D x i = D (run x i)

  Rule = (X → M) → X → Bool
  record Local (f : Rule) : Set where
    field
      idle : ∀ D x → D x ≡ D (w x) → f D x ≡ false
      invariant : ∀ D x E y → Same (run x) (run y) → Same (read D x) (read E y) →
                  f D x ≡ f E y

  -- A family of finite, uniform tests. They inspect only two times
  -- on the orbit. Uniform relabeling cannot alter either comparison.
  test : Nat → Nat → Rule
  test i j D x with dm (D x) (D (w x)) | dx (run x i) (run x j)
  ... | no _ | yes _ = true
  ... | _ | _ = false

  silent : ∀ i j D x → D x ≡ D (w x) → test i j D x ≡ false
  silent i j D x h with dm (D x) (D (w x))
  ... | yes _ = refl
  ... | no k = ⊥-elim (k h)

  live : ∀ i j D x → (D x ≡ D (w x) → ⊥) → run x i ≡ run x j → test i j D x ≡ true
  live i j D x h p with dm (D x) (D (w x)) | dx (run x i) (run x j)
  ... | yes k | _ = ⊥-elim (h k)
  ... | no _ | no k = ⊥-elim (k p)
  ... | no _ | yes _ = refl

  absent : ∀ i j D x → (run x i ≡ run x j → ⊥) → test i j D x ≡ false
  absent i j D x h with dm (D x) (D (w x)) | dx (run x i) (run x j)
  ... | _ | yes k = ⊥-elim (h k)
  ... | yes _ | no _ = refl
  ... | no _ | no _ = refl

  allowed : ∀ i j → Local (test i j)
  Local.idle (allowed i j) = silent i j
  Local.invariant (allowed i j) D x E y s m with dm (D x) (D (w x)) | dx (run x i) (run x j)
  ... | yes e | _ = sym (silent i j E y (Same.forth m 0 1 e))
  ... | no h | yes e = sym (live i j E y (λ k → h (Same.back m 0 1 k)) (Same.forth s i j e))
  ... | no _ | no k = sym (absent i j E y (λ h → k (Same.back s i j h)))

  module At (D : X → M) (b : X) where
    a = w b
    E : X → M
    E x = D (w x)

    -- After cancelling the common final bit permutation, agreement
    -- of both routes is precisely this equation.
    Forced = ∀ f → Local f → f D a ≡ f E b
    Reflects = ∀ i j → run a i ≡ run a j → run b i ≡ run b j

    inactive : D a ≡ D (w a) → Forced
    inactive p f h = trans (Local.idle h D a p) (sym (Local.idle h E b p))

    matches : Same (read E b) (read D a)
    Same.forth matches i j p = trans (cong D (shift b i)) (trans p (sym (cong D (shift b j))))
    Same.back matches i j p = trans (sym (cong D (shift b i))) (trans p (cong D (shift b j)))

    enough : Reflects → Forced
    enough r f h = sym (Local.invariant h E b D a (both carries r) matches)
      where
      carries : ∀ i j → run b i ≡ run b j → run a i ≡ run a j
      carries i j e = trans (shift b i) (trans (cong w e) (sym (shift b j)))

    necessary : (D a ≡ D (w a) → ⊥) → Forced → Reflects
    necessary moves always i j e with dx (run b i) (run b j)
    ... | yes p = p
    ... | no k = ⊥-elim (clash (trans (sym (live i j D a moves e))
      (trans (always _ (allowed i j)) (absent i j E b k))))
      where
      clash : true ≡ false → ⊥
      clash ()

    injective : (∀ x y → w x ≡ w y → x ≡ y) → Forced
    injective inj = enough (λ i j e → inj _ _
      (trans (sym (shift b i)) (trans e (shift b j))))
