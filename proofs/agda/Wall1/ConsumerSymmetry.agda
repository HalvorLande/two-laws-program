{-# OPTIONS --safe --without-K #-}

-- Which of the proposed changes of fiber actually exist in the
-- homogeneous Unit grammar? X are the base variables specialized to the
-- point, Y are *all* the variables still free at that specialization.
module Wall1.ConsumerSymmetry where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using
  (⊥; _⊎_; inl; inr; cong; sym; trans)
open import Wall1.PointSyntax

private variable X Y Z : Set

right : ∀ a → a + zero ≡ a
right zero = refl
right (suc a) = cong suc (right a)

push : ∀ a b → a + suc b ≡ suc (a + b)
push zero b = refl
push (suc a) b = cong suc (push a b)

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c = cong suc (assoc a b c)

swap : ∀ a b → a + b ≡ b + a
swap zero b = sym (right b)
swap (suc a) b = trans (cong suc (swap a b)) (sym (push b a))

shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuffle a b c d rewrite assoc a b (c + d) | assoc a c (b + d)
                      | sym (assoc b c d) | swap b c | assoc c b d = refl

cancel : ∀ a b → a + b ≡ a → b ≡ zero
cancel zero b e = e
cancel (suc a) b e = cancel a b (smaller e)
  where
  smaller : ∀ {m n} → suc m ≡ suc n → m ≡ n
  smaller refl = refl

-- The beta equation preserves every weighted occurrence count.
weight : (X → Nat) → Tm X → Nat
weight k pt = zero
weight k (v x) = k x
weight k (rec a b) = weight k a + weight k b

preserved : (k : X → Nat) {a b : Tm X} → a ≈ b → weight k a ≡ weight k b
preserved k same = refl
preserved k (flip h) = sym (preserved k h)
preserved k (chain h j) = trans (preserved k h) (preserved k j)
preserved k (both h j) rewrite preserved k h | preserved k j = refl
preserved k (beta a) = right (weight k a)

add : (i j : X → Nat) (t : Tm X) →
  weight (λ x → i x + j x) t ≡ weight i t + weight j t
add i j pt = refl
add i j (v x) = refl
add i j (rec a b) rewrite add i j a | add i j b =
  shuffle (weight i a) (weight j a) (weight i b) (weight j b)

via : (σ : X → Tm Y) (k : Y → Nat) (w : X → Nat) →
  (∀ x → weight k (σ x) ≡ w x) → (t : Tm X) →
  weight k (plug σ t) ≡ weight w t
via σ k w e pt = refl
via σ k w e (v x) = e x
via σ k w e (rec a b) rewrite via σ k w e a | via σ k w e b = refl

module Context (X Y : Set) where
  V = X ⊎ Y

  pin : V → Tm Y
  pin (inl x) = pt
  pin (inr y) = v y

  base : V → Nat
  base (inl x) = 1
  base (inr y) = 0

  -- When the lower bound vanishes, dropping all base variables has
  -- literally no effect after weakening back into the original context.
  absent : (t : Tm V) → weight base t ≡ zero →
    t ≡ plug (λ y → v (inr y)) (plug pin t)
  absent (v (inl x)) ()
  absent (v (inr y)) h = refl
  absent pt h = refl
  absent (rec a b) h with weight base a in e
  ... | suc _ = impossible h
    where impossible : ∀ {A : Set} {m} → suc m ≡ zero → A
          impossible ()
  ... | zero = lift (absent a e) (absent b h)
    where
    lift : ∀ {a b c d : Tm V} → a ≡ b → c ≡ d → rec a c ≡ rec b d
    lift refl refl = refl

  rigid : (t : Tm V) (y : Y) → plug pin t ≈ v y → weight base t ≡ zero →
    t ≈ v (inr y)
  rigid t y h z = chain (identical (absent t z)) (along (λ k → v (inr k)) h)
    where
    identical : ∀ {a b : Tm V} → a ≡ b → a ≈ b
    identical refl = same

  contribution : (k : Y → Nat) → V → Nat
  contribution k (inl _) = zero
  contribution k (inr y) = k y

  pinned : (k : Y → Nat) (t : Tm V) (y : Y) → plug pin t ≈ v y →
    weight (contribution k) t ≡ k y
  pinned k t y h = trans (sym (via pin k (contribution k) cases t)) (preserved k h)
    where
    cases : ∀ i → weight k (pin i) ≡ contribution k i
    cases (inl _) = refl
    cases (inr _) = refl

  -- An arbitrary tuple of candidate answers. The ambient context Z can
  -- contain further variables. The base inputs are retained as variables.
  module Images (vars : X → Z) (answer : Y → Tm Z) where
    insert : V → Tm Z
    insert (inl x) = v (vars x)
    insert (inr y) = answer y

    size : Tm Z → Nat
    size = weight (λ _ → 1)

    charges : Y → Nat
    charges y = size (answer y)

    costs : ∀ i → size (insert i) ≡ contribution charges i + base i
    costs (inl _) = refl
    costs (inr y) = sym (right (charges y))

    -- Exact additive excess, independent of the chosen answers.
    excess : (t : Tm V) (y : Y) → plug pin t ≈ v y →
      size (plug insert t) ≡ size (answer y) + weight base t
    excess t y h = trans (via insert (λ _ → 1) _ costs t)
      (trans (add (contribution charges) base t)
             (cong (λ n → n + weight base t) (pinned charges t y h)))

    fixed : (t : Tm V) (y : Y) → plug pin t ≈ v y →
      plug insert t ≈ answer y → t ≈ v (inr y)
    fixed t y h e = rigid t y h (cancel _ _
      (trans (sym (excess t y h)) (preserved (λ _ → 1) e)))

  -- Even a one-sided inverse over the same base forces identity. No
  -- assumption on the restriction of that inverse to the point is needed.
  module Undo (back : Y → Tm V) where
    open Images inl back

    retract : (t : Tm V) (y : Y) → plug pin t ≈ v y →
      plug insert t ≈ v (inr y) → t ≈ v (inr y)
    retract t y h e = rigid t y h (small (size (back y)) (weight base t) eq live)
      where
      eq : size (back y) + weight base t ≡ 1
      eq = trans (sym (excess t y h)) (preserved (λ _ → 1) e)

      live : size (back y) ≡ 0 → ⊥
      live z = one-not-zero (trans (sym (preserved (contribution (λ _ → 1)) e))
        (trans (via insert (contribution (λ _ → 1)) _ cost t)
               (trans (pinned charge t y h) (vanish (back y) z))))
        where
        one-not-zero : 1 ≡ 0 → ⊥
        one-not-zero ()
        charge : Y → Nat
        charge i = weight (contribution (λ _ → 1)) (back i)
        cost : ∀ i → weight (contribution (λ _ → 1)) (insert i) ≡ contribution charge i
        cost (inl _) = refl
        cost (inr _) = refl
        vanish : (a : Tm V) → size a ≡ 0 → weight (contribution (λ _ → 1)) a ≡ 0
        vanish pt _ = refl
        vanish (v _) ()
        vanish (rec a b) z with size a in u
        ... | suc _ = impossible z
          where impossible : ∀ {A : Set} {m} → suc m ≡ zero → A
                impossible ()
        ... | zero rewrite vanish a u | vanish b z = refl

      small : ∀ a b → a + b ≡ 1 → (a ≡ 0 → ⊥) → b ≡ 0
      small zero b e nz with nz refl
      ... | ()
      small (suc zero) b refl nz = refl
      small (suc (suc _)) b () nz

-- In fact every two-sided invertible substitution in this grammar acts
-- by a bijection of variables, with no assumption on the point fiber.
module Iso (f : X → Tm Y) (g : Y → Tm X)
           (gf : ∀ x → plug g (f x) ≈ v x)
           (fg : ∀ y → plug f (g y) ≈ v y) where
  open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

  reflects-point : (t : Tm Y) → plug g t ≈ pt → t ≈ pt
  reflects-point t h = chain (flip (back t)) (along f h)
    where
    back : (a : Tm Y) → plug f (plug g a) ≈ a
    back pt = same
    back (v y) = fg y
    back (rec a b) = both (back a) (back b)

  -- A composite can reduce to a variable only by deleting point
  -- arguments along its left spine. Invertibility reflects each deletion.
  split-step : ∀ (a b : Tm X) x → step a b ≡ v x →
    Σ (a ≡ v x) (λ _ → b ≡ pt)
  split-step a pt x e = e , refl
  split-step a (v _) x ()
  split-step a (rec _ _) x ()

  atomic : (t : Tm Y) (x : X) → plug g t ≈ v x → Σ Y (λ y → t ≈ v y)
  atomic (v y) x h = y , same
  atomic pt x h with sound h
  ... | ()
  atomic (rec a b) x h with split-step (nf (plug g a)) (nf (plug g b)) x (sound h)
  ... | l , r with atomic a x (complete l)
  ...   | y , p = y , chain (both p (reflects-point b (complete r))) (beta _)

  name : X → Y
  name x = fst (atomic (f x) x (gf x))

  rename : ∀ x → f x ≈ v (name x)
  rename x = snd (atomic (f x) x (gf x))

  inverse : ∀ x → g (name x) ≈ v x
  inverse x = chain (flip (along g (rename x))) (gf x)

  retract : (back : Y → X) → (∀ y → g y ≈ v (back y)) → ∀ x → back (name x) ≡ x
  retract back h x = strip (sound (chain (flip (h (name x))) (inverse x)))
    where
    strip : ∀ {a b : X} → v a ≡ v b → a ≡ b
    strip refl = refl

module Example where
  open import Agda.Builtin.Unit using (⊤; tt)
  open Context ⊤ ⊤

  x y t : Tm V
  x = v (inl tt)
  y = v (inr tt)
  t = rec y x

  preserves : plug pin t ≈ v tt
  preserves = beta _

  moves : t ≈ y → ⊥
  moves e with sound e
  ... | ()

  no-fixed : (a : Tm V) → plug (Images.insert inl (λ _ → a)) t ≈ a → ⊥
  no-fixed a e = moves (Images.fixed inl (λ _ → a) t tt preserves e)

  no-undo : (a : Tm V) → plug (Images.insert inl (λ _ → a)) t ≈ y → ⊥
  no-undo a e = moves (Undo.retract (λ _ → a) t tt preserves e)

-- The semantic swap fails even if the proposed implementation need only
-- agree on underlying values in the larger model. At constant U the
-- chosen action is Boolean disjunction (the second default is true).
module Underlying where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Wall1.ConsumerAction using (twist)
  import Wall1.ConsumerModel as M

  join : Bool → Bool → Bool
  join a false = a
  join a true = true

  open import Agda.Builtin.Sigma using (_,_)

  module Const = M.Product {M.U} (λ _ → M.U)

  agrees : ∀ m x → join m x ≡ M.Tm.val
    (Const.open-at (Const.Use (M.term (λ u → u) (λ _ h → h)))) (m , x)
  agrees m false = refl
  agrees m true = refl

  run : (X → Bool) → Tm X → Bool
  run ρ pt = false
  run ρ (v x) = ρ x
  run ρ (rec a b) = join (run ρ a) (run ρ b)

  -- Any input assignment can be raised to the all-true assignment.
  persists : (ρ : X → Bool) (t : Tm X) → run ρ t ≡ true →
    run (λ _ → true) t ≡ true
  persists ρ pt ()
  persists ρ (v i) e = refl
  persists ρ (rec a b) h with run ρ b in e
  ... | true rewrite persists ρ b e = refl
  ... | false rewrite persists ρ a h = any (run (λ _ → true) b)
    where
    any : ∀ x → join true x ≡ true
    any false = refl
    any true = refl

  -- false names the base input, true names the fiber variable.
  cannot-implement : (t : Tm Bool) →
    (∀ ρ → run ρ t ≡ twist (ρ false) (ρ true)) → ⊥
  cannot-implement t h = impossible
    (trans (sym (persists (λ b → b) t (h (λ b → b)))) (h (λ _ → true)))
    where
    impossible : true ≡ false → ⊥
    impossible ()
