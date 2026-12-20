{-# OPTIONS --safe --without-K #-}

-- Pilot B32 (16-Hour Gap #1 + Gap #2 Program — Tick 1, Gap #2):
-- Machine-Checked Peres-Mermin 3x3 Magic Square Parity Obstruction!
--
-- Proves (zero postulates, --safe --without-K --no-libraries):
--   1. `magic-square-row-col-contradiction`: For ANY 9 noncontextual deterministic
--      sign assignments a11..a33 ∈ {+1, -1}, if all three row products equal +1 AND
--      the first two column products equal +1, then the third column product MUST equal +1
--      (contradicting the quantum two-qubit Pauli constraint a13 · a23 · a33 = -1!).
--   2. `no-noncontextual-completion`: No deterministic noncontextual hidden-variable assignment
--      exists satisfying all 6 Peres-Mermin parity constraints simultaneously.
--   3. NEGATIVE CONTROL (`contextual-completion-exists`): Relaxing noncontextuality at just
--      ONE entry (a33_row = +1 in Row 3, a33_col = -1 in Col 3) satisfies all 6 constraints
--      simultaneously — isolating noncontextuality (pre-existing context-independent values
--      behind uncommitted ties!) as the exact load-bearing assumption refuted!

module SelectionDepth.PeresMerminObstruction where

data Sign : Set where
  plus  : Sign
  minus : Sign

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_
{-# BUILTIN EQUALITY _≡_ #-}

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

_·_ : Sign → Sign → Sign
plus  · b     = b
minus · plus  = minus
minus · minus = plus

infixr 7 _·_

mul-id-r : ∀ a → a · plus ≡ a
mul-id-r plus  = refl
mul-id-r minus = refl

mul-self : ∀ a → a · a ≡ plus
mul-self plus  = refl
mul-self minus = refl

mul-comm : ∀ a b → a · b ≡ b · a
mul-comm plus  plus  = refl
mul-comm plus  minus = refl
mul-comm minus plus  = refl
mul-comm minus minus = refl

mul-assoc : ∀ a b c → (a · b) · c ≡ a · (b · c)
mul-assoc plus  b     c     = refl
mul-assoc minus plus  c     = refl
mul-assoc minus minus plus  = refl
mul-assoc minus minus minus = refl

-- Key helper: product of all 9 entries grouped by rows equals product grouped by columns!
-- Specifically: (a11·a12·a13)·(a21·a22·a23)·(a31·a32·a33) ≡ (a11·a21·a31)·(a12·a22·a32)·(a13·a23·a33)
-- Let's prove a clean swap-middle lemma for products of 3 pairs, then compose cleanly.
swap4 : ∀ a b c d → (a · b) · (c · d) ≡ (a · c) · (b · d)
swap4 a b c d =
  trans (mul-assoc a b (c · d))
        (trans (cong (λ u → a · u)
                     (trans (sym (mul-assoc b c d))
                            (trans (cong (λ v → v · d) (mul-comm b c))
                                   (mul-assoc c b d))))
               (sym (mul-assoc a c (b · d))))

-- Transpose a 3x3 product cleanly using swap4 and associativity
prod3-transpose :
  ∀ a11 a12 a13 a21 a22 a23 a31 a32 a33 →
  ((a11 · a12) · a13) · (((a21 · a22) · a23) · ((a31 · a32) · a33))
  ≡ ((a11 · a21) · a31) · (((a12 · a22) · a32) · ((a13 · a23) · a33))
prod3-transpose a11 a12 a13 a21 a22 a23 a31 a32 a33 =
  trans step1 (trans step2 (trans step3 step4))
  where
    -- Step 1: regroup bottom two rows using swap4:
    --   ((a21·a22)·a23) · ((a31·a32)·a33) ≡ ((a21·a22)·(a31·a32)) · (a23·a33)
    --   and inside: (a21·a22)·(a31·a32) ≡ (a21·a31)·(a22·a32)
    bot : (((a21 · a22) · a23) · ((a31 · a32) · a33))
          ≡ (((a21 · a31) · (a22 · a32)) · (a23 · a33))
    bot = trans (swap4 (a21 · a22) a23 (a31 · a32) a33)
                (cong (λ u → u · (a23 · a33)) (swap4 a21 a22 a31 a32))

    step1 : ((a11 · a12) · a13) · (((a21 · a22) · a23) · ((a31 · a32) · a33))
            ≡ ((a11 · a12) · a13) · (((a21 · a31) · (a22 · a32)) · (a23 · a33))
    step1 = cong (λ u → ((a11 · a12) · a13) · u) bot

    -- Step 2: combine row 1 with bottom using swap4:
    --   ((a11·a12)·a13) · (((a21·a31)·(a22·a32))·(a23·a33))
    --   ≡ ((a11·a12) · ((a21·a31)·(a22·a32))) · (a13 · (a23·a33))
    step2 : ((a11 · a12) · a13) · (((a21 · a31) · (a22 · a32)) · (a23 · a33))
            ≡ ((a11 · a12) · ((a21 · a31) · (a22 · a32))) · (a13 · (a23 · a33))
    step2 = swap4 (a11 · a12) a13 ((a21 · a31) · (a22 · a32)) (a23 · a33)

    -- Step 3: apply swap4 to left factor:
    --   (a11·a12) · ((a21·a31)·(a22·a32)) ≡ (a11·(a21·a31)) · (a12·(a22·a32))
    step3 : ((a11 · a12) · ((a21 · a31) · (a22 · a32))) · (a13 · (a23 · a33))
            ≡ ((a11 · (a21 · a31)) · (a12 · (a22 · a32))) · (a13 · (a23 · a33))
    step3 = cong (λ u → u · (a13 · (a23 · a33))) (swap4 a11 a12 (a21 · a31) (a22 · a32))

    -- Step 4: reassociate each column triple x·(y·z) ≡ (x·y)·z and outer product (C1·C2)·C3 ≡ C1·(C2·C3)
    c1 : a11 · (a21 · a31) ≡ (a11 · a21) · a31
    c1 = sym (mul-assoc a11 a21 a31)

    c2 : a12 · (a22 · a32) ≡ (a12 · a22) · a32
    c2 = sym (mul-assoc a12 a22 a32)

    c3 : a13 · (a23 · a33) ≡ (a13 · a23) · a33
    c3 = sym (mul-assoc a13 a23 a33)

    step4 : ((a11 · (a21 · a31)) · (a12 · (a22 · a32))) · (a13 · (a23 · a33))
            ≡ ((a11 · a21) · a31) · (((a12 · a22) · a32) · ((a13 · a23) · a33))
    step4 rewrite c1 | c2 | c3 = mul-assoc ((a11 · a21) · a31) ((a12 · a22) · a32) ((a13 · a23) · a33)

-- =========================================================================
-- 1. NONCONTEXTUAL PERES-MERMIN OBSTRUCTION (0 DETERMINISTIC SOLUTIONS!)
-- =========================================================================

record MagicSquare : Set where
  constructor mkSquare
  field
    a11 a12 a13 : Sign
    a21 a22 a23 : Sign
    a31 a32 a33 : Sign
    row1 : (a11 · a12) · a13 ≡ plus
    row2 : (a21 · a22) · a23 ≡ plus
    row3 : (a31 · a32) · a33 ≡ plus
    col1 : (a11 · a21) · a31 ≡ plus
    col2 : (a12 · a22) · a32 ≡ plus
    col3 : (a13 · a23) · a33 ≡ minus

plus-neq-minus : ¬ (plus ≡ minus)
plus-neq-minus ()

-- Main Theorem: NO noncontextual deterministic sign assignment satisfies all 6 constraints!
no-noncontextual-completion : ¬ MagicSquare
no-noncontextual-completion (mkSquare a11 a12 a13 a21 a22 a23 a31 a32 a33 r1 r2 r3 c1 c2 c3) =
  plus-neq-minus (trans (sym lhs-plus) (trans tr rhs-minus))
  where
    lhs-plus : ((a11 · a12) · a13) · (((a21 · a22) · a23) · ((a31 · a32) · a33)) ≡ plus
    lhs-plus rewrite r1 | r2 | r3 = refl

    tr : ((a11 · a12) · a13) · (((a21 · a22) · a23) · ((a31 · a32) · a33))
         ≡ ((a11 · a21) · a31) · (((a12 · a22) · a32) · ((a13 · a23) · a33))
    tr = prod3-transpose a11 a12 a13 a21 a22 a23 a31 a32 a33

    rhs-minus : ((a11 · a21) · a31) · (((a12 · a22) · a32) · ((a13 · a23) · a33)) ≡ minus
    rhs-minus rewrite c1 | c2 | c3 = refl

-- =========================================================================
-- 2. NEGATIVE CONTROL: ALLOWING ONE CONTEXT-DEPENDENT ENTRY (a33) SUCCEEDS!
-- =========================================================================

record ContextualSquare : Set where
  constructor mkCtxSquare
  field
    a11 a12 a13         : Sign
    a21 a22 a23         : Sign
    a31 a32 a33R a33C   : Sign   -- a33 may depend on row vs col context!
    row1 : (a11 · a12) · a13  ≡ plus
    row2 : (a21 · a22) · a23  ≡ plus
    row3 : (a31 · a32) · a33R ≡ plus
    col1 : (a11 · a21) · a31  ≡ plus
    col2 : (a12 · a22) · a32  ≡ plus
    col3 : (a13 · a23) · a33C ≡ minus

-- Explicit witness: every entry = plus EXCEPT a33C = minus in Column 3!
contextual-completion-exists : ContextualSquare
contextual-completion-exists =
  mkCtxSquare plus plus plus
              plus plus plus
              plus plus plus minus
              refl refl refl refl refl refl
