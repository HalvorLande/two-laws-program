{-# OPTIONS --safe --without-K #-}

-- Adequacy at the terminal context y : Unit, Q : [Unit] Type,
-- d : Q(x). The candidate can be any term in the earlier direct
-- SuffixSyntax language, with arbitrary motive and nested eliminations.
module Wall1.TerminalEvidence where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (_×_; _,_; ¬_; inl; inr; sym; trans; cong)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence using
  (_↝_; at; cast; use; then-do; change; Dec; decide; cycle)
import Wall1.SuffixSyntax as D
import Wall1.PointSyntax as U

private
  variable
    x y : Term zero
    i j : U.Tm ⊤
    e : D.Expr ⊤ ⊤

index : Term zero → U.Tm ⊤
index star = U.pt
index z = U.v tt
index (R a b) = U.rec (index a) (index b)

term : U.Tm ⊤ → Term zero
term U.pt = star
term (U.v tt) = z
term (U.rec a b) = R (term a) (term b)

back-index : (x : Term zero) → term (index x) ≡ x
back-index star = refl
back-index z = refl
back-index (R a b) rewrite back-index a | back-index b = refl

preserve : x ≈ y → index x U.≈ index y
preserve (beta a) = U.beta (index a)
preserve same = U.same
preserve (back h) = U.flip (preserve h)
preserve (join h k) = U.chain (preserve h) (preserve k)
preserve (under h k) = U.both (preserve h) (preserve k)

reflect : i U.≈ j → term i ≈ term j
reflect U.same = same
reflect (U.flip h) = back (reflect h)
reflect (U.chain h k) = join (reflect h) (reflect k)
reflect (U.both h k) = under (reflect h) (reflect k)
reflect (U.beta a) = beta (term a)

private
  motive : Body zero → D.Motive ⊤
  motive first = U.v D.here
  motive second = U.pt
  motive point = U.pt
  motive neutral = U.v (D.old tt)
  motive (rec a b) = U.rec (motive a) (motive b)

  indexed : ∀ A x → (motive A D.[ index x ]) ≡ index (at A x)
  indexed first x = refl
  indexed second x = refl
  indexed point x = refl
  indexed neutral x = refl
  indexed (rec a b) x rewrite indexed a x | indexed b x = refl

  body-of : D.Motive ⊤ → Body zero
  body-of (U.v D.here) = first
  body-of (U.v (D.old tt)) = neutral
  body-of U.pt = point
  body-of (U.rec a b) = rec (body-of a) (body-of b)

  evaluated : ∀ A i → at (body-of A) (term i) ≡ term (A D.[ i ])
  evaluated (U.v D.here) i = refl
  evaluated (U.v (D.old tt)) i = refl
  evaluated U.pt i = refl
  evaluated (U.rec a b) i rewrite evaluated a i | evaluated b i = refl

-- Compile a derivation by threading the current term itself through
-- each call. Conversely, extract a path from any checked raw expression.
module From (δ : ⊤ → U.Tm ⊤) where
  Out : Term zero → Set
  Out x = Σ (D.Expr ⊤ ⊤) λ e → D.Check δ e (index x)

  extend : x ↝ y → Out x → Out y
  extend (cast h) (e , c) = e , D.conv c (preserve h)
  extend (use A t) (e , c) = D.call (motive A) e (index t) ,
    D.cast (D.use (motive A) (index t) (D.cast c (sym (indexed A star)))) (indexed A t)
  extend (then-do h k) p = extend k (extend h p)

  extract : D.Check δ e i → term (δ tt) ↝ term i
  extract (D.input tt) = cast same
  extract (D.use A t c) = then-do (extract c)
    (change (evaluated A U.pt) (evaluated A t) (use (body-of A) (term t)))
  extract (D.conv c h) = then-do (extract c) (cast (reflect h))

Delivers : Term zero → Term zero → Set
Delivers x = From.Out (λ _ → index x)

build : x ↝ y → Delivers x y
build {x} h = From.extend (λ _ → index x) h (D.arg tt , D.input tt)

read : Delivers x y → x ↝ y
read {x} {y} (e , c) =
  change (back-index x) (back-index y) (From.extract (λ _ → index x) c)

solve : (x y : Term zero) → Dec (Delivers x y)
solve x y with decide x y
... | inl h = inl (build h)
... | inr k = inr (λ p → k (read {x} {y} p))

both : Delivers x y → Delivers y x → x ≈ y
both {x} {y} h k = cycle (read {x} {y} h) (read {y} {x} k)

-- Requiring the actual result to compute back to the original d
-- in the OPEN context is strictly stronger than requesting any result.
-- Forget the family by interpreting all evidence variables as points.
private
  split : ∀ (a b : U.Tm ⊤) → U.step a b ≡ U.pt → (a ≡ U.pt) × (b ≡ U.pt)
  split a U.pt h = h , refl
  split a (U.v _) ()
  split a (U.rec _ _) ()

  fixed-index : ∀ {δ : ⊤ → U.Tm ⊤} → D.Check δ e i →
    D.forget (λ _ → U.pt) e U.≈ U.pt → δ tt U.≈ i
  fixed-index (D.input tt) h = U.same
  fixed-index (D.conv c k) h = U.chain (fixed-index c h) k
  fixed-index (D.use {b = b} A t c) h
    with split (U.nf (D.forget (λ _ → U.pt) b)) (U.nf t) (U.sound h)
  ... | eb , et = U.chain (fixed-index c (U.complete eb)) (U.respect same-map A)
    where
    same-map : ∀ j → D.eval U.pt j U.≈ D.eval t j
    same-map D.here = U.flip (U.complete et)
    same-map (D.old _) = U.same

Fixed : Term zero → Term zero → Set
Fixed x y = Σ (D.Expr ⊤ ⊤) λ e →
  (D.Check (λ _ → index x) e (index y)) × (e D.≃ D.arg tt)

fixed-only : Fixed x y → x ≈ y
fixed-only {x} {y} (e , c , eq) = join (back (identical (back-index x)))
  (join (reflect (fixed-index c (D.forget-eq (λ _ → U.pt) eq))) (identical (back-index y)))

fixed-if : x ≈ y → Fixed x y
fixed-if h = D.arg tt , D.conv (D.input tt) (preserve h) , D.rid

point-to-neutral : Delivers star z
point-to-neutral = build (use first z)

cannot-keep : ¬ Fixed star z
cannot-keep h with sound (fixed-only {star} {z} h)
... | ()

cannot-go-back : ¬ Delivers z star
cannot-go-back h with sound (both {star} {z} point-to-neutral h)
... | ()
