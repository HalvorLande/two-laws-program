{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutCompile where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutTrace
open import Wall1.ReadoutLiteral
open import Wall1.TransportAnchor using (pi; lam; app; sigma; pair; fst; snd)
open import Agda.Builtin.Nat using (_+_)
open import LawV2.GenericSubstitutionNaturality using (KTm; k-var; Lift; bound; free; cong₂)
open import Wall1.ReflectFixed using (Public)
open import Wall1.CoverPrefix using (count)
import Wall1.CoverPrefix as N
import Wall1.ReflectFixed as F
import Wall1.ReflectSyntax as R
import Wall1.CompositionSyntax as C

-- Parse and count the *literal* compiler image, with no stock
-- checking premise on that image. In particular a term whose type
-- required conversion at the constructor is included.
mass : Tree → Nat
mass (source _) = 1
mass (family t) = mass t
mass (branch a b c) = mass a + mass b + mass c
mass _ = 0

zero-count : ∀ {t} → Clear t → mass t ≡ 0
zero-count level = refl
zero-count unit = refl
zero-count pt = refl
zero-count (pred h) = zero-count h
zero-count (node a b c) rewrite zero-count a | zero-count b | zero-count c = refl

one-count : ∀ {t} → Good fibre t → mass t ≡ 1
one-count (leaf _) = refl
one-count (use-at a b t) rewrite zero-count a | one-count b | zero-count (clean t) = refl

private variable
  V : Set
  γ : R.Env V
  α ω : V → Nat
  ρ : Env
  t : KTm V

data Valid : Tree → Set where
  simple : ∀ {a} → Clear a → Valid a
  value : ∀ {e} → Valid (source e)
  step : ∀ {a b t} → Valid a → Valid b → Valid t → Valid (branch a b t)

ready : ∀ {k t} → Good k t → Valid t
ready (code q) = simple q
ready seed = simple pt
ready (leaf _) = value
ready (use-at a b t) = step (simple a) (ready b) (ready t)

branches : ∀ {a b t} → Valid (branch a b t) → Valid a × Valid b × Valid t
branches (simple (node a b t)) = simple a , (simple b , simple t)
branches (step a b t) = a , (b , t)

record Image {V : Set} (α ω : V → Nat) (n : Nat) (t : KTm V) (k : Nat) : Set where
  constructor seen
  field
    shape : Public α n t
    amount : count ω t ≡ k
open Image public

record Layout {V : Set} (ρ : Env) (γ : R.Env V) (α ω : V → Nat) : Set where
  field
    p : Image α ω 1 (R.head γ 0) 0
    first : Image α ω 0 (R.head γ 1) 1
    second : Image α ω 0 (R.head γ 2) 1
    place : ∀ i → Valid (ρ i) → Image α ω 0 (R.arg γ i) (mass (ρ i))
open Layout

private
  shift : ∀ {n k} → Image α ω n t k →
    Image (F.extend α) (F.extend ω) n (C.up t) k
  shift {ω = ω} (seen p h) = seen (F.ren free (λ _ → refl) p) (trans (recount {ρ = free} {F.extend ω} {ω = ω} (λ _ → refl) p) h)
    where
    open import LawV2.GenericSubstitutionNaturality using (rename; lift-ren)
    recount : ∀ {V W n} {ρ : V → W} {δ : W → Nat} {α ω : V → Nat} {t} →
           (∀ i → δ (ρ i) ≡ ω i) → Public α n t → count δ (R.rename ρ t) ≡ count ω t
    recount h F.level = refl
    recount h F.unit = refl
    recount h F.star = refl
    recount h (F.name i) = h i
    recount {ρ = ρ} {δ} {ω = ω} h (F.motive a) =
      recount {ρ = lift-ren ρ} {F.extend δ} {ω = F.extend ω} (λ { bound → refl ; (free i) → h i }) a
    recount {ρ = ρ} {δ} {ω = ω} h (F.feed f a) =
      cong₂ _+_ (recount {ρ = ρ} {δ} {ω = ω} h f) (recount {ρ = ρ} {δ} {ω = ω} h a)

above : Layout ρ γ α ω → Layout (push star ρ) (R.bind γ) (F.extend α) (F.extend ω)
p (above h) = shift (p h)
first (above h) = shift (first h)
second (above h) = shift (second h)
place (above h) zero q = seen (F.name bound) refl
place (above h) (suc i) q = shift (place h i q)

private
  absurd : ∀ {A : Set} → Valid bad → A
  absurd (simple ())

compile : Layout ρ γ α ω → ∀ e → Valid (val world ρ e) →
          Image α ω 0 (R.emit γ e) (mass (val world ρ e))
compile h (sort _) _ = seen F.level refl
compile h unit-type _ = seen F.unit refl
compile h point _ = seen F.star refl
compile h (local i) q = place h i q
compile h (meta 0 []) q = absurd q
compile h (meta 0 (e ∷ [])) (simple (pred a)) with p h | compile h e (simple a)
... | seen f k | seen t j = seen (F.feed f t) (cong₂ _+_ k j)
compile h (meta 0 (_ ∷ _ ∷ _)) q = absurd q
compile h (meta 1 []) q = first h
compile h (meta 1 (_ ∷ _)) q = absurd q
compile h (meta 2 []) q = second h
compile h (meta 2 (_ ∷ _)) q = absurd q
compile h (meta (suc (suc (suc _))) _) q = absurd q
compile h (elim A b t) q with branches q
... | a , (m , u) with compile (above h) A a | compile h b m | compile h t u
... | seen f i | seen g j | seen r k =
  seen (F.feed (F.feed (F.motive f) g) r) (cong₂ _+_ (cong₂ _+_ i j) k)
compile h (pi _ _) q = absurd q
compile h (lam _ _) q = absurd q
compile h (app _ _) q = absurd q
compile h (sigma _ _) q = absurd q
compile h (pair _ _ _) q = absurd q
compile h (fst _) q = absurd q
compile h (snd _) q = absurd q

-- Precisely the names used in the earlier binary-selector test.
head : Nat → N.Name
head zero = N.P
head 1 = N.v
head _ = N.w

locals′ : Nat → N.Name
locals′ zero = N.y
locals′ _ = N.x

target = R.env (λ i → k-var (head i)) (λ i → k-var (locals′ i))
emit = R.emit target

literal : Layout (names 2) target N.ar N.weight
p literal = seen (F.name _) refl
first literal = seen (F.name _) refl
second literal = seen (F.name _) refl
place literal zero h = seen (F.name _) refl
place literal 1 h = seen (F.name _) refl
place literal (suc (suc _)) h = absurd h

readout : ∀ {p e} → Der p Γ (inputs 2) e unit-type → Image N.ar N.weight 0 (emit e) 0
readout {e = e} d with checked d
... | u with compile literal e (ready u)
... | seen r h = seen r (trans h (zero-count (clean u)))

predicate : ∀ {p e i} → Der p Γ (inputs 2) e (sort i) → Image N.ar N.weight 0 (emit e) 0
predicate {e = e} d with checked d
... | u with compile literal e (ready u)
... | seen r h = seen r (trans h (zero-count (pure u)))

selector : ∀ {p e} → Der p Γ (inputs 2) e A → Image N.ar N.weight 0 (emit e) 1
selector {e = e} d with checked d
... | u with compile literal e (ready u)
... | seen r h = seen r (trans h (one-count u))
