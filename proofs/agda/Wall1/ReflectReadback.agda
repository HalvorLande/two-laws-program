{-# OPTIONS --safe --without-K #-}

module Wall1.ReflectReadback where

open import Wall1.ReflectSyntax
import Wall1.ReturnSyntax as R
open import Wall1.ReflectFusion using (binder)
import Wall1.SpecializeDiamond as S
import Wall1.ConsumerSyntax as K

private variable V : Set

decode : Name → List Expr → Expr
decode (pos i) _ = local i
decode (slot i) as = meta i as

-- A left inverse on public images. Outside that domain this total
-- function is not a parser and its defaults grant no authority.
read-at : (V → Name) → KTm V → List Expr → Expr
read-at r (k-var x) as = decode (r x) as
read-at r (k-sort i) _ = sort i
read-at r k-unit-ty _ = unit-type
read-at r k-unit _ = point
read-at r (k-global 0) (A ∷ b ∷ t ∷ []) = elim A b t
read-at r (k-lam _ a) _ = read-at (under-name r) a []
read-at r (k-app f a) as = read-at r f (read-at r a [] ∷ as)
read-at r _ _ = point

mutual
  recover : (F : Frame V) → ∀ {e} → Face e → read-at (read F) (code F e) [] ≡ e
  recover F universe = refl
  recover F (variable′ {i}) rewrite back-l F i = refl
  recover F (named {i} as) rewrite read-feed F i as | back-g F i = refl
  recover F owner = refl
  recover F star = refl
  recover F (action {A} a b t) rewrite binder F A =
    cong₃ elim (recover (fresh F) a) (recover F b) (recover F t)

  read-feed : (F : Frame V) → ∀ i {as} → Faces as →
    read-at (read F) (feed (view F) (k-var (global F i)) as) [] ≡ decode (read F (global F i)) as
  read-feed F i as = spine F as (k-var (global F i))

  spine : (F : Frame V) → ∀ {as} → Faces as → ∀ f →
    read-at (read F) (feed (view F) f as) [] ≡ read-at (read F) f as
  spine F []ᶠ f = refl
  spine F (_∷ᶠ_ {x} a as) f rewrite spine F as (k-app f (code F x)) | recover F a = refl

data Neutral {V : Set} : KTm V → Set where
  name : ∀ {x} → Neutral (k-var x)
  symbol : ∀ {g} → Neutral (k-global g)
  more : ∀ {f a} → Neutral f → S.Normal a → Neutral (k-app f a)

normal : ∀ {t : KTm V} → Neutral t → S.Normal t
normal name ()
normal symbol ()
normal (more f a) (K.ap₁ p) = normal f p
normal (more f a) (K.ap₂ p) = a p
normal (more () a) K.beta

fn : ∀ {A : KTm V} {b} → S.Normal A → S.Normal b → S.Normal (k-lam A b)
fn a b (K.lam₁ p) = a p
fn a b (K.lam₂ p) = b p

mutual
  clean : (F : Frame V) → ∀ {e} → Face e → S.Normal (code F e)
  clean F universe = λ ()
  clean F variable′ = λ ()
  clean F (named as) = normal (neutral F as name)
  clean F owner = λ ()
  clean F star = λ ()
  clean F (action {A} a b t) rewrite binder F A =
    normal (more (more (more symbol (fn (λ ()) (clean (fresh F) a)))
                       (clean F b)) (clean F t))

  neutral : (F : Frame V) → ∀ {as f} → Faces as → Neutral f → Neutral (feed (view F) f as)
  neutral F []ᶠ h = h
  neutral F (a ∷ᶠ as) h = neutral F as (more h (clean F a))

faithful : (F : Frame V) → ∀ {e a} → Face e → Face a → code F e S.≈ code F a → e ≡ a
faithful F e a h = trans (sym (recover F e))
  (trans (cong (λ t → read-at (read F) t []) (S.unique (clean F e) (clean F a) h))
         (recover F a))

-- The surface grammar is closed under local and slot substitutions.
mutual
  renamed : ∀ ρ {e} → Face e → Face (ren ρ e)
  renamed ρ universe = universe
  renamed ρ variable′ = variable′
  renamed ρ (named as) = named (renamed* ρ as)
  renamed ρ owner = owner
  renamed ρ star = star
  renamed ρ (action a b t) =
    action (renamed (R.lift ρ) a) (renamed ρ b) (renamed ρ t)

  renamed* : ∀ ρ {as} → Faces as → Faces (renames ρ as)
  renamed* ρ []ᶠ = []ᶠ
  renamed* ρ (a ∷ᶠ as) = renamed ρ a ∷ᶠ renamed* ρ as

All : Images → Set
All ρ = ∀ i → Face (ρ i)

pushed : ∀ {ρ a} → Face a → All ρ → All (push a ρ)
pushed a h zero = a
pushed a h (suc i) = h i

loaded : ∀ {ρ as} → All ρ → Faces as → All (load ρ as)
loaded h []ᶠ = h
loaded h (a ∷ᶠ as) = loaded (pushed a h) as

mutual
  plugged : ∀ {ρ e} → All ρ → Face e → Face (plug ρ e)
  plugged h universe = universe
  plugged h (variable′ {i}) = h i
  plugged h (named as) = named (plugged* h as)
  plugged h owner = owner
  plugged h star = star
  plugged {ρ} h (action a b t) = action (plugged {raise-images ρ}
    (λ { zero → variable′ ; (suc i) → renamed suc (h i) }) a) (plugged h b) (plugged h t)

  plugged* : ∀ {ρ as} → All ρ → Faces as → Faces (plugs ρ as)
  plugged* h []ᶠ = []ᶠ
  plugged* h (a ∷ᶠ as) = plugged h a ∷ᶠ plugged* h as
