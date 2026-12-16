{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectTypedConstructors where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
import Wall1.ProjectStep as P
open K using (use)
open P using (R)
open import Wall1.ProjectTypedStrong
open import Wall1.ProjectTypedReducible

private variable
  V : Set
  p m z a t D : KTm V
  b : KTm (Lift V)

-- Index and motive need only terminate. The result may itself be
-- higher order. Strong evidence is threaded separately for induction.
private
  E-intro : (T : Shape) → Strong p → Strong m → Strong z →
            Val T m → Val T (use p m z)
  E-intro {p = p} {m} {z} T sp@(acc hp) sm@(acc hm) sz@(acc hz) v =
    neutral T use′ next
    where
    next : ∀ {u} → Fast (use p m z) u → Val T u
    next compute = v
    next (ap₁ (ap₁ (ap₁ ())))
    next (ap₁ (ap₁ (ap₂ h))) = E-intro T (hp h) sm sz v
    next (ap₁ (ap₂ h)) = E-intro T sp (hm h) sz (closed T h v)
    next (ap₂ h) = E-intro T sp sm (hz h) v

  R-intro : (T : Shape) → Strong z → Strong t → Val T t → Val T (R z t)
  R-intro {z = z} {t} T sz@(acc hz) st@(acc ht) v = neutral T reset′ next
    where
    next : ∀ {u} → Fast (R z t) u → Val T u
    next reset = v
    next (ap₁ (ap₁ ()))
    next (ap₁ (ap₂ h)) = R-intro T (hz h) st v
    next (ap₂ h) = R-intro T sz (ht h) (closed T h v)

val-use : (T : Shape) → Strong p → Val T m → Strong z → Val T (use p m z)
val-use T sp v sz = E-intro T sp (terminates T v) sz v

val-R : (T : Shape) → Strong z → Val T t → Val T (R z t)
val-R T sz v = R-intro T sz (terminates T v) v

strong-pi : Strong D → Strong b → Strong (k-pi D b)
strong-pi s@(acc f) t@(acc g) = acc λ where
  (pi₁ p) → strong-pi (f p) t
  (pi₂ p) → strong-pi s (g p)

Body : Shape → Shape → KTm (Lift V) → Set
Body A B b = ∀ {a} → Val A a → Val B (subst (K.one a) b)

-- A dummy argument is used only in the metaproof. No source term or
-- user substitution must mention global 2.
strong-body : (A B : Shape) (b : KTm (Lift V)) → Body A B b → Strong b
strong-body A B b fun = pull (K.one (k-global 2)) b (terminates B (fun (dummy A)))

private
  strong-lam : Strong D → Strong b → Strong (k-lam D b)
  strong-lam s@(acc f) t@(acc g) = acc λ where
    (lam₁ p) → strong-lam (f p) t
    (lam₂ p) → strong-lam s (g p)

  -- Do not assume reduction in the body under a lambda is forbidden.
  -- A step there survives instantiation at every reducible argument.
  expand : (A B : Shape) → Strong D → Strong b → Strong a →
           Body A B b → Val A a → Val B (k-app (k-lam D b) a)
  expand {D = D} {b} {a} A B s@(acc f) t@(acc g) r@(acc h) fun x =
    neutral B beta′ next
    where
    next : ∀ {u} → Fast (k-app (k-lam D b) a) u → Val B u
    next beta = fun x
    next (ap₁ (lam₁ p)) = expand A B (f p) t r fun x
    next (ap₁ (lam₂ p)) = expand A B s (g p) r
      (λ {y} vy → closed B (move (K.one y) p) (fun vy)) x
    next (ap₂ p) = expand A B s t (h p) fun (closed A p x)

val-lam : (A B : Shape) → Strong D → Body A B b → Val (A ⇒ B) (k-lam D b)
val-lam {b = b} A B s fun =
  let t = strong-body A B b fun
  in strong-lam s t , λ x → expand A B s t (terminates A x) fun x

strong-sigma : Strong D → Strong b → Strong (k-sigma D b)
strong-sigma s@(acc f) t@(acc g) = acc λ where
  (sum₁ p) → strong-sigma (f p) t
  (sum₂ p) → strong-sigma s (g p)

private
  -- A projection may contract immediately or after any reduction
  -- inside the pair, including changes to its annotation.
  pair-intro : (A B : Shape) → Strong D → Strong a → Strong t →
               Val A a → Val B t → Val (A ⊗ B) (k-pair D a t)
  pair-intro {D = D} {a} {t} A B s@(acc f) q@(acc g) r@(acc h) x y =
    acc (λ p → fst (next p)) , neutral A fst′ left , neutral B snd′ right
    where
    next : ∀ {u} → Fast (k-pair D a t) u → Val (A ⊗ B) u
    next (pair₀ p) = pair-intro A B (f p) q r x y
    next (pair₁ p) = pair-intro A B s (g p) r (closed A p x) y
    next (pair₂ p) = pair-intro A B s q (h p) x (closed B p y)

    left : ∀ {u} → Fast (k-fst (k-pair D a t)) u → Val A u
    left fstβ = x
    left (pr₁ p) = fst (snd (next p))

    right : ∀ {u} → Fast (k-snd (k-pair D a t)) u → Val B u
    right sndβ = y
    right (pr₂ p) = snd (snd (next p))

val-pair : (A B : Shape) → Strong D → Val A a → Val B t → Val (A ⊗ B) (k-pair D a t)
val-pair A B s x y = pair-intro A B s (terminates A x) (terminates B y) x y
