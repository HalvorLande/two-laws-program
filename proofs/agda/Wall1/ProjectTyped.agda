{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectTyped where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
import Wall1.ProjectStep as P
open K using (use)
open P using (R)
open import Wall1.ProjectTypedStrong
open import Wall1.ProjectTypedReducible
open Wall1.ProjectTypedReducible public using (Shape; ground; _⇒_; _⊗_)
open import Wall1.ProjectTypedConstructors
open import Wall1.CompositionSyntax using (up)
open import Wall1.FunIndexBackend using (C; d; F)
open import Wall1.ReadoutReceiptObservation using (const)
import Wall1.ProjectLocal as Local

-- A sufficient syntactic certificate on the actual annotated KTm.
-- It checks simple application shapes, with a common ground shape
-- for Unit, atomic payloads, and type expressions. It also checks
-- annotations and motives, including their open bodies. There is
-- no claim that a dependent judgment yields this certificate, or
-- that this certificate by itself establishes dependent typing.
private variable
  V W : Set
  Γ : V → Shape
  Δ : W → Shape
  A B T : Shape
  t u v D p m z x y : KTm V

extend : (V → Shape) → Shape → Lift V → Shape
extend Γ A bound = A
extend Γ A (free i) = Γ i

data Der {V : Set} (Γ : V → Shape) : KTm V → Shape → Set where
  var : ∀ {i} → Der Γ (k-var i) (Γ i)
  point : Der Γ k-unit ground
  owner : Der Γ k-unit-ty ground
  sort : ∀ {l} → Der Γ (k-sort l) ground
  pi : ∀ {A D b} → Der Γ D ground → Der (extend Γ A) b ground →
       Der Γ (k-pi D b) ground
  lam : ∀ {A B D b} → Der Γ D ground → Der (extend Γ A) b B →
        Der Γ (k-lam D b) (A ⇒ B)
  app : ∀ {A B f a} → Der Γ f (A ⇒ B) → Der Γ a A → Der Γ (k-app f a) B
  elim : ∀ {T p m z} → Der Γ p (ground ⇒ ground) → Der Γ m T →
         Der Γ z ground → Der Γ (use p m z) T
  project : ∀ {T z x} → Der Γ z ground → Der Γ x T → Der Γ (R z x) T
  sigma : ∀ {A D b} → Der Γ D ground → Der (extend Γ A) b ground →
          Der Γ (k-sigma D b) ground
  pair : ∀ {A B D a b} → Der Γ D ground → Der Γ a A → Der Γ b B →
         Der Γ (k-pair D a b) (A ⊗ B)
  first : ∀ {A B p} → Der Γ p (A ⊗ B) → Der Γ (k-fst p) A
  second : ∀ {A B p} → Der Γ p (A ⊗ B) → Der Γ (k-snd p) B

private
  -- Instantiate under the binder at an arbitrary reducible argument.
  -- Avoid any assumption that the range environment is closed.
  Images : (V → Shape) → Sub V W → Set
  Images Γ σ = ∀ i → Val (Γ i) (σ i)

  push : Sub V W → KTm W → Sub (Lift V) W
  push σ x bound = x
  push σ x (free i) = σ i

  extend-images : {σ : Sub V W} {Γ : V → Shape} {x : KTm W} →
                  Images Γ σ → Val A x → Images (extend Γ A) (push σ x)
  extend-images h v bound = v
  extend-images h v (free i) = h i

  open-body : (σ : Sub V W) (b : KTm (Lift V)) (x : KTm W) →
              subst (K.one x) (subst (lift-sub σ) b) ≡ subst (push σ x) b
  open-body σ b x = trans (subst-comp (K.one x) (lift-sub σ) b)
    (subst-cong (λ { bound → refl ; (free i) → K.unpack (σ i) x }) b)

  cast : (A : Shape) → t ≡ u → Val A t → Val A u
  cast _ refl v = v

fundamental : Der Γ t T → ∀ {W} (σ : Sub _ W) → Images Γ σ → Val T (subst σ t)
fundamental (var {i}) σ h = h i
fundamental point σ h = acc (λ ())
fundamental owner σ h = acc (λ ())
fundamental sort σ h = acc (λ ())
fundamental (pi {A} {b = b} d e) σ h = strong-pi (fundamental d σ h)
  (strong-body A ground (subst (lift-sub σ) b) λ {x} v →
    cast ground (sym (open-body σ b x)) (fundamental e (push σ x) (extend-images h v)))
fundamental (lam {A} {B} {b = b} d e) σ h = val-lam A B (fundamental d σ h)
  (λ {x} v → cast B (sym (open-body σ b x))
    (fundamental e (push σ x) (extend-images h v)))
fundamental (app f a) σ h = snd (fundamental f σ h) (fundamental a σ h)
fundamental (elim {T} p m z) σ h =
  val-use T (fst (fundamental p σ h)) (fundamental m σ h) (fundamental z σ h)
fundamental (project {T} z x) σ h = val-R T (fundamental z σ h) (fundamental x σ h)
fundamental (sigma {A} {b = b} d e) σ h = strong-sigma (fundamental d σ h)
  (strong-body A ground (subst (lift-sub σ) b) λ {x} v →
    cast ground (sym (open-body σ b x)) (fundamental e (push σ x) (extend-images h v)))
fundamental (pair {A} {B} d a b) σ h =
  val-pair A B (fundamental d σ h) (fundamental a σ h) (fundamental b σ h)
fundamental (first p) σ h = fst (snd (fundamental p σ h))
fundamental (second p) σ h = snd (snd (fundamental p σ h))

reducible : Der Γ t T → Val T t
reducible {Γ = Γ} {t} {T} p =
  cast T (subst-id t) (fundamental p id-sub (λ i → var-val (Γ i)))

terminating : Der Γ t T → P.SN t
terminating {T = T} p = transfer (terminates T (reducible p))

confluent : Der Γ t T → P.Steps t u → P.Steps t v → P.Join u v
confluent p = Local.confluent (terminating p)

private
  lift-preserves : {ρ : V → W} {Γ : V → Shape} {Δ : W → Shape} →
                   (∀ i → Γ i ≡ Δ (ρ i)) →
                   ∀ i → extend Γ A i ≡ extend Δ A (lift-ren ρ i)
  lift-preserves h bound = refl
  lift-preserves h (free i) = h i

reindex : (ρ : V → W) {Γ : V → Shape} {Δ : W → Shape} {t : KTm V} →
          (∀ i → Γ i ≡ Δ (ρ i)) → Der Γ t T → Der Δ (rename ρ t) T
reindex ρ h (var {i}) rewrite h i = var
reindex ρ h point = point
reindex ρ h owner = owner
reindex ρ h sort = sort
reindex ρ h (pi {A} d e) = pi {A = A} (reindex ρ h d) (reindex (lift-ren ρ) (lift-preserves h) e)
reindex ρ h (lam d e) = lam (reindex ρ h d) (reindex (lift-ren ρ) (lift-preserves h) e)
reindex ρ h (app f a) = app (reindex ρ h f) (reindex ρ h a)
reindex ρ h (elim p m z) = elim (reindex ρ h p) (reindex ρ h m) (reindex ρ h z)
reindex ρ h (project z x) = project (reindex ρ h z) (reindex ρ h x)
reindex ρ h (sigma {A} d e) =
  sigma {A = A} (reindex ρ h d) (reindex (lift-ren ρ) (lift-preserves h) e)
reindex ρ h (pair d a b) = pair (reindex ρ h d) (reindex ρ h a) (reindex ρ h b)
reindex ρ h (first p) = first (reindex ρ h p)
reindex ρ h (second p) = second (reindex ρ h p)

wk : Der Γ t T → Der (extend Γ A) (up t) T
wk = reindex free (λ _ → refl)

Assignments : (V → Shape) → (W → Shape) → Sub V W → Set
Assignments Γ Δ σ = ∀ i → Der Δ (σ i) (Γ i)

private
  lifted : {σ : Sub V W} {Γ : V → Shape} {Δ : W → Shape} →
           Assignments Γ Δ σ → Assignments (extend Γ A) (extend Δ A) (lift-sub σ)
  lifted h bound = var
  lifted h (free i) = wk (h i)

specialize : (σ : Sub V W) {Γ : V → Shape} {Δ : W → Shape} {t : KTm V} →
             Assignments Γ Δ σ → Der Γ t T → Der Δ (subst σ t) T
specialize σ h (var {i}) = h i
specialize σ h point = point
specialize σ h owner = owner
specialize σ h sort = sort
specialize σ h (pi {A} d e) =
  pi {A = A} (specialize σ h d) (specialize (lift-sub σ) (lifted h) e)
specialize σ h (lam d e) = lam (specialize σ h d) (specialize (lift-sub σ) (lifted h) e)
specialize σ h (app f a) = app (specialize σ h f) (specialize σ h a)
specialize σ h (elim p m z) = elim (specialize σ h p) (specialize σ h m) (specialize σ h z)
specialize σ h (project z x) = project (specialize σ h z) (specialize σ h x)
specialize σ h (sigma {A} d e) =
  sigma {A = A} (specialize σ h d) (specialize (lift-sub σ) (lifted h) e)
specialize σ h (pair d a b) = pair (specialize σ h d) (specialize σ h a) (specialize σ h b)
specialize σ h (first p) = first (specialize σ h p)
specialize σ h (second p) = second (specialize σ h p)

-- Literal forms of the old readout and both sides of the new test.
-- The index may be open, reducible or nested. The carrier can be
-- an open type expression, for example an application P ⋆.
d-der : Der Γ D ground → Der Γ z ground → Der Γ y T → Der Γ (d D z y) ground
d-der {T = T} h q v =
  app (elim (lam owner (wk (pi {A = T} h owner))) (lam h point) q) v

C-der : Der Γ D ground → Der Γ z ground → Der Γ x T → Der Γ y T →
        Der Γ (C D z x y) T
C-der h q u v = elim (lam owner (wk h)) u (d-der h q v)

read-der : Der Γ D ground → Der Γ z ground → Der Γ x T → Der Γ y T →
           Der Γ (R z (C D z x y)) T
read-der h q u v = project q (C-der h q u v)

private
  single : Der Γ x A → Assignments (extend Γ A) Γ (K.one x)
  single h bound = h
  single h (free i) = var

  method : Der Γ (use p m z) T → Der Γ m T
  method (app (app (app () _) _) _)
  method (elim p m z) = m

-- Shape preservation is separate from termination. In particular,
-- the read case extracts the method from the *outer* eliminator.
preserve : Der Γ t T → P.Step t u → Der Γ u T
preserve (app (lam d e) a) P.beta = specialize (K.one _) (single a) e
preserve (app (app (app () _) _) _) P.compute
preserve (app (app () _) _) P.reset
preserve (app (app () _) _) P.read
preserve (app f a) (P.ap₁ p) = app (preserve f p) a
preserve (app f a) (P.ap₂ p) = app f (preserve a p)
preserve (elim h m z) P.compute = m
preserve (elim h m z) (P.ap₁ (P.ap₁ (P.ap₁ ())))
preserve (elim h m z) (P.ap₁ (P.ap₁ (P.ap₂ p))) = elim (preserve h p) m z
preserve (elim h m z) (P.ap₁ (P.ap₂ p)) = elim h (preserve m p) z
preserve (elim h m z) (P.ap₂ p) = elim h m (preserve z p)
preserve (project z t) P.reset = t
preserve (project z t) P.read = method t
preserve (project z t) (P.ap₁ (P.ap₁ ()))
preserve (project z t) (P.ap₁ (P.ap₂ p)) = project (preserve z p) t
preserve (project z t) (P.ap₂ p) = project z (preserve t p)
preserve (lam d e) (P.lam₁ p) = lam (preserve d p) e
preserve (lam d e) (P.lam₂ p) = lam d (preserve e p)
preserve (pi {A} d e) (P.pi₁ p) = pi {A = A} (preserve d p) e
preserve (pi {A} d e) (P.pi₂ p) = pi {A = A} d (preserve e p)
preserve (sigma {A} d e) (P.sum₁ p) = sigma {A = A} (preserve d p) e
preserve (sigma {A} d e) (P.sum₂ p) = sigma {A = A} d (preserve e p)
preserve (pair d a b) (P.pair₀ p) = pair (preserve d p) a b
preserve (pair d a b) (P.pair₁ p) = pair d (preserve a p) b
preserve (pair d a b) (P.pair₂ p) = pair d a (preserve b p)
preserve (first (pair d a b)) P.fstβ = a
preserve (second (pair d a b)) P.sndβ = b
preserve (first h) (P.pr₁ p) = first (preserve h p)
preserve (second h) (P.pr₂ p) = second (preserve h p)

preserve* : Der Γ t T → P.Steps t u → Der Γ u T
preserve* h P.done = h
preserve* h (P.more p ps) = preserve* (preserve h p) ps
