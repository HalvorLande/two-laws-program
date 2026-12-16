{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveBridge where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality hiding (Fin; fzero; fsuc)
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.ProjectStep
open import Wall1.BehavePoint using (Must; Stable; single; point)
import Wall1.BehavePoint as P
import Wall1.ConsumerSyntax as K
import Wall1.ProjectSub as U

open import Wall1.BehaveEnv
open import Wall1.BehaveRelation using (Rel; eq; Unit; Payload; _⇒_; both)
open import Wall1.BehaveSpine using (Shape; nil; unit; arg; Args; Related; call; Both; Adm; Equal)
import Wall1.BehaveSpine as S
import Wall1.TransportJoin as J
import Wall1.TransportCongruence as G
open import Wall1.CompositionSyntax using (up; here)

private variable
  I V W : Set
  s : Shape
  f g : KTm I
  t u v : KTm V

-- Currying the entire family of related call tests gives precisely
-- the function-space relation. The proof does not assume a typing
-- judgment for either program outside those tests.
interp : Shape → Rel V
interp nil = Payload
interp (unit s) = Unit ⇒ interp s
interp (arg s) = Payload ⇒ interp s

invoke : (s : Shape) (t u : KTm V) → eq (interp s) t u →
         (xs ys : Args s V) → Related s xs ys → Both (call s t xs) (call s u ys)
invoke nil _ _ h _ _ _ = h
invoke (unit s) t u h (x , xs) (y , ys) (e , p) = invoke s (k-app t x) (k-app u y) (h e) xs ys p
invoke (arg s) t u h (x , xs) (y , ys) (e , p) = invoke s (k-app t x) (k-app u y) (h e) xs ys p

curry : (s : Shape) (t u : KTm V) →
        ((xs ys : Args s V) → Related s xs ys → Both (call s t xs) (call s u ys)) →
        eq (interp s) t u
curry nil _ _ h = h tt tt tt
curry (unit s) t u h {x} {y} e =
  curry s (k-app t x) (k-app u y) (λ xs ys p → h (x , xs) (y , ys) (e , p))
curry (arg s) t u h {x} {y} e =
  curry s (k-app t x) (k-app u y) (λ xs ys p → h (x , xs) (y , ys) (e , p))

All : Shape → KTm I → KTm I → Set₁
All s f g = ∀ {W : Set} → Judgment (plain (uniform (Payload {W})) (interp s)) f g

sound : (s : Shape) (f g : KTm I) → All s f g → Equal s f g
sound s f g h σ τ e = invoke s (subst σ f) (subst τ g) (h {σ = σ} {τ} e)

complete : (s : Shape) (f g : KTm I) → Equal s f g → All s f g
complete s f g h {W} {σ} {τ} e = curry s (subst σ f) (subst τ g) (h σ τ e)

admit : (s : Shape) (f : KTm I) → All s f f → Adm s f
admit s f = sound s f f

judge : (s : Shape) (f : KTm I) → Adm s f → All s f f
judge s f = complete s f f

-- Hence one common reduct of the generic trials suffices for
-- substitutability at every semantic world in this family.
generic : (s : Shape) (f g : KTm I) → All s f f → All s g g →
          Join (S.sample s f) (S.sample s g) → All s f g
generic s f g p q e = complete s f g
  (S.generic s f g (S.unary {s = s} {f = f} (admit s f p))
                   (S.unary {s = s} {f = g} (admit s g q)) e)

-- A genuinely higher-order input. Receive F : Unit → A → A. At
-- the point, reabstracting its remaining argument is observationally
-- equivalent to returning the partially applied function directly.
module Higher (A : KTm I) where
  domain : KTm I
  domain = k-pi k-unit-ty (k-pi (up A) (up (up A)))

  long short : KTm I
  long = k-lam domain (k-lam (up A) (k-app (k-app (up here) k-unit) here))
  short = k-lam domain (k-app here k-unit)

  shape : Rel V
  shape = (Unit ⇒ Payload ⇒ Payload) ⇒ Payload ⇒ Payload

  private
    expand : (σ : Sub I V) (f x : KTm V) →
             k-app (k-app (subst σ long) f) x J.≈ k-app (k-app f k-unit) x
    expand σ f x = J.via (J.forward (K.more (K.ap₁ K.beta) (K.more K.beta K.done)))
      (G.apps (G.apps (G.by-eq (K.unpack f x)) J.same) J.same)

    direct : (σ : Sub I V) (f x : KTm V) →
             k-app (k-app (subst σ short) f) x J.≈ k-app (k-app f k-unit) x
    direct σ f x = J.forward (K.more (K.ap₁ K.beta) K.done)

  run : (σ τ : Sub I V) → eq shape (subst σ long) (subst τ short)
  run σ τ {f} {g} h {x} {y} e = both Payload (expand σ f x) (direct τ g y)
    (h (point , point) e)

  equivalent : ∀ {W : Set} → Judgment (plain (uniform (Payload {W})) shape) long short
  equivalent {W} {σ} {τ} _ = run σ τ

-- This particular higher-order input cannot join any old term.
-- Nevertheless it can be passed to the consumer above at every
-- ambient name set, with the same result as the ordinary identity.
module Delayed where
  import Wall1.BehaveRelation as B
  import Wall1.ProjectOld as O
  import Wall1.RepresentSound as D

  ident : KTm V
  ident = k-lam k-unit-ty here

  slow fast : KTm V
  slow = P.delay ident
  fast = P.constant ident

  private
    frozen : Step slow t → K.Empty
    frozen (lam₁ ())
    frozen (lam₂ (ap₁ (ap₁ ())))
    frozen (lam₂ (ap₁ (ap₂ ())))
    frozen (lam₂ (ap₂ (lam₁ ())))
    frozen (lam₂ (ap₂ (lam₂ ())))

  no-old : O.Old t → Join slow t → K.Empty
  no-old h p with D.old-below h (P.finish frozen (back p))
  ... | _ , ((() , _) , _)

  private
    beta-id : k-app ident t J.≈ t
    beta-id = J.forward (K.more K.beta K.done)

    acts : eq (Payload ⇒ Payload) (ident {V}) ident
    acts h = both Payload beta-id beta-id h

  admitted : eq (Unit ⇒ Payload ⇒ Payload) (slow {V}) fast
  admitted = B.delayed (Payload ⇒ Payload) acts

  -- The right term has three ordinary beta steps to the payload.
  -- Relationality forces the left term to recover that same name
  -- from every one of its reducts, including steps before beta.
  consumer : (A : KTm I) (σ τ : Sub I V) (x y : KTm V) → Both x y →
             Both (k-app (k-app (subst σ (Higher.long A)) slow) x) y
  consumer A σ τ x y h = both Payload J.same (J.back direct)
    (Higher.run A σ τ admitted h)
    where
    direct : k-app (k-app (subst τ (Higher.short A)) fast) y J.≈ y
    direct = J.forward (K.more (K.ap₁ K.beta)
      (K.more (K.ap₁ K.beta) (K.more K.beta K.done)))

  test : (A : KTm I) (σ : Sub I V) (i : V) →
         Must (k-app (k-app (subst σ (Higher.long A)) slow) (k-var i)) (k-var i)
  test A σ i with consumer A σ σ (k-var i) (k-var i) (i , P.single , P.single)
  ... | j , h , k with S.rigid (k done)
  ... | refl = h
