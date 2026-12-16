{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveSpineCount where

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

open import LawV2.SelfContainmentGenerativity using (Fin; fzero; fsuc; _≤_; Injective; fin-inj-le)
open import Wall1.BehaveSpine
open import Wall1.CompositionSyntax using (up)
import Wall1.TransportJoin as J

private variable
  I V W : Set
  s : Shape
  f g : KTm I
  t u v : KTm V

-- Realizers are ordinary lambda terms. A supplies the payload
-- annotation, which is weakened at each binder. Classification is
-- extensional on supplied inputs and imposes no intrinsic typing.
private
  skip : ∀ {I X : Set} → I ⊎ X → Lift I ⊎ X
  skip (inl i) = inl (free i)
  skip (inr j) = inr j

  consume : ∀ {I X : Set} → I ⊎ Lift X → Lift I ⊎ X
  consume (inl i) = inl (free i)
  consume (inr bound) = inl bound
  consume (inr (free j)) = inr j

code : (s : Shape) → KTm I → Choice s I → KTm I
code nil A (inl i) = k-var i
code nil A (inr ())
code (unit s) A i = k-lam k-unit-ty (code s (up A) (skip i))
code (arg s) A i = k-lam A (code s (up A) (consume i))

private
  push : Sub I V → KTm V → Sub (Lift I) V
  push σ x bound = x
  push σ x (free i) = σ i

  open-body : (σ : Sub I V) (x : KTm V) (b : KTm (Lift I)) →
              subst (K.one x) (subst (lift-sub σ) b) ≡ subst (push σ x) b
  open-body σ x b = trans (subst-comp (K.one x) (lift-sub σ) b)
    (subst-cong (λ { bound → refl ; (free i) → K.unpack (σ i) x }) b)

  shift : (s : Shape) (xs : Args s V) → K.Step K.plus-compute t u →
          K.Step K.plus-compute (call s t xs) (call s u xs)
  shift nil _ p = p
  shift (unit s) (_ , xs) p = shift s xs (K.ap₁ p)
  shift (arg s) (_ , xs) p = shift s xs (K.ap₁ p)

  fire : (s : Shape) (σ : Sub I V) (A : KTm I) (b : KTm (Lift I)) (x : KTm V) (xs : Args s V) →
         K.Step K.plus-compute (call s (k-app (subst σ (k-lam A b)) x) xs)
                               (call s (subst (push σ x) b) xs)
  fire s σ A b x xs rewrite sym (open-body σ x b) = shift s xs K.beta

  unit-law : (s : Shape) (σ : Sub I V) (x : KTm V) (xs : Args s V) (i : Choice s I) →
             fill s (push σ x) xs (skip i) ≡ fill (unit s) σ (x , xs) i
  unit-law s σ x xs (inl i) = refl
  unit-law s σ x xs (inr i) = refl

  arg-law : (s : Shape) (σ : Sub I V) (x : KTm V) (xs : Args s V) (i : Choice (arg s) I) →
            fill s (push σ x) xs (consume i) ≡ fill (arg s) σ (x , xs) i
  arg-law s σ x xs (inl i) = refl
  arg-law s σ x xs (inr bound) = refl
  arg-law s σ x xs (inr (free i)) = refl

computes : (s : Shape) (A : KTm I) (i : Choice s I) (σ : Sub I V) (xs : Args s V) →
           K.Steps K.plus-compute (call s (subst σ (code s A i)) xs) (fill s σ xs i)
computes nil A (inl i) σ _ = K.done
computes nil A (inr ()) σ _
computes (unit s) A i σ (x , xs) rewrite sym (unit-law s σ x xs i) =
  K.more (fire s σ k-unit-ty (code s (up A) (skip i)) x xs)
    (computes s (up A) (skip i) (push σ x) xs)
computes (arg s) A i σ (x , xs) rewrite sym (arg-law s σ x xs i) =
  K.more (fire s σ A (code s (up A) (consume i)) x xs)
    (computes s (up A) (consume i) (push σ x) xs)

behaves : (s : Shape) (A : KTm I) (i : Choice s I) → Behavior s (code s A i) i
behaves s A i σ _ xs _ = P.normal (λ ()) (J.forward (computes s A i σ xs))

checks : (s : Shape) (A : KTm I) (i : Choice s I) → Adm s (code s A i)
checks s A i = compare s (code s A i) (code s A i) i (behaves s A i) (behaves s A i)

checked : (s : Shape) (A : KTm I) (i : Choice s I) → Unary s (code s A i)
checked s A i = unary {s = s} {f = code s A i} (checks s A i)

private
  lookup : (s : Shape) (v : Pos s → V) (j : Pos s) →
           at s (fresh s v) j ≡ k-var (v j)
  lookup nil v ()
  lookup (unit s) v j = lookup s v j
  lookup (arg s) v bound = refl
  lookup (arg s) v (free j) = lookup s (v ∘ free) j

  fill-id : (s : Shape) (i : Choice s I) →
            fill s (raise {s = s}) (fresh s inr) i ≡ k-var i
  fill-id s (inl i) = refl
  fill-id s (inr i) = lookup s inr i

onto : (s : Shape) (A : KTm I) (i : Choice s I) →
       choose {s = s} {f = code s A i} (checked s A i) ≡ i
onto s A i = sym (rigid (h done))
  where
  p = checked s A i
  q = observe {s = s} {f = code s A i} p
  h : Must (k-var i) (k-var (fst q))
  h = P.normal (λ ()) (J.back (J.via (J.forward
    (computes s A i (raise {s = s}) (fresh s inr)))
    (Wall1.TransportCongruence.by-eq (fill-id s i)))) (snd q)
    where
    import Wall1.TransportCongruence

factor : (s : Shape) (A f : KTm I) (h : Unary s f) →
         Equal s f (code s A (choose {s = s} {f = f} h))
factor s A f h = compare s f (code s A i) i (classify s f h) (behaves s A i)
  where
  i = choose {s = s} {f = f} h

arity : Shape → Nat
arity nil = zero
arity (unit s) = arity s
arity (arg s) = suc (arity s)

-- Unit positions do not consume codes. The order of the other
-- positions is preserved, followed by the original payload names.
private
  more-arg : ∀ {I X : Set} → I ⊎ X → I ⊎ Lift X
  more-arg (inl i) = inl i
  more-arg (inr j) = inr (free j)

  encode : ∀ {n} (s : Shape) → Choice s (Fin n) → Fin (arity s + n)
  encode nil (inl i) = i
  encode nil (inr ())
  encode (unit s) i = encode s i
  encode (arg s) (inl i) = fsuc (encode s (inl i))
  encode (arg s) (inr bound) = fzero
  encode (arg s) (inr (free j)) = fsuc (encode s (inr j))

  decode : ∀ {n} (s : Shape) → Fin (arity s + n) → Choice s (Fin n)
  decode nil i = inl i
  decode (unit s) i = decode s i
  decode (arg s) fzero = inr bound
  decode (arg s) (fsuc i) = more-arg (decode s i)

  inj : ∀ {n} (s : Shape) (i : Choice s (Fin n)) → decode s (encode s i) ≡ i
  inj nil (inl _) = refl
  inj nil (inr ())
  inj (unit s) i = inj s i
  inj (arg s) (inl i) = cong more-arg (inj s (inl i))
  inj (arg s) (inr bound) = refl
  inj (arg s) (inr (free j)) = cong more-arg (inj s (inr j))

  raised : ∀ {n} (s : Shape) (i : Choice s (Fin n)) →
           encode (arg s) (more-arg i) ≡ fsuc (encode s i)
  raised s (inl _) = refl
  raised s (inr _) = refl

  surj : ∀ {n} (s : Shape) (i : Fin (arity s + n)) → encode s (decode s i) ≡ i
  surj nil _ = refl
  surj (unit s) i = surj s i
  surj (arg s) fzero = refl
  surj (arg s) (fsuc i) = trans (raised s (decode s i)) (cong fsuc (surj s i))

module Count (s : Shape) (n : Nat) where
  Term = KTm (Fin n)

  -- A recorder may inspect the program as well as its entire
  -- compliance proof. The only demand is reflection on calls.
  Records : Nat → Set₁
  Records k = (f : Term) → Unary s f → Fin k

  Reflects : ∀ {k} → Records k → Set₁
  Reflects save = ∀ f g (h : Unary s f) (p : Unary s g) → save f h ≡ save g p → Equal s f g

  minimum : ∀ {k} (save : Records k) → Reflects save → arity s + n ≤ k
  minimum {k} save e = fin-inj-le canonical injective
    where
    test : Fin (arity s + n) → Term
    test i = code s k-unit-ty (decode s i)

    valid : ∀ i → Unary s (test i)
    valid i = checked s k-unit-ty (decode s i)

    label : ∀ i → choose {s = s} {f = test i} (valid i) ≡ decode s i
    label i = onto s k-unit-ty (decode s i)

    canonical : Fin (arity s + n) → Fin k
    canonical i = save (test i) (valid i)

    injective : Injective canonical
    injective {i} {j} w = trans (sym (surj s i)) (trans
      (cong (encode s) (trans (sym (label i)) (trans
        (necessary s (test i) (test j) (valid i) (valid j)
          (e (test i) (test j) (valid i) (valid j) w))
        (label j)))) (surj s j))

  optimal : Records (arity s + n)
  optimal f h = encode s (choose {s = s} {f = f} h)

  attained : Reflects optimal
  attained f g h p e = sufficient s f g h p
    (trans (sym (inj s (choose {s = s} {f = f} h))) (trans (cong (decode s) e)
      (inj s (choose {s = s} {f = g} p))))

  invariant : ∀ f g (h : Unary s f) (p : Unary s g) → Equal s f g → optimal f h ≡ optimal g p
  invariant f g h p e = cong (encode s) (necessary s f g h p e)

-- A public enumeration of the slots for finite input experiments.
enumerate : {n : Nat} (s : Shape) →
  Σ (Choice s (Fin n) → Fin (arity s + n)) λ index →
  Σ (Fin (arity s + n) → Choice s (Fin n)) λ label →
    ∀ i → label (index i) ≡ i
enumerate s = encode s , decode s , inj s
