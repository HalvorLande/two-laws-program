{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.Involution where

-- Compare keeping an occurrence of a swap with imposing the permutation
-- equation on its representing path. Both may execute the same bit flip.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Foundations.Univalence using (uaβ; ua→)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; retEq)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (Bool; true; false; not; notEquiv; not≢const; _⊕_)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; _+_; -_; _-_)
open import Cubical.Data.Int.Properties using (pos0+; plusMinus; posNotnegsuc; negsucNotpos)
import Cubical.HITs.S1.Base as S
import Cubical.HITs.Delooping.Two.Base as Z
open import Cubical.HITs.Delooping.Two.Properties using (module Embed)
open import Wall1.FixedJet using (reader; reader-lift; cover; flips)
open import Wall1.Connection using (Problem; request; restrict)

-- A coherent section for the group operation must carry the relation.
module Represent {A : Type₀} (x : A) (name : Bool → x ≡ x)
                 (idle : name false ≡ refl)
                 (product : (a b : Bool) → name (a ⊕ b) ≡ name a ∙ name b) where
  relation : name true ∙ name true ≡ refl
  relation = sym (product true true) ∙ idle

private
  fixed : (n : ℤ) → n ≡ - n → n ≡ pos zero
  fixed (pos zero) e = refl
  fixed (pos (suc n)) e = rec (posNotnegsuc (suc n) n e)
  fixed (negsuc n) e = rec (negsucNotpos n (suc n) e)

  half : (n : ℤ) → n + n ≡ pos zero → n ≡ pos zero
  half n h = fixed n (sym (plusMinus n n) ∙ cong (_- n) h ∙ sym (pos0+ (- n)))

  at-base : (p : S.base ≡ S.base) → p ∙ p ≡ refl → p ≡ refl
  at-base p h = sym (S.decodeEncode S.base p)
    ∙ cong S.intLoop (half (S.winding p) (sym (S.winding-hom p p) ∙ cong S.winding h))

torsion-free : (x : S.S¹) (p : x ≡ x) → p ∙ p ≡ refl → p ≡ refl
torsion-free = S.toPropElim (λ x → isPropΠ2 λ p _ → S.isSetΩx x p refl) at-base

-- This excludes every possible choice of circle point, loop and family.
circle-obstruction : (x : S.S¹) (p : x ≡ x) (D : S.S¹ → Type₀) (d : D x) →
                    (subst D p d ≡ d → ⊥) → p ∙ p ≡ refl → ⊥
circle-obstruction x p D d moves h =
  moves (cong (λ q → subst D q d) (torsion-free x p h) ∙ substRefl {B = D} d)

free-test : Problem
free-test = request reader S.S¹ cover S.base S.loop true

free-moves : Problem.Motion free-test
free-moves eq = not≢const true (sym flips ∙ eq)

free-paid : Problem.Payment free-test
free-paid = Problem.complete free-test free-moves (restrict {reader} reader-lift S.S¹ cover)

free-remembers : S.loop ∙ S.loop ≡ refl → ⊥
free-remembers = circle-obstruction S.base S.loop cover true free-moves

-- A small groupoid with the law imposed, constructed by Cubical's
-- delooping HIT. Its cover uses univalence in the ambient metatheory.
module Coherent where
  open Z using (Bℤ₂; base; loop; loop²; trunc)
  open Embed using (El)

  order-two : loop ∙ loop ≡ refl
  order-two i j = hcomp (λ k → λ where
    (i = i0) → compPath-filler loop loop k j
    (i = i1) → base
    (j = i0) → base
    (j = i1) → loop (i ∨ k)) (loop² i j)

  name : Bool → base ≡ base
  name false = refl
  name true = loop

  product : (a b : Bool) → name (a ⊕ b) ≡ name a ∙ name b
  product false b = lUnit (name b)
  product true false = rUnit loop
  product true true = sym order-two

  execute : (d : Bool) → subst El loop d ≡ not d
  execute = uaβ notEquiv

  test : Problem
  test = request reader Bℤ₂ El base loop true

  moves : Problem.Motion test
  moves h = not≢const true (sym (execute true) ∙ h)

  paid : Problem.Payment test
  paid = Problem.complete test moves (restrict {reader} reader-lift Bℤ₂ El)

  -- Encode/decode proves that these two loops exhaust the choices.
  read : (x : Bℤ₂) → base ≡ x → El x
  read x p = subst El p false

  private
    P : Bℤ₂ → Type₀
    P x = El x → base ≡ x

    sets : (x : Bℤ₂) → isSet (P x)
    sets x = isSetΠ (λ _ → trunc base x)

    over : (a : Bool) → PathP (λ i → base ≡ loop i) (name a) (name (not a))
    over false i j = loop (i ∧ j)
    over true = loop²

    along : PathP (λ i → P (loop i)) name name
    along = ua→ {e = notEquiv} {B = λ i → base ≡ loop i} {f₀ = name} {f₁ = name} over

  write : (x : Bℤ₂) → El x → base ≡ x
  write = Z.Elim.elim P name along
    (isSet→SquareP (λ i j → sets (loop² i j)) along refl refl along)
    (isOfHLevel→isOfHLevelDep 3 (λ x → isSet→isGroupoid (sets x)))

  recover : (x : Bℤ₂) (p : base ≡ x) → write x (read x p) ≡ p
  recover x p = J (λ y q → write y (read y q) ≡ q)
                  (cong name (substRefl {B = El} {x = base} false)) p

  compute : (d : Bool) → read base (name d) ≡ d
  compute false = substRefl {B = El} {x = base} false
  compute true = execute false

  exact : (base ≡ base) ≃ Bool
  exact = isoToEquiv (iso (read base) name compute (recover base))

  -- Forgetting from free occurrences to the coherent presentation
  -- identifies two occurrences with zero. The generating move survives.
  forget : S.S¹ → Bℤ₂
  forget S.base = base
  forget (S.loop i) = loop i

  same-cover : (x : S.S¹) → El (forget x) ≡ cover x
  same-cover S.base = refl
  same-cover (S.loop i) = refl

-- A deletion test in the spirit of the companion action_capture_v25.
-- A client can ask about arbitrary finite composites, branch on the
-- answers and return a word to run later. It has no path inspection,
-- mutable effects or arbitrary open motives. Old tables are supplied
-- independently. No path operation occurs in the replacement program.
module Pure {A : Type₀} (table : A → Bool × Bool) where
  lookup : A → Bool → Bool
  lookup a false = fst (table a)
  lookup a true = snd (table a)

  external : List A → Bool → Bool
  external [] x = x
  external (a ∷ w) x = external w (lookup a x)

  data Client (X : Type₀) : Type₀ where
    done : X → Client X
    ask : List A → Bool → (Bool → Client X) → Client X

  run : (List A → Bool → Bool) → {X : Type₀} → Client X → X
  run f (done x) = x
  run f (ask w b k) = run f (k (f w b))

  module Compare {B : Type₀} (b : B) (D : B → Type₀) (coord : Bool ≃ D b)
                 (p : A → b ≡ b)
                 (label : (a : A) (x : Bool) →
                   subst D (p a) (fst coord x) ≡ fst coord (lookup a x)) where
    path : List A → b ≡ b
    path [] = refl
    path (a ∷ w) = p a ∙ path w

    execute : List A → Bool → Bool
    execute w x = invEq coord (subst D (path w) (fst coord x))

    simulate : (w : List A) (x : Bool) →
      subst D (path w) (fst coord x) ≡ fst coord (external w x)
    simulate [] x = substRefl {B = D} {x = b} (fst coord x)
    simulate (a ∷ w) x =
      substComposite D (p a) (path w) (fst coord x)
      ∙ cong (subst D (path w)) (label a x) ∙ simulate w (lookup a x)

    erase : (w : List A) (x : Bool) → execute w x ≡ external w x
    erase w x = cong (invEq coord) (simulate w x) ∙ retEq coord (external w x)

    adaptive : {X : Type₀} (c : Client X) → run execute c ≡ run external c
    adaptive (done x) = refl
    adaptive (ask w x k) = cong (λ z → run execute (k z)) (erase w x)
                          ∙ adaptive (k (external w x))

module BitTest where
  open Pure {Unit} (λ _ → true , false)

  flip : (x : Bool) → not x ≡ lookup tt x
  flip false = refl
  flip true = refl

  module Free = Compare S.base cover (idEquiv Bool) (λ _ → S.loop)
    (λ _ x → uaβ notEquiv x ∙ flip x)
  module OrderTwo = Compare Z.base Embed.El (idEquiv Bool) (λ _ → Z.loop)
    (λ _ x → Coherent.execute x ∙ flip x)

  same-observations : {X : Type₀} (c : Client X) →
    run Free.execute c ≡ run OrderTwo.execute c
  same-observations c = Free.adaptive c ∙ sym (OrderTwo.adaptive c)
