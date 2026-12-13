{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.SubstitutionObjects where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
  using (_≃_; compEquiv; invEquiv; invEq; secEq; retEq; idEquiv; equivΠ; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isContrΠ; isContrΣ)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst; Σ-cong-equiv)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (⊥)

-- All solution spaces are computed in the metatheory. Requiring a
-- public code for such a space is a separate closure condition.
-- Over r Y is the space of substitutions h making the triangle commute
-- over Z. Retain the witness of commutation, even for higher types.
Over : {X Z : Type₀} → (X → Z) → (Z → Type₀) → Type₀
Over {X} {Z} r Y = Σ[ h ∈ (X → Σ Z Y) ] ((λ x → fst (h x)) ≡ r)

module Triangle {X Z : Type₀} (Y : Z → Type₀) where
  Sections : (X → Z) → Type₀
  Sections r = (x : X) → Y (r x)

  pair : {r : X → Z} → Sections r → Over r Y
  pair {r} s = (λ x → r x , s x) , refl

  read : {r : X → Z} → Over r Y → Sections r
  read (h , p) = subst Sections p (λ x → snd (h x))

  rebuild : {r : X → Z} → (w : Over r Y) → pair (read w) ≡ w
  rebuild (h , p) =
    J (λ r e → pair {r} (read (h , e)) ≡ (h , e))
      (cong (pair {λ x → fst (h x)}) (substRefl {B = Sections} (λ x → snd (h x)))) p

  classify : (r : X → Z) → Over r Y ≃ Sections r
  classify r = isoToEquiv (iso read pair (substRefl {B = Sections} {x = r}) rebuild)

-- Re-presenting the source and corresponding fibers by equivalences
-- preserves the space of all triangles.
change : {X X' Z Z' : Type₀} {r : X → Z} {s : X' → Z'}
         {Y : Z → Type₀} {W : Z' → Type₀}
         (e : X ≃ X') → ((x : X) → Y (r x) ≃ W (s (fst e x))) →
         Over r Y ≃ Over s W
change {r = r} {s} {Y} {W} e g =
  compEquiv (Triangle.classify Y r)
    (compEquiv (equivΠ {B = λ x → Y (r x)} {B' = λ x → W (s x)} e g)
               (invEquiv (Triangle.classify W s)))

-- Codes may live one level above their decoded types. Neither a code
-- for the code universe nor resizing is assumed.
module Public (Code : Type₁) (El : Code → Type₀) where
  Rep : Type₀ → Type₁
  Rep X = Σ[ c ∈ Code ] (El c ≃ X)

  repackage : {X Y : Type₀} → X ≃ Y → Rep X → Rep Y
  repackage e (c , d) = c , compEquiv d e

  -- A telescope can be displayed without having a single public code.
  data Display : Type₀ → Type₁ where
    single : {X : Type₀} → Rep X → Display X
    extend : {X : Type₀} {Y : X → Type₀} → Display X →
             ((x : X) → Rep (Y x)) → Display (Σ X Y)

  -- The one additional premise. It asks for all solutions to a public
  -- substitution problem with a fixed boundary, at the SAME object level.
  Closure : Type₁
  Closure = {X Z : Type₀} → Display X → Display Z →
            (r : X → Z) (Y : Z → Type₀) → ((z : Z) → Display (Y z)) → Rep (Over r Y)

  record Both : Type₁ where
    field
      total : {A : Type₀} → Rep A → (P : A → Type₀) → ((a : A) → Rep (P a)) →
              Rep (Σ A P)
      sections : {A : Type₀} → Rep A → (P : A → Type₀) → ((a : A) → Rep (P a)) →
                 Rep ((a : A) → P a)
  open Both

  -- Restrict attention to ONE independently selected display A.P. Its two
  -- proper prefixes are the empty context and A. Ask for substitutions
  -- from each prefix back into A.P that fix the prefix. No other display
  -- needs to have been declared essential.
  module At (A : Type₀) (P : A → Type₀) where
    point : Over (λ (_ : Unit) → tt) (λ _ → Σ A P) ≃ Σ A P
    point = compEquiv (Triangle.classify (λ _ → Σ A P) (λ (_ : Unit) → tt))
      (isoToEquiv (iso (λ f → f tt) (λ v _ → v) (λ _ → refl) (λ _ → refl)))

    over-owner : Over (λ (x : A) → x) P ≃ ((x : A) → P x)
    over-owner = Triangle.classify P (λ x → x)

    record Prefixes : Type₁ where
      field
        root : Rep (Over (λ (_ : Unit) → tt) (λ _ → Σ A P))
        owner : Rep (Over (λ (x : A) → x) P)
      l : Rep (Σ A P)
      l = repackage point root
      r : Rep ((x : A) → P x)
      r = repackage over-owner owner
    open Prefixes

    from-codes : Rep (Σ A P) → Rep ((x : A) → P x) → Prefixes
    root (from-codes t s) = repackage (invEquiv point) t
    owner (from-codes t s) = repackage (invEquiv over-owner) s

    specialize : Rep Unit → Closure → Rep A → ((x : A) → Rep (P x)) → Prefixes
    root (specialize one close a p) =
      close (single one) (single one) (λ _ → tt) (λ _ → Σ A P)
            (λ _ → extend (single a) p)
    owner (specialize one close a p) =
      close (single a) (single a) (λ x → x) P (λ x → single (p x))

    -- Even the local code requirement adds no object in a contracted
    -- model. Reuse the center's existing code literally for BOTH answers.
    module Contracted (c : isContr A) (u : Rep (P (fst c))) where
      center : Unit ≃ A
      center = isoToEquiv (iso (λ _ → fst c) (λ _ → tt) (snd c) (λ _ → refl))

      extend-center : P (fst c) ≃ ((x : A) → P x)
      extend-center = compEquiv
        (isoToEquiv (iso (λ v (_ : Unit) → v) (λ f → f tt) (λ _ → refl) (λ _ → refl)))
        (equivΠ {B = λ _ → P (fst c)} {B' = P} center (λ _ → idEquiv _))

      reuse : Prefixes
      reuse = from-codes (repackage (invEquiv (Σ-contractFst {B = P} c)) u)
                         (repackage extend-center u)

      same-left : fst (l reuse) ≡ fst u
      same-left = refl

      same-right : fst (r reuse) ≡ fst u
      same-right = refl

    left-test : (t : Rep (Σ A P)) (B : Type₀) → (El (fst t) → B) ≃ ((x : A) → P x → B)
    left-test t B = isoToEquiv (iso
      (λ h x v → h (invEq e (x , v)))
      (λ k w → k (fst (fst e w)) (snd (fst e w)))
      (λ k j x v → k (fst (secEq e (x , v) j)) (snd (secEq e (x , v) j)))
      (λ h j w → h (retEq e w j)))
      where e = snd t

    right-test : (s : Rep ((x : A) → P x)) (B : Type₀) →
                 (B → El (fst s)) ≃ ((x : A) → B → P x)
    right-test s B = isoToEquiv (iso
      (λ h x v → fst e (h v) x)
      (λ k v → invEq e (λ x → k x v))
      (λ k j x v → secEq e (λ z → k z v) j x)
      (λ h j v → retEq e (h v) j))
      where e = snd s

  -- The marked owner and its fibers must be carried along together.
  -- There is no need to choose canonical codes for either orientation.
  carry : {A A′ : Type₀} {P : A → Type₀} {Q : A′ → Type₀}
          (e : A ≃ A′) → ((x : A) → P x ≃ Q (fst e x)) →
          At.Prefixes A P → At.Prefixes A′ Q
  carry {A′ = A′} {P} {Q} e g w = At.from-codes A′ Q
    (repackage (Σ-cong-equiv {B = P} {B' = Q} e g) (At.Prefixes.l w))
    (repackage (equivΠ {B = P} {B' = Q} e g) (At.Prefixes.r w))

  derive : Rep Unit → Closure → Both
  total (derive one close) {A} a P p = At.Prefixes.l (At.specialize A P one close a p)
  sections (derive one close) {A} a P p = At.Prefixes.r (At.specialize A P one close a p)

  -- Conversely, the closure premise is exactly as strong as the two
  -- coding operations in this model. This direction needs no unit code.
  flatten : (b : Both) {X : Type₀} → Display X → Rep X
  flatten b (single x) = x
  flatten b (extend {Y = P} a p) = total b (flatten b a) P p

  assemble : Both → Closure
  assemble b x z r Y y =
    repackage (invEquiv (Triangle.classify Y r))
      (sections b (flatten b x) (λ u → Y (r u)) (λ u → flatten b (y (r u))))

  -- The resulting adjunctions use all functions between decoded objects.
  -- Code equality is never inferred from equality of what a code denotes.
  record Input : Type₁ where
    field
      A : Type₀
      a : Rep A
      P : A → Type₀
      p : (x : A) → Rep (P x)
  open Input

  module Adjoints (b : Both) where
    left : (i : Input) → Rep (Σ (A i) (P i))
    left i = total b (a i) (P i) (p i)

    right : (i : Input) → Rep ((x : A i) → P i x)
    right i = sections b (a i) (P i) (p i)

    L R : Input → Type₀
    L i = El (fst (left i))
    R i = El (fst (right i))

    left-hom : (i : Input) (B : Type₀) → (L i → B) ≃ ((x : A i) → P i x → B)
    left-hom i = At.left-test (A i) (P i) (left i)

    right-hom : (i : Input) (B : Type₀) → (B → R i) ≃ ((x : A i) → B → P i x)
    right-hom i = At.right-test (A i) (P i) (right i)

    -- Naturality in the family and the test object simultaneously.
    -- The two inputs use the same owner, with arbitrary public fibers.
    module Maps (X : Type₀) (u : Rep X) (P₀ Q₀ : X → Type₀)
                (p₀ : ∀ x → Rep (P₀ x)) (q₀ : ∀ x → Rep (Q₀ x))
                (m : (x : X) → P₀ x → Q₀ x) where
      s t : Input
      s = record { A = X ; a = u ; P = P₀ ; p = p₀ }
      t = record { A = X ; a = u ; P = Q₀ ; p = q₀ }

      map-pair : Σ X P₀ → Σ X Q₀
      map-pair (x , v) = x , m x v

      map-L : L s → L t
      map-L w = invEq (snd (left t)) (map-pair (fst (snd (left s)) w))

      map-R : R s → R t
      map-R w = invEq (snd (right t)) (λ x → m x (fst (snd (right s)) w x))

      left-square : {B C : Type₀} (g : B → C) (h : L t → B) (x : X) (v : P₀ x) →
        fst (left-hom s C) (λ w → g (h (map-L w))) x v ≡ g (fst (left-hom t B) h x (m x v))
      left-square g h x v j =
        g (h (invEq (snd (left t)) (map-pair (secEq (snd (left s)) (x , v) j))))

      right-square : {B C : Type₀} (g : C → B) (h : B → R s) (x : X) (v : C) →
        fst (right-hom t C) (λ w → map-R (h (g w))) x v ≡ m x (fst (right-hom s B) h x (g v))
      right-square g h x v j =
        secEq (snd (right t)) (λ z → m z (fst (snd (right s)) (h (g v)) z)) j x

    -- Arbitrary base substitution for varying owners. Both adjoints
    -- are computed pointwise from the same closure witness at each base.
    left-over : {Γ : Type₀} (i : Γ → Input) (B : Γ → Type₀) →
      ((γ : Γ) → L (i γ) → B γ) ≃ ((γ : Γ) (x : A (i γ)) → P (i γ) x → B γ)
    left-over i B = equivΠCod (λ γ → left-hom (i γ) (B γ))

    right-over : {Γ : Type₀} (i : Γ → Input) (B : Γ → Type₀) →
      ((γ : Γ) → B γ → R (i γ)) ≃ ((γ : Γ) (x : A (i γ)) → B γ → P (i γ) x)
    right-over i B = equivΠCod (λ γ → right-hom (i γ) (B γ))

    module Base {Γ Δ : Type₀} (σ : Δ → Γ) (i : Γ → Input) (B : Γ → Type₀) where
      left-change : (h : (γ : Γ) → L (i γ) → B γ) (d : Δ) →
        fst (left-over (λ z → i (σ z)) (λ z → B (σ z))) (λ z → h (σ z)) d ≡
        fst (left-over i B) h (σ d)
      left-change h d = refl

      right-change : (h : (γ : Γ) → B γ → R (i γ)) (d : Δ) →
        fst (right-over (λ z → i (σ z)) (λ z → B (σ z))) (λ z → h (σ z)) d ≡
        fst (right-over i B) h (σ d)
      right-change h d = refl

-- Nonempty interpretation. This example uses the external universe as
-- codes. It makes no claim that every small type is publicly available.
module Full where
  open Public Type₀ (λ X → X)

  close : Closure
  close x z r Y y = Over r Y , idEquiv _

  both : Both
  both = derive (Unit , idEquiv _) close

-- A sharp scope control: all substitutions on the licensed displays
-- can be represented, yet this universe still has just one code.
module UnitOnly where
  data Token : Type₁ where
    one : Token

  open Public Token (λ _ → Unit)

  represented-contracts : {X : Type₀} → Rep X → isContr X
  represented-contracts (_ , e) = fst e tt , secEq e

  represent : {X : Type₀} → isContr X → Rep X
  represent (x , p) = one , isoToEquiv (iso (λ _ → x) (λ _ → tt) p (λ _ → refl))

  both : Both
  Both.total both a P p =
    represent (isContrΣ (represented-contracts a) (λ x → represented-contracts (p x)))
  Both.sections both a P p =
    represent (isContrΠ (λ x → represented-contracts (p x)))

  closed : Closure
  closed = assemble both

  no-two : Rep Bool → ⊥
  no-two r = false≢true (sym (h false) ∙ h true)
    where h = snd (represented-contracts r)
