{-# OPTIONS --safe --without-K #-}

-- Representation of possibility and settled record tests at one depth
-- and consistency of arbitrary representations at adjacent depths.
-- The finite register can consist of words of a given length. No order
-- or preferred enumeration enters the uniqueness conclusion.
module SelectionDepth.RegisterTests where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)

private
  sym : {X : Set} {a b : X} → a ≡ b → b ≡ a
  sym refl = refl

  infixr 2 _∙_
  _∙_ : {X : Set} {a b c : X} → a ≡ b → b ≡ c → a ≡ c
  refl ∙ q = q

  cong : {X Y : Set} (f : X → Y) {a b : X} → a ≡ b → f a ≡ f b
  cong f refl = refl

  by-true : {a b : Bool} → (a ≡ true → b ≡ true) →
            (b ≡ true → a ≡ true) → a ≡ b
  by-true {true}  p q = sym (p refl)
  by-true {false} {true}  p q = q refl
  by-true {false} {false} p q = refl

infixr 5 _∨_
infixr 6 _∧_
_∨_ _∧_ : Bool → Bool → Bool
false ∨ b = b
true  ∨ b = true
false ∧ b = false
true  ∧ b = b

private
  both : {a b : Bool} → a ≡ true → b ≡ true → a ∧ b ≡ true
  both refl refl = refl

  left : ∀ a b → a ∧ b ≡ true → a ≡ true
  left true b _ = refl

  right : ∀ a b → a ∧ b ≡ true → b ≡ true
  right true b p = p

  either : {T : Set} → ∀ a b → a ∨ b ≡ true →
           (a ≡ true → T) → (b ≡ true → T) → T
  either true  b _ f g = f refl
  either false b p f g = g p

  in-left : ∀ {a} b → a ≡ true → a ∨ b ≡ true
  in-left b refl = refl

  in-right : ∀ a {b} → b ≡ true → a ∨ b ≡ true
  in-right true  p = refl
  in-right false p = p

Test : Set → Set
Test X = X → Bool

empty full : {X : Set} → Test X
empty _ = false
full  _ = true

_∪_ _∩_ : {X : Set} → Test X → Test X → Test X
(U ∪ V) x = U x ∨ V x
(U ∩ V) x = U x ∧ V x

Report : Set → Set
Report X = Test X → Bool

-- Extensionality is an explicit law of each report, never an axiom
-- of equality for function types.
record Additive {X : Set} (Q : Report X) : Set where
  field
    ext   : ∀ U V → (∀ x → U x ≡ V x) → Q U ≡ Q V
    zero  : Q empty ≡ false
    one   : Q full ≡ true
    joins : ∀ U V → Q (U ∪ V) ≡ Q U ∨ Q V
open Additive

record Laws {X : Set} (P R : Report X) : Set where
  field
    possible : Additive P
    settled  : Additive R
    sharp    : ∀ U V → R (U ∩ V) ≡ R U ∧ R V
    admissible : ∀ U → R U ≡ true → P U ≡ true
open Laws

data Member {X : Set} (x : X) : List X → Set where
  here  : ∀ {xs} → Member x (x ∷ xs)
  there : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

-- A complete enumeration may contain duplicates.
record Finite (X : Set) : Set where
  field
    values : List X
    covers : ∀ x → Member x values
    atom   : X → Test X
    self   : ∀ x → atom x x ≡ true
    exact  : ∀ x y → atom x y ≡ true → x ≡ y
open Finite

some : {X : Set} → List X → Test X → Bool
some []       U = false
some (x ∷ xs) U = U x ∨ some xs U

private
  witness : {X : Set} (xs : List X) (U : Test X) →
            some xs U ≡ true → Σ X (λ x → U x ≡ true)
  witness (x ∷ xs) U p =
    either (U x) (some xs U) p (λ q → x , q) (witness xs U)

  include : {X : Set} {x : X} {xs : List X} (U : Test X) →
            Member x xs → U x ≡ true → some xs U ≡ true
  include {xs = _ ∷ xs} U here p = in-left (some xs U) p
  include {xs = y ∷ xs} U (there m) p = in-right (U y) (include U m p)

module Reconstruction {X : Set} (F : Finite X) where
  private
    xs = values F
    δ = atom F

  meets : Test X → Report X
  meets S U = some xs (U ∩ S)

  support : Report X → Test X
  support Q x = Q (δ x)

  record Representation (P R : Report X) : Set where
    field
      carrier : Test X
      mark    : X
      inside  : carrier mark ≡ true
      range   : ∀ U → P U ≡ meets carrier U
      actual  : ∀ U → R U ≡ U mark
  open Representation

  private
    -- Expand U as the union of its accepted singleton tests.
    expand : List X → Test X → Test X
    expand ys U y = some ys (λ x → U x ∧ δ x y)

    expansion : ∀ U y → U y ≡ expand xs U y
    expansion U y = by-true
      (λ p → include (λ x → U x ∧ δ x y) (covers F y) (both p (self F y)))
      backwards
      where
      backwards : expand xs U y ≡ true → U y ≡ true
      backwards p with witness xs (λ x → U x ∧ δ x y) p
      ... | x , q = sym (cong U (exact F x y (right (U x) (δ x y) q))) ∙
                    left (U x) (δ x y) q

    scale : ∀ {Q} → Additive Q → ∀ b x →
            Q (λ y → b ∧ δ x y) ≡ b ∧ Q (δ x)
    scale A false x = zero A
    scale A true  x = refl

    distribute : ∀ {Q} → Additive Q → ∀ ys U →
                 Q (expand ys U) ≡ some ys (U ∩ support Q)
    distribute A [] U = zero A
    distribute {Q} A (x ∷ ys) U =
      joins A (λ y → U x ∧ δ x y) (expand ys U) ∙
      cong (_∨ Q (expand ys U)) (scale A (U x) x) ∙
      cong ((U x ∧ Q (δ x)) ∨_) (distribute A ys U)

  atomic : ∀ {Q} → Additive Q → ∀ U → Q U ≡ meets (support Q) U
  atomic A U = ext A U (expand xs U) (expansion U) ∙ distribute A xs U

  private
    accepted : ∀ {Q} → Additive Q → ∀ U → Q U ≡ true →
               Σ X (λ x → U x ∧ support Q x ≡ true)
    accepted {Q} A U p = witness xs (U ∩ support Q) (sym (atomic A U) ∙ p)

    selected : ∀ {Q} → Additive Q → Σ X (λ x → support Q x ≡ true)
    selected A = accepted A full (one A)

    evaluate : ∀ {P R} → Laws P R → ∀ a → support R a ≡ true →
               ∀ U → R U ≡ U a
    evaluate {P} {R} L a p U = by-true forwards backwards
      where
      forwards : R U ≡ true → U a ≡ true
      forwards q with accepted (settled L) (δ a ∩ U) (sharp L (δ a) U ∙ both p q)
      ... | x , e =
        let pair = left (δ a x ∧ U x) (support R x) e
        in cong U (exact F a x (left (δ a x) (U x) pair)) ∙ right (δ a x) (U x) pair

      backwards : U a ≡ true → R U ≡ true
      backwards q = atomic (settled L) U ∙
                    include (U ∩ support R) (covers F a) (both q p)

  reconstruct : ∀ {P R} → Laws P R → Representation P R
  reconstruct {P} L with selected (settled L)
  ... | a , p = record
    { carrier = support P
    ; mark    = a
    ; inside  = admissible L (δ a) p
    ; range   = atomic (possible L)
    ; actual  = evaluate L a p
    }

  private
    read-atom : ∀ S x → meets S (δ x) ≡ S x
    read-atom S x = by-true forwards
      (λ p → include (δ x ∩ S) (covers F x) (both (self F x) p))
      where
      forwards : meets S (δ x) ≡ true → S x ≡ true
      forwards p with witness xs (δ x ∩ S) p
      ... | y , q = cong S (exact F x y (left (δ x y) (S y) q)) ∙
                    right (δ x y) (S y) q

  support-at : ∀ {P R} (u : Representation P R) →
               ∀ x → P (δ x) ≡ carrier u x
  support-at u x = range u (δ x) ∙ read-atom (carrier u) x

  unique-support : ∀ {P R} (u v : Representation P R) →
                   ∀ x → carrier u x ≡ carrier v x
  unique-support u v x = sym (support-at u x) ∙ support-at v x

  unique-mark : ∀ {P R} (u v : Representation P R) → mark u ≡ mark v
  unique-mark u v = exact F (mark u) (mark v)
    (sym (actual v (δ (mark u))) ∙ actual u (δ (mark u)) ∙ self F (mark u))

  -- Conversely every supported mark supplies reports satisfying all
  -- the laws. This construction requires no prior tests or observations.
  private
    misses-empty : ∀ ys → some {X} ys empty ≡ false
    misses-empty [] = refl
    misses-empty (x ∷ ys) = misses-empty ys

    monotone : ∀ S U V → (∀ x → U x ≡ true → V x ≡ true) →
               meets S U ≡ true → meets S V ≡ true
    monotone S U V f p with witness xs (U ∩ S) p
    ... | x , q = include (V ∩ S) (covers F x)
      (both (f x (left (U x) (S x) q)) (right (U x) (S x) q))

    meets-join : ∀ S U V → meets S (U ∪ V) ≡ meets S U ∨ meets S V
    meets-join S U V = by-true forwards backwards
      where
      forwards : meets S (U ∪ V) ≡ true → meets S U ∨ meets S V ≡ true
      forwards p with witness xs ((U ∪ V) ∩ S) p
      ... | x , q =
        let belongs = right (U x ∨ V x) (S x) q
        in either (U x) (V x) (left (U x ∨ V x) (S x) q)
          (λ e → in-left (meets S V) (include (U ∩ S) (covers F x) (both e belongs)))
          (λ e → in-right (meets S U) (include (V ∩ S) (covers F x) (both e belongs)))

      backwards : meets S U ∨ meets S V ≡ true → meets S (U ∪ V) ≡ true
      backwards p = either (meets S U) (meets S V) p
        (monotone S U (U ∪ V) (λ x → in-left (V x)))
        (monotone S V (U ∪ V) (λ x → in-right (U x)))

  converse : ∀ S a → S a ≡ true → Laws (meets S) (λ U → U a)
  converse S a p = record
    { possible = record
      { ext = λ U V e → by-true
          (monotone S U V (λ x q → sym (e x) ∙ q))
          (monotone S V U (λ x q → e x ∙ q))
      ; zero  = misses-empty xs
      ; one   = include S (covers F a) p
      ; joins = meets-join S
      }
    ; settled = record
      { ext   = λ U V e → e a
      ; zero  = refl
      ; one   = refl
      ; joins = λ U V → refl
      }
    ; sharp = λ U V → refl
    ; admissible = λ U q → include (U ∩ S) (covers F a) (both q p)
    }

-- A truncation f sends later labels X to earlier labels Y. It need
-- not hit every candidate in Y. Consistency will force it to hit
-- exactly the earlier support when restricted to the later support.
module Adjacent {X Y : Set} (F : Finite X) (G : Finite Y) (f : X → Y)
                {P R : Report X} {C D : Report Y}
                (later : Reconstruction.Representation F P R)
                (earlier : Reconstruction.Representation G C D) where

  open Reconstruction.Representation
  private
    S = carrier later
    T = carrier earlier
    a = mark later
    b = mark earlier
    δ = atom G

  pull : Test Y → Test X
  pull U x = U (f x)

  -- image y tests whether a supported x satisfies f x = y.
  image : Test Y
  image y = Reconstruction.meets F S (pull (δ y))

  record Consistency : Set where
    field
      possibilities : ∀ U → C U ≡ P (pull U)
      occurrences   : ∀ U → D U ≡ R (pull U)

  record DirectImage : Set where
    field
      supports : ∀ y → image y ≡ T y
      marks    : f a ≡ b

  -- Singleton events recover both truncation identities.
  to-image : Consistency → DirectImage
  to-image c = record
    { supports = λ y →
        sym (range later (pull (δ y))) ∙
        sym (Consistency.possibilities c (δ y)) ∙
        Reconstruction.support-at G earlier y
    ; marks = exact G (f a) b
        (sym (actual earlier (δ (f a))) ∙
         Consistency.occurrences c (δ (f a)) ∙
         actual later (pull (δ (f a))) ∙ self G (f a))
    }

  -- Conversely lift an earlier witness, or project a later one.
  from-image : DirectImage → Consistency
  from-image d = record
    { possibilities = λ U → range earlier U ∙ by-true (lift U) (project U) ∙
                            sym (range later (pull U))
    ; occurrences = λ U → actual earlier U ∙ sym (cong U (DirectImage.marks d)) ∙
                          sym (actual later (pull U))
    }
    where
    lift : ∀ U → Reconstruction.meets G T U ≡ true →
           Reconstruction.meets F S (pull U) ≡ true
    lift U p with witness (values G) (U ∩ T) p
    ... | y , q with witness (values F) (pull (δ y) ∩ S)
                      (DirectImage.supports d y ∙ right (U y) (T y) q)
    ... | x , r =
      let e = exact G y (f x) (left (δ y (f x)) (S x) r)
      in include (pull U ∩ S) (covers F x)
           (both (sym (cong U e) ∙ left (U y) (T y) q)
                 (right (δ y (f x)) (S x) r))

    project : ∀ U → Reconstruction.meets F S (pull U) ≡ true →
              Reconstruction.meets G T U ≡ true
    project U p with witness (values F) (pull U ∩ S) p
    ... | x , q =
      let y = f x
          e = include (pull (δ y) ∩ S) (covers F x)
                (both (self G y) (right (U y) (S x) q))
      in include (U ∩ T) (covers G y)
           (both (left (U y) (S x) q) (sym (DirectImage.supports d y) ∙ e))
