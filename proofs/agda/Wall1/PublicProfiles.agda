{-# OPTIONS --safe --without-K #-}

module Wall1.PublicProfiles where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥-elim; ¬_; _⊎_; _×_; _,_; inl; inr; sym; trans; cong; Injective; Iso; iso)
open Iso
open import Wall1.Marginal using (Member; Dec; exists?)

-- A key is a joint outcome of tests already shared by the two sides.
-- Only the receiver needs an effective catalog. There need be no public
-- function from key to row. Search also works with duplicate spellings.
record Table (Y K : Set) (out : Y → K) : Set where
  field
    rows : List Y
    complete : (y : Y) → Member y rows
    equal : (u v : K) → Dec (u ≡ v)

  lookup : (k : K) → Dec (Σ Y (λ y → out y ≡ k))
  lookup k = exists? (λ y → out y ≡ k) (λ y → equal (out y) k) rows complete

-- Audit from X to Y. All the constraints run in the opposite direction.
-- Denials are universal impossibilities for the CURRENT record type.
-- Treating them as binding on an enlarged type needs its own authority.
module Match {X Y K : Set} (a : X → K) (b : Y → K) where
  Avoids : {T : Set} → (T → K) → K → Set
  Avoids f k = (t : _) → ¬ (f t ≡ k)

  Denials : Set
  Denials = (k : K) → Avoids b k → Avoids a k

  Lift : Set
  Lift = (x : X) → Σ Y (λ y → b y ≡ a x)

  necessary : Lift → Denials
  necessary f k no x e = no (fst (f x)) (trans (snd (f x)) e)

  -- A smaller algorithmic premise suffices. Only comparisons between
  -- actually displayed rows are made. K itself can have undecidable equality.
  scan : (rows : List Y) → ((y : Y) → Member y rows) →
         ((x : X) (y : Y) → Dec (b y ≡ a x)) → Denials → Lift
  scan rows cover check laws x with exists? (λ y → b y ≡ a x) (check x) rows cover
  ... | inl row = row
  ... | inr n = ⊥-elim (laws (a x) (λ y e → n (y , e)) x refl)

  realize : Table Y K b → Denials → Lift
  realize table = scan (Table.rows table) (Table.complete table)
    (λ x y → Table.equal table (b y) (a x))

  -- Failure to deliver this one input produces a concrete violated law.
  inspect : Table Y K b → (x : X) →
            (Σ Y (λ y → b y ≡ a x)) ⊎ Avoids b (a x)
  inspect table x with Table.lookup table (a x)
  ... | inl row = inl row
  ... | inr n = inr (λ y e → n (y , e))

  unique : Injective b → (f g : Lift) → ∀ x → fst (f x) ≡ fst (g x)
  unique separate f g x = separate (trans (snd (f x)) (sym (snd (g x))))

  -- Direct vs indirect delivery with the same key at all sites.
  triangular : {Z : Set} (c : Z → K) → Injective c → (f : Lift) →
               (g : (y : Y) → Σ Z (λ z → c z ≡ b y)) →
               (d : (x : X) → Σ Z (λ z → c z ≡ a x)) →
               ∀ x → fst (g (fst (f x))) ≡ fst (d x)
  triangular c sep f g d x =
    sep (trans (snd (g (fst (f x)))) (trans (snd (f x)) (sym (snd (d x)))))

  -- For further old observations, test the old conditionals. The
  -- answer sorts may depend on q. No decision on their equality is
  -- needed. If the receiver determines these answers from its key,
  -- the same selected row works simultaneously for EVERY q.
  module Tests {Q : Set} {O : Q → Set}
               (l : (q : Q) → X → O q) (r : (q : Q) → Y → O q) where
    Rules : Set
    Rules = ∀ k q (v : O q) → (∀ y → b y ≡ k → r q y ≡ v) →
                                (∀ x → a x ≡ k → l q x ≡ v)

    Exact : Lift → Set
    Exact f = ∀ x q → r q (fst (f x)) ≡ l q x

    rules : (f : Lift) → Exact f → Rules
    rules f e k q v prior x hit = trans (sym (e x q))
      (prior (fst (f x)) (trans (snd (f x)) hit))

    Determined : Set
    Determined = ∀ y z → b y ≡ b z → ∀ q → r q y ≡ r q z

    apply : Determined → Rules → (f : Lift) → Exact f
    apply det laws f x q = sym (laws (a x) q (r q (fst (f x)))
      (λ y p → det y (fst (f x)) (trans p (sym (snd (f x)))) q) x refl)

    -- Necessary and sufficient conditions without naming a row map.
    sufficient : Table Y K b → Determined → Denials → Rules → Σ Lift Exact
    sufficient t det n laws = realize t n , apply det laws (realize t n)

    necessary-both : Σ Lift Exact → Denials × Rules
    necessary-both (f , e) = necessary f , rules f e

    determined : Injective b → Determined
    determined sep y z e q = cong (r q) (sep e)

  -- A sufficient source of the negative constraints: all old denials
  -- still hold on a common domain including every source value.
  module Joint {J : Set} (key : J → K) (include : X → J)
               (same : ∀ x → key (include x) ≡ a x) where
    inherited : (∀ k → Avoids b k → Avoids key k) → Denials
    inherited keep k no x p = keep k no (include x) (trans (same x) p)

-- Determine the opposite action independently. If both keys separate
-- rows, the two transports are inverses, with no inverse law assumed.
module Mutual {X Y K : Set} (a : X → K) (b : Y → K)
              (left : Injective a) (right : Injective b)
              (f : Match.Lift a b) (g : Match.Lift b a) where
  bridge : Iso X Y
  bridge = iso (λ x → fst (f x)) (λ y → fst (g y))
    (λ y → right (trans (snd (f (fst (g y)))) (snd (g y))))
    (λ x → left (trans (snd (g (fst (f x)))) (snd (f x))))

  -- A marked input and an old target mark agree exactly when their
  -- observations agree. No way to choose that target mark is required.
  hits : ∀ x y → a x ≡ b y → to bridge x ≡ y
  hits x y e = right (trans (snd (f x)) e)

  -- Recodings need only commute with the declared keys. Independent
  -- search orders, duplicates and implementations give the same result.
  natural : {U V L : Set} (c : U → L) (d : V → L) → Injective d →
            (u : X → U) (v : Y → V) (w : K → L) →
            (∀ x → c (u x) ≡ w (a x)) → (∀ y → d (v y) ≡ w (b y)) →
            (h : Match.Lift c d) → ∀ x → v (to bridge x) ≡ fst (h (u x))
  natural c d sep u v w p q h x = sep
    (trans (q (to bridge x)) (trans (cong w (snd (f x))) (trans (sym (p x)) (sym (snd (h (u x)))))))
