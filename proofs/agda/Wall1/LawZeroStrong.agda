{-# OPTIONS --safe --without-K #-}

-- Law 0 with a stronger reading of "living measures".
--
-- LawZero.agda shows that the flat history already meets Law 0. There
-- the measures are rules that nobody holds. Here a measure is LIVING
-- when it can itself be held, and so be measured in turn:
--
--   whatever one viewpoint holds, any other can come to hold every
--   yes/no measure on it, and apply it without outside help.
--
-- Results. (1) No flat history meets this, for any viewers. Neither
-- does any world whose types stay below a fixed size. (2) It forces
-- every dependent product and sum of held types to be held later.
-- (3) No stage is ever complete and no history can stop. (4) It cannot
-- force an informative loop in a held type. (5) A world with the same
-- events as the flat one meets it, and there Law 2's own repair rule
-- selects each new type. LawZeroStrong.md gives the limits.
module Wall1.LawZeroStrong where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fsuc-inj
        ; fin-inj-le; Iso; iso; iso-to-inj; c-ctx; Disposition; disp-derivable; disp-underivable
        ; AcceptS0; accept-S0)
open import Wall1.Marginal using (Member; here; there; Prime)
open import Wall1.TwoRegimes using (Agenda; Proposal; Survey; Known; Cone; module Select)
open import Wall1.LawZero
import Wall1.DiscreteGrowth as D
import Wall1.FlatTypes as T
import Wall1.Founding as F

------------------------------------------------------------------------
-- 1. Holding measures

-- B holds every way of answering the questions A. Question x takes an
-- answer in P x. Applying a held value needs nothing but that value.
record Stores (A : Set) (P : A → Set) (B : Set) : Set where
  field
    close : ((x : A) → P x) → B
    apply : B → (x : A) → P x
    beta : ∀ f x → apply (close f) x ≡ f x

-- B holds every pair of a question with one of its answers.
record Pairs (A : Set) (P : A → Set) (B : Set) : Set where
  field
    pack : (x : A) → P x → B
    open-up : B → Σ A P
    law : ∀ x y → open-up (pack x y) ≡ (x , y)

-- All yes/no measures on A.
Measures : Set → Set → Set
Measures A B = Stores A (λ _ → Bool) B

private
  flip : Bool → Bool
  flip false = true
  flip true = false

  flip-apart : ∀ b → ¬ (b ≡ flip b)
  flip-apart false ()
  flip-apart true ()

-- Nothing holds all the measures on itself. No finiteness is used.
no-self : ∀ {A} → ¬ Measures A A
no-self S = flip-apart _ (beta odd (close odd))
  where
  open Stores S
  odd = λ x → flip (apply x x)

-- The demand does not depend on how either type is presented (Law 1).
carry : ∀ {A A' B B'} → Iso A A' → Iso B B' → Measures A B → Measures A' B'
carry e d S = record
  { close = λ f → to d (close (λ x → f (to e x)))
  ; apply = λ b x → apply (from d b) (from e x)
  ; beta = λ f x → trans (cong (λ b → apply b (from e x)) (from-to d _))
                         (trans (beta _ _) (cong f (to-from e x))) }
  where
  open Stores S
  open Iso

------------------------------------------------------------------------
-- 2. Finite tables. Everything later rests on these.

private
  put-left : ∀ {m} n → Fin m → Fin (m + n)
  put-left n fzero = fzero
  put-left n (fsuc i) = fsuc (put-left n i)

  put-right : ∀ m {n} → Fin n → Fin (m + n)
  put-right zero j = j
  put-right (suc m) j = fsuc (put-right m j)

  side : ∀ m {n} → Fin (m + n) → Fin m ⊎ Fin n
  side zero j = inr j
  side (suc m) fzero = inl fzero
  side (suc m) (fsuc i) with side m i
  ... | inl j = inl (fsuc j)
  ... | inr j = inr j

  side-left : ∀ {m} n (i : Fin m) → side m (put-left n i) ≡ inl i
  side-left n fzero = refl
  side-left n (fsuc i) rewrite side-left n i = refl

  side-right : ∀ m {n} (j : Fin n) → side m (put-right m j) ≡ inr j
  side-right zero j = refl
  side-right (suc m) j rewrite side-right m j = refl

  join : ∀ {m n} → Fin m → Fin n → Fin (m * n)
  join {suc m} {n} fzero j = put-left (m * n) j
  join {suc m} {n} (fsuc i) j = put-right n (join i j)

  part : ∀ m {n} → Fin (m * n) → Fin m × Fin n
  part (suc m) {n} k with side n k
  ... | inl j = fzero , j
  ... | inr r with part m r
  ...   | i , j = fsuc i , j

  part-join : ∀ {m n} (i : Fin m) (j : Fin n) → part m (join i j) ≡ (i , j)
  part-join {suc m} {n} fzero j rewrite side-left (m * n) j = refl
  part-join {suc m} {n} (fsuc i) j rewrite side-right n (join i j) | part-join i j = refl

  first : ∀ {A B : Set} → A × B → A
  first (a , _) = a

  second : ∀ {A B : Set} → A × B → B
  second (_ , b) = b

-- How many ways there are to answer a questions, given the size of each
-- answer sheet, and how many question-answer pairs there are.
many total : ∀ a → (Fin a → Nat) → Nat
many zero p = 1
many (suc a) p = p fzero * many a (λ i → p (fsuc i))
total zero p = 0
total (suc a) p = p fzero + total a (λ i → p (fsuc i))

private
  save : ∀ a p → ((i : Fin a) → Fin (p i)) → Fin (many a p)
  save zero p f = fzero
  save (suc a) p f = join (f fzero) (save a (λ i → p (fsuc i)) (λ i → f (fsuc i)))

  load : ∀ a p → Fin (many a p) → (i : Fin a) → Fin (p i)
  load (suc a) p k fzero = first (part (p fzero) k)
  load (suc a) p k (fsuc i) = load a (λ i → p (fsuc i)) (second (part (p fzero) k)) i

  load-save : ∀ a p f i → load a p (save a p f) i ≡ f i
  load-save (suc a) p f fzero =
    cong first (part-join (f fzero) (save a (λ i → p (fsuc i)) (λ i → f (fsuc i))))
  load-save (suc a) p f (fsuc i) = trans
    (cong (λ k → load a (λ i → p (fsuc i)) (second k) i)
      (part-join (f fzero) (save a (λ i → p (fsuc i)) (λ i → f (fsuc i)))))
    (load-save a (λ i → p (fsuc i)) (λ i → f (fsuc i)) i)

  place : ∀ a p (i : Fin a) → Fin (p i) → Fin (total a p)
  place (suc a) p fzero j = put-left (total a (λ i → p (fsuc i))) j
  place (suc a) p (fsuc i) j = put-right (p fzero) (place a (λ i → p (fsuc i)) i j)

  find : ∀ a p → Fin (total a p) → Σ (Fin a) λ i → Fin (p i)
  find (suc a) p k with side (p fzero) k
  ... | inl j = fzero , j
  ... | inr r with find a (λ i → p (fsuc i)) r
  ...   | i , j = fsuc i , j

  find-place : ∀ a p i j → find a p (place a p i j) ≡ (i , j)
  find-place (suc a) p fzero j rewrite side-left (total a (λ i → p (fsuc i))) j = refl
  find-place (suc a) p (fsuc i) j
    rewrite side-right (p fzero) (place a (λ i → p (fsuc i)) i j)
          | find-place a (λ i → p (fsuc i)) i j = refl

  -- A nonempty table fits into any larger one and can be read back.
  widen : ∀ {m n} → m ≤ n → Fin m → Fin n
  widen (s≤s le) fzero = fzero
  widen (s≤s le) (fsuc i) = fsuc (widen le i)

  narrow : ∀ {m n} → Fin m → m ≤ n → Fin n → Fin m
  narrow {suc zero} _ _ _ = fzero
  narrow {suc (suc m)} _ (s≤s le) fzero = fzero
  narrow {suc (suc m)} _ (s≤s le) (fsuc i) = fsuc (narrow fzero le i)

  narrow-widen : ∀ {m n} (d : Fin m) (le : m ≤ n) i → narrow d le (widen le i) ≡ i
  narrow-widen {suc zero} _ (s≤s le) fzero = refl
  narrow-widen {suc (suc m)} _ (s≤s le) fzero = refl
  narrow-widen {suc (suc m)} _ (s≤s le) (fsuc i) = cong fsuc (narrow-widen fzero le i)

  shift : ∀ {A : Set} {P : A → Set} (f : ∀ x → P x) {x y} (e : x ≡ y) →
          subst P e (f x) ≡ f y
  shift f refl = refl

  same-pair : ∀ {A : Set} {P : A → Set} {x y : A} (e : x ≡ y) (v : P y) →
              _≡_ {A = Σ A P} (x , subst P (sym e) v) (y , v)
  same-pair refl v = refl

  up : ∀ {n} → n ≤ suc n
  up {zero} = z≤n
  up {suc n} = s≤s up

  too-big : ∀ {n} → ¬ (suc n ≤ n)
  too-big (s≤s le) = too-big le

-- Finite types of any kind. Whatever is large enough holds the
-- products and sums of a finite family with a point in each member.
module Family {A : Set} {a : Nat} (count : Iso A (Fin a)) (P : A → Set)
              (p : A → Nat) (each : ∀ x → Iso (P x) (Fin (p x))) (some : ∀ x → P x) where
  open Iso
  private
    at : Fin a → A
    at = from count
    q : Fin a → Nat
    q i = p (at i)

  products : ∀ {C c} → Iso C (Fin c) → many a q ≤ c → Stores A P C
  products {C} size le = record { close = close ; apply = apply ; beta = beta }
    where
    table : (∀ x → P x) → Fin (many a q)
    table f = save a q (λ i → to (each (at i)) (f (at i)))
    close : (∀ x → P x) → C
    close f = from size (widen le (table f))
    apply : C → ∀ x → P x
    apply c x = subst P (from-to count x)
      (from (each _) (load a q (narrow (table some) le (to size c)) (to count x)))
    beta : ∀ f x → apply (close f) x ≡ f x
    beta f x = trans (cong (subst P (from-to count x)) cell) (shift f (from-to count x))
      where
      cell : from (each _) (load a q (narrow (table some) le (to size (close f))) (to count x))
             ≡ f (at (to count x))
      cell = trans (cong (from (each _)) (trans
          (cong (λ k → load a q k (to count x))
            (trans (cong (narrow (table some) le) (to-from size _)) (narrow-widen _ le _)))
          (load-save a q _ (to count x))))
        (from-to (each _) _)

  sums : A → ∀ {C c} → Iso C (Fin c) → total a q ≤ c → Pairs A P C
  sums base {C} size le = record { pack = pack ; open-up = open-up ; law = law }
    where
    slot : (x : A) → P x → Fin (total a q)
    slot x y = place a q (to count x)
      (to (each _) (subst P (sym (from-to count x)) y))
    pack : (x : A) → P x → C
    pack x y = from size (widen le (slot x y))
    back : Σ (Fin a) (λ i → Fin (q i)) → Σ A P
    back (i , j) = at i , from (each _) j
    open-up : C → Σ A P
    open-up c = back (find a q (narrow (slot base (some base)) le (to size c)))
    law : ∀ x y → open-up (pack x y) ≡ (x , y)
    law x y = trans (cong back (trans
        (cong (find a q) (trans (cong (narrow _ le) (to-from size _)) (narrow-widen _ le _)))
        (find-place a q _ _)))
      (trans (cong (λ v → at (to count x) , v) (from-to (each _) _))
             (same-pair (from-to count x) y))

-- Holding the measures on A takes strictly more room than A.
bigger : ∀ {A B a b} → Iso A (Fin a) → Iso B (Fin b) → Measures A B → suc a ≤ b
bigger {A} {B} {a} {b} α β S = fin-inj-le row row-inj
  where
  open Stores S
  open Iso
  is : Fin a → Fin a → Bool
  is i j with D.fin-eq i j
  ... | inl _ = true
  ... | inr _ = false
  is-own : ∀ i → is i i ≡ true
  is-own i with D.fin-eq i i
  ... | inl _ = refl
  ... | inr no = ⊥-elim (no refl)
  is-only : ∀ i j → is i j ≡ true → i ≡ j
  is-only i j e with D.fin-eq i j
  is-only i j e | inl q = q
  is-only i j () | inr _
  measure : Fin (suc a) → A → Bool
  measure fzero _ = false
  measure (fsuc i) x = is i (to α x)
  row : Fin (suc a) → Fin b
  row i = to β (close (measure i))
  agree : ∀ i j → row i ≡ row j → ∀ x → measure i x ≡ measure j x
  agree i j e x = trans (sym (beta _ x)) (trans (cong (λ c → apply c x) (iso-to-inj β e)) (beta _ x))
  own : ∀ i → measure (fsuc i) (from α i) ≡ true
  own i = trans (cong (is i) (to-from α i)) (is-own i)
  absurd : ¬ (false ≡ true)
  absurd ()
  row-inj : ∀ {i j} → row i ≡ row j → i ≡ j
  row-inj {fzero} {fzero} _ = refl
  row-inj {fzero} {fsuc j} e = ⊥-elim (absurd (trans (agree fzero (fsuc j) e (from α j)) (own j)))
  row-inj {fsuc i} {fzero} e = ⊥-elim (absurd (trans (sym (agree (fsuc i) fzero e (from α i))) (own i)))
  row-inj {fsuc i} {fsuc j} e = cong fsuc (sym (is-only j i
    (trans (cong (is j) (sym (to-from α i))) (trans (sym (agree (fsuc i) (fsuc j) e (from α i))) (own i)))))

------------------------------------------------------------------------
-- 3. The strengthened law

module _ {W : World} (S : Setting W) where
  open World W
  open Setting S

  -- What each viewer holds: small types, each finite and inhabited.
  -- At any one moment nobody holds anything above some size.
  record Holdings : Set₁ where
    field
      Held : State → Viewer → Set
      El : ∀ {s v} → Held s v → Set
      size : ∀ {s v} → Held s v → Nat
      finite : ∀ {s v} (A : Held s v) → Iso (El A) (Fin (size A))
      point : ∀ {s v} (A : Held s v) → El A
      room : ∀ s → Σ Nat λ k → ∀ v (A : Held s v) → size A ≤ k

    Item : State → Set
    Item s = Σ Viewer (Held s)

    Of : ∀ {s} → Item s → Set
    Of (_ , A) = El A

  -- "living measures among them"
  record Living (H : Holdings) : Set where
    open Holdings H
    field
      -- Nobody is ever finally left with nothing.
      equipped : ∀ r → Lawful r → ∀ v N → Σ Nat λ n → (N ≤ n) × Held (at r n) v
      -- What one holds, any other can come to measure, on every history.
      measured : ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ n (A : Held (at r n) v) →
        Σ Nat λ m → (n ≤ m) × Σ (Held (at r m) w) λ B → Measures (El A) (El B)

record Law0⁺ (W : World) : Set₁ where
  field
    law : Law0 W
    holdings : Holdings (Law0.setting law)
    living : Living (Law0.setting law) holdings

------------------------------------------------------------------------
-- 4. What it forces, in any world

module Consequences {W : World} {S : Setting W} (H : Holdings S) (L : Living S H) where
  open World W
  open Setting S
  open Holdings H
  open Living L

  -- Holdings outgrow every bound, on every history, for every viewer
  -- who has a companion.
  grows : ∀ r → Lawful r → ∀ k v w → ¬ (v ≡ w) → ∀ N →
    Σ Nat λ m → (N ≤ m) × Σ (Held (at r m) w) λ A → k ≤ size A
  grows r ok zero v w ne N with equipped r ok w N
  ... | m , le , A = m , le , A , z≤n
  grows r ok (suc k) v w ne N with grows r ok k w v (λ e → ne (sym e)) N
  ... | n , le , A , big with measured r ok v w ne n A
  ...   | m , le' , B , holds =
    m , ≤-trans le le' , B , ≤-trans (s≤s big) (bigger (finite A) (finite B) holds)

  -- Every dependent product and every dependent sum of types held at one
  -- stage, by anyone, is held later. The answer type may vary with the
  -- question.
  products : ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ n (A : Item (at r n))
    (P : Of A → Item (at r n)) →
    Σ Nat λ m → (n ≤ m) × Σ (Held (at r m) w) λ C → Stores (Of A) (λ x → Of (P x)) (El C)
  products r ok v w ne n (u , A) P with grows r ok (many (size A) _) v w ne n
    where open Iso
  ... | m , le , C , big = m , le , C , Fam.products (finite C) big
    where module Fam = Family (finite A) (λ x → Of (P x)) (λ x → size (snd (P x)))
                              (λ x → finite (snd (P x))) (λ x → point (snd (P x)))

  sums : ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ n (A : Item (at r n))
    (P : Of A → Item (at r n)) →
    Σ Nat λ m → (n ≤ m) × Σ (Held (at r m) w) λ C → Pairs (Of A) (λ x → Of (P x)) (El C)
  sums r ok v w ne n (u , A) P with grows r ok (total (size A) _) v w ne n
  ... | m , le , C , big = m , le , C , Fam.sums (point A) (finite C) big
    where module Fam = Family (finite A) (λ x → Of (P x)) (λ x → size (snd (P x)))
                              (λ x → finite (snd (P x))) (λ x → point (snd (P x)))

  -- No history can stop: the state is different again later.
  never-stops : ∀ r → Lawful r → ∀ n → Σ Nat λ m → (n ≤ m) × ¬ (at r m ≡ at r n)
  never-stops r ok n with room (at r n)
  ... | k , fits with grows r ok (suc k) one other plural n
  ...   | m , le , A , big = m , le , λ e → too-big (≤-trans big (over (at r m) e A))
    where
    over : ∀ s → s ≡ at r n → (A : Held s other) → size A ≤ k
    over .(at r n) refl A = fits other A

-- No moment is complete. If anything is held, some measure on something
-- held is not yet held by anyone. This needs only finite room.
module _ {W : World} {S : Setting W} (H : Holdings S) where
  open World W
  open Holdings H

  incomplete : ∀ s → Item s → ¬ (∀ A → Σ (Item s) λ B → Measures (Of A) (Of B))
  incomplete s base full with room s
  ... | k , fits with climb (suc k)
    where
    climb : ∀ k → Σ (Item s) λ A → k ≤ size (snd A)
    climb zero = base , z≤n
    climb (suc k) with climb k
    ... | A , big with full A
    ...   | B , holds = B , ≤-trans (s≤s big) (bigger (finite (snd A)) (finite (snd B)) holds)
  ...   | (v , A) , big = too-big (≤-trans big (fits v A))

  -- What finite viewpoints rule out for good. Strengthening Law 0
  -- further cannot help as long as each held type is finite.
  no-loops : ∀ {s v} (A : Held s v) (u : El A) (e : u ≡ u) → e ≡ refl
  no-loops A u e = D.Discrete.paths (finite A) u u e refl

-- Conversely, products give measures wherever two answers can be told
-- apart. So the new clause asks for no more than it forces.
products-suffice : ∀ {A B C} (t u : B) → (tell : B → Bool) → tell t ≡ true → tell u ≡ false →
  Stores A (λ _ → B) C → Measures A C
products-suffice {A} {B} t u tell yes no S = record
  { close = λ f → close (λ x → pick (f x))
  ; apply = λ c x → tell (apply c x)
  ; beta = λ f x → trans (cong tell (beta _ x)) (echo (f x)) }
  where
  open Stores S
  pick : Bool → B
  pick true = t
  pick false = u
  echo : ∀ b → tell (pick b) ≡ b
  echo true = yes
  echo false = no

------------------------------------------------------------------------
-- 5. What it excludes

-- Any world, any viewers: a fixed limit on size is fatal, however large.
-- In particular the four-entry table that met the one-round demand of
-- LawZero.agda does not help.
no-limit : ∀ {W} (S : Setting W) (H : Holdings S) k →
  (∀ {s v} (A : Holdings.Held H s v) → Holdings.size H A ≤ k) →
  Σ (World.Run W) (World.Lawful W) → ¬ Living S H
no-limit S H k small (r , ok) L
  with Consequences.grows H L r ok (suc k) one other plural 0
  where open Setting S
... | m , _ , A , big = too-big (≤-trans big (small A))

open import Wall1.FlatHistory using (State; height; Seal; fresh; issue; Allowed)
open import Wall1.FlatSelection using (Policy; module Stage; single)

-- The flat history. Viewers, sights, turns and claims are arbitrary, and
-- so is who holds what, as long as it is one of the flat small types.
module _ (p : Policy) (S : Setting (Flat p)) (H : Holdings S) where
  open Holdings H

  Drawn : Set
  Drawn = ∀ {s v} (A : Held s v) → Σ (T.Code (height s)) λ C → Iso (El A) (T.El C)

  private
    two : ∀ {n} (C : T.Code n) → Σ (T.El C → Fin 2) λ f → ∀ {x y} → f x ≡ f y → x ≡ y
    two T.unit = (λ _ → fzero) , λ { {F.point} {F.point} _ → refl }
    two T.response = (λ { false → fzero ; true → fsuc fzero }) ,
      λ { {false} {false} _ → refl ; {false} {true} ()
        ; {true} {false} () ; {true} {true} _ → refl }

  flat-excluded : Drawn → ¬ Living S H
  flat-excluded drawn = no-limit S H 2 small
    (Laboratories.seals p (λ _ → false) , Laboratories.lawful p (λ _ → false))
    where
    open Iso
    small : ∀ {s v} (A : Held s v) → size A ≤ 2
    small A with drawn A
    ... | C , e with two C
    ...   | f , inj = fin-inj-le (λ i → f (to e (from (finite A) i)))
      λ {i} {j} q → trans (sym (to-from (finite A) i))
        (trans (cong (to (finite A)) (iso-to-inj e (inj q))) (to-from (finite A) j))

flat-fails : ∀ p (L : Law0⁺ (Flat p)) →
  Drawn p (Law0.setting (Law0⁺.law L)) (Law0⁺.holdings L) → ⊥
flat-fails p L drawn =
  flat-excluded p (Law0.setting (Law0⁺.law L)) (Law0⁺.holdings L) drawn (Law0⁺.living L)

------------------------------------------------------------------------
-- 6. The types the demand itself creates, from Unit alone

-- Sizes 1, 2, 4, 16, 65536, ... Each level is the next one's subject.
grade : Nat → Nat
grade zero = 1
grade (suc k) = many (grade k) (λ _ → 2)

Level : Nat → Set
Level k = Fin (grade k)

founding : Iso F.C (Level 0)
founding = iso (λ _ → fzero) (λ _ → F.point) (λ { fzero → refl }) (λ { F.point → refl })

plain : ∀ {n} → Iso (Fin n) (Fin n)
plain = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

next-holds : ∀ k → Measures (Level k) (Level (suc k))
next-holds k = record
  { close = λ f → save (grade k) (λ _ → 2) (λ x → digit (f x))
  ; apply = λ c x → bit (load (grade k) (λ _ → 2) c x)
  ; beta = λ f x → trans (cong bit (load-save (grade k) (λ _ → 2) _ x)) (read (f x)) }
  where
  digit : Bool → Fin 2
  digit false = fzero
  digit true = fsuc fzero
  bit : Fin 2 → Bool
  bit fzero = false
  bit (fsuc _) = true
  read : ∀ b → bit (digit b) ≡ b
  read false = refl
  read true = refl

private
  taller : ∀ k → suc (grade k) ≤ grade (suc k)
  taller k = bigger plain plain (next-holds k)

  climbs : ∀ {j k} → j ≤ k → grade j ≤ grade k
  climbs {zero} {zero} z≤n = ≤-refl
  climbs {zero} {suc k} z≤n = ≤-trans (climbs {zero} {k} z≤n) (≤-trans up (taller k))
  climbs {suc j} {suc k} (s≤s le) with split le
    where
    split : ∀ {j k} → j ≤ k → (j ≡ k) ⊎ (suc j ≤ k)
    split {k = zero} z≤n = inl refl
    split {k = suc k} z≤n = inr (s≤s z≤n)
    split (s≤s le) with split le
    ... | inl refl = inl refl
    ... | inr lt = inr (s≤s lt)
  ... | inl refl = ≤-refl
  ... | inr lt = ≤-trans (climbs lt) (≤-trans up (taller k))

  someone : ∀ k → Level k
  someone zero = fzero
  someone (suc k) = Stores.close (next-holds k) (λ _ → false)

-- No level up to k holds the measures on level k.
missing : ∀ {j k} → j ≤ k → ¬ Measures (Level k) (Level j)
missing le holds = too-big (≤-trans (bigger plain plain holds) (climbs le))

------------------------------------------------------------------------
-- 7. Law 2 pays for them. At height n the levels 0 to n exist. The debt
-- asks for the measures on each. An offer is a seal together with a
-- package of k further levels, for any k. The selector is unchanged.

private
  num : ∀ {n} → Fin n → Nat
  num fzero = 0
  num (fsuc i) = suc (num i)

  num-low : ∀ {n} (i : Fin (suc n)) → num i ≤ n
  num-low fzero = z≤n
  num-low {suc n} (fsuc i) = s≤s (num-low i)

  top : ∀ n → Fin (suc n)
  top zero = fzero
  top (suc n) = fsuc (top n)

  num-top : ∀ n → num (top n) ≡ n
  num-top zero = refl
  num-top (suc n) = cong suc (num-top n)

  gather : ∀ {n} {A : Set} → (Fin n → A) → List A
  gather {zero} f = []
  gather {suc n} f = f fzero ∷ gather (λ i → f (fsuc i))

  gathered : ∀ {n} {A : Set} (f : Fin n → A) i → Member (f i) (gather f)
  gathered f fzero = here
  gathered f (fsuc i) = there (gathered (λ i → f (fsuc i)) i)

  -- A level of the enlarged stage is old, or one of the new ones.
  locate : ∀ {j n} k → j ≤ k + n → (j ≤ n) ⊎ Σ (Fin k) λ c → j ≡ suc (num c + n)
  locate zero le = inl le
  locate {j} {n} (suc k) le with last-one le
    where
    last-one : ∀ {j m} → j ≤ suc m → (j ≤ m) ⊎ (j ≡ suc m)
    last-one z≤n = inl z≤n
    last-one {m = zero} (s≤s z≤n) = inr refl
    last-one {m = suc m} (s≤s le) with last-one le
    ... | inl q = inl (s≤s q)
    ... | inr e = inr (cong suc e)
  ... | inr refl = inr (top k , cong (λ i → suc (i + n)) (sym (num-top k)))
  ... | inl q with locate k q
  ...   | inl old' = inl old'
  ...   | inr (c , e) = inr (keep c , trans e (cong (λ i → suc (i + n)) (sym (kept c))))
    where
    keep : ∀ {k} → Fin k → Fin (suc k)
    keep fzero = fzero
    keep (fsuc i) = fsuc (keep i)
    kept : ∀ {k} (i : Fin k) → num (keep i) ≡ num i
    kept fzero = refl
    kept (fsuc i) = cong suc (kept i)

-- Some level up to m holds the measures on level q.
Reached : Nat → Nat → Set
Reached m q = Σ Nat λ j → (j ≤ m) × Measures (Level q) (Level j)

debt : Nat → Agenda
debt n = record
  { Question = Fin (suc n) ; kind = λ _ → c-ctx
  ; Old = λ q → Reached n (num q) ; Missing = λ q → ¬ Reached n (num q)
  ; exclusive = λ _ yes no → no yes }

-- Every question is settled: only the newest level is still unmeasured.
settled? : ∀ n (q : Fin (suc n)) → Reached n (num q) ⊎ (¬ Reached n (num q))
settled? n q with locate 1 (s≤s (num-low q))
... | inl lt = inl (suc (num q) , lt , next-holds (num q))
... | inr (fzero , e) = inr λ { (j , le , holds) →
  missing (subst (λ k → j ≤ k) (drop (sym e)) le) holds }
  where
  drop : ∀ {i j} → suc i ≡ suc j → i ≡ j
  drop refl = refl

private
  file : ∀ {A B : Set} → A ⊎ B → Disposition A B ⊤
  file (inl a) = disp-derivable a
  file (inr b) = disp-underivable b

  filed : ∀ {A B : Set} (x : A ⊎ B) → Known (file x)
  filed (inl _) = tt
  filed (inr _) = tt

audit-debt : ∀ n → Survey (debt n)
audit-debt n = record { listed = gather (λ q → q) ; report = λ q → file (settled? n q) }

audited : ∀ n → Survey.Complete (audit-debt n)
audited n = gathered (λ q → q) , λ q → filed (settled? n q)

offer : ∀ s → Seal × Nat → Proposal (debt (height s))
offer s (a , k) = record
  { Clause = Fin k ; Paid = λ _ → ⊤ ; Admissible = Allowed s a
  ; Fills = λ q → Reached (k + n) (num q)
  ; Uses = λ { (j , _) c → j ≡ suc (num c + n) }
  ; unpaid = λ {q} → unpaid q }
  where
  n = height s
  unpaid : ∀ (q : Fin (suc n)) (r : Reached (k + n) (num q)) →
    (∀ (c : Fin k) → fst r ≡ suc (num c + n) → ¬ ⊤) → Reached n (num q)
  unpaid q (j , le , holds) none with locate k le
  ... | inl old' = j , old' , holds
  ... | inr (c , e) = ⊥-elim (none c e tt)

offers : ∀ s → Cone (debt (height s))
offers s = record
  { X = Seal × Nat ; offer = offer s
  ; Part = λ { (a , j) (b , k) → (a ≡ b) × (j < k) }
  ; Test = Nat ; before = λ i → i ≤ n ; after = λ { (_ , k) i → i ≤ k + n }
  ; weakening = λ { (_ , k) i le → ≤-trans le (more k) }
  ; burden = λ { (_ , k) → k } ; Critical = λ _ _ → ⊤ }
  where
  n = height s
  more : ∀ k → n ≤ k + n
  more zero = ≤-refl
  more (suc k) = ≤-trans (more k) up

module Repair (s : State) where
  private n = height s
  open Select (audit-debt n) (offers s) public

  -- The newest type is always still unmeasured. So the ledger never
  -- clears and the optional branch of Law 2 never opens.
  always-live : Agenda.Live (debt n)
  always-live = top n , λ { (j , le , holds) →
    missing (subst (λ k → j ≤ k) (sym (num-top n)) le) holds }

  private
    pays : ∀ k (q : Fin (suc n)) → Reached (suc k + n) (num q)
    pays k q = suc (num q) , s≤s (≤-trans (num-low q) (more k)) , next-holds (num q)
      where
      more : ∀ k → n ≤ k + n
      more zero = ≤-refl
      more (suc k) = ≤-trans (more k) up

    enough : ∀ a k → Allowed s a → Enough (a , suc k)
    enough a k ok = settle always-live ok (λ q _ → pays k q)

    accept : ∀ a → Allowed s a → AcceptS0 (Cone.G (offers s) (a , 1))
    accept a ok = accept-S0 (fst always-live) (snd always-live) ok (λ q _ → pays 0 q)
      λ { fzero _ → fst always-live , snd always-live , cong suc (num-top n) }

    idle : ∀ a → ¬ Enough (a , 0)
    idle a (settle (q , miss) _ paid) = miss (paid q miss)
    idle a (extend clear _ _) = snd always-live (clear (fst always-live))

    prime : ∀ a → Prime (Cone.Part (offers s)) Enough (a , 1)
    prime a (b , zero) _ = idle b
    prime a (b , suc j) (_ , s≤s ()) _

  -- Exactly one new type per act. Either bit may be written.
  selected : ∀ a → Allowed s a → Eligible (a , 1)
  selected a ok = advance-debt (audited n) (accept a ok) (prime a)

  only : ∀ a k → Eligible (a , k) → Allowed s a × (k ≡ 1)
  only a k e with _×_.proj₁ (Eligible.prime-base e) | _×_.proj₂ (Eligible.prime-base e)
  ... | extend clear _ _ , _ | _ = ⊥-elim (snd always-live (clear (fst always-live)))
  only a zero e | settle live ok paid , _ | _ = ⊥-elim (idle a (settle live ok paid))
  only a (suc zero) e | settle _ ok _ , _ | _ = ok , refl
  only a (suc (suc k)) e | settle _ ok _ , _ | least =
    ⊥-elim (least (a , 1) (refl , s≤s (s≤s z≤n)) (enough a 0 ok))

------------------------------------------------------------------------
-- 8. The strengthened law is consistent

-- Same states, same events and same lawful acts as the flat history. An
-- act is lawful when Law 2 selects it together with one new type.
Growing : World
Growing = Events λ s a → Repair.Eligible s (a , 1)

module Grown = Turns (λ s a → Repair.Eligible s (a , 1))
  (λ s x → Repair.selected s (issue s x) refl)
  (λ s a ok → _×_.proj₁ (Repair.only s a 1 ok))

same-acts : ∀ p s a → (World.Legal Growing s a → World.Legal (Flat p) s a) ×
                      (World.Legal (Flat p) s a → World.Legal Growing s a)
same-acts p s a =
  (λ ok → subst (World.Legal (Flat p) s) (sym (_×_.proj₁ (Repair.only s a 1 ok)))
                (Stage.winner s p (fresh a))) ,
  (λ ok → Repair.selected s a (quotes-right p s a ok))

-- The laboratories take turns here too. Level k belongs to laboratory
-- k mod 2, so each one's newest type holds the measures on the other's.
shares : Holdings Grown.setting
shares = record
  { Held = λ s v → Σ Nat λ k → (k ≤ height s) × (lab k ≡ v)
  ; El = λ { (k , _) → Level k } ; size = λ { (k , _) → grade k }
  ; finite = λ _ → plain ; point = λ { (k , _) → someone k }
  ; room = λ s → grade (height s) , λ { v (k , le , _) → climbs le } }

alive : Living Grown.setting shares
alive = record { equipped = equipped ; measured = measured }
  where
  open World Growing hiding (State)
  equipped : ∀ r → Lawful r → ∀ v N → Σ Nat λ n → (N ≤ n) × Holdings.Held shares (at r n) v
  equipped r _ v N = suc N , up , first-of v
    where
    first-of : ∀ v → Holdings.Held shares (at r (suc N)) v
    first-of left = 0 , z≤n , refl
    first-of right = 1 , subst (λ h → 1 ≤ h) (sym (Grown.clock r (suc N))) (s≤s z≤n) , refl
  cross : ∀ v w → ¬ (v ≡ w) → swap v ≡ w
  cross left left ne = ⊥-elim (ne refl)
  cross left right _ = refl
  cross right left _ = refl
  cross right right ne = ⊥-elim (ne refl)
  measured : ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ n (A : Holdings.Held shares (at r n) v) →
    Σ Nat λ m → (n ≤ m) × Σ (Holdings.Held shares (at r m) w) λ B →
      Measures (Holdings.El shares {at r n} {v} A) (Holdings.El shares {at r m} {w} B)
  measured r _ v w ne n (k , le , e) = suc n , up ,
    (suc k , subst (λ h → suc k ≤ h) (sym (Grown.clock r (suc n)))
                   (s≤s (subst (λ h → k ≤ h) (Grown.clock r n) le)) ,
     trans (cong swap e) (cross v w ne)) ,
    next-holds k

consistent : Law0⁺ Growing
consistent = record { law = Grown.satisfied ; holdings = shares ; living = alive }

module Outcome = Consequences shares alive

-- The two worlds have literally the same lawful histories, passing
-- through the same states.
same-states : ∀ p r n → World.at Growing r n ≡ World.at (Flat p) r n
same-states p r zero = refl
same-states p r (suc n) = cong (λ s → World.grow Growing s (fresh (r n))) (same-states p r n)

same-histories : ∀ p r → (World.Lawful Growing r → World.Lawful (Flat p) r) ×
                         (World.Lawful (Flat p) r → World.Lawful Growing r)
same-histories p r =
  (λ ok n → subst (λ s → World.Legal (Flat p) s (r n)) (same-states p r n)
              (_×_.proj₁ (same-acts p _ (r n)) (ok n))) ,
  (λ ok n → subst (λ s → World.Legal Growing s (r n)) (sym (same-states p r n))
              (_×_.proj₂ (same-acts p _ (r n)) (ok n)))

-- So on every one of them, whatever its choices: read with the flat
-- types there is never a stage with general products. Read with the types
-- the demand creates, each product of held types is held later.
contrast : ∀ p r → World.Lawful (Flat p) r →
  let open Holdings shares
      at = World.at Growing r in
  (∀ n → ¬ T.Products (height (World.at (Flat p) r (suc n)))) ×
  (∀ n (A : Item (at n)) (P : Of {at n} A → Item (at n)) →
     Σ Nat λ m → (n ≤ m) × Σ (Held (at m) right) λ C →
       Stores (Of {at n} A) (λ x → Of {at n} (P x)) (El {at m} {right} C))
contrast p r ok = StillFlat.no-products (still-flat p) r ok ,
  Outcome.products r (_×_.proj₂ (same-histories p r) ok) left right (λ ())
