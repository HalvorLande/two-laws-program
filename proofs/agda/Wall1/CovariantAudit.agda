{-# OPTIONS --safe --without-K #-}

module Wall1.CovariantAudit where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; trans; sym; subst; Iso)
open import Wall1.Marginal using (Dec; Member; here; there; exists?)
open import Wall1.RetainSeal using (module Archived)
open Archived using (State; forward; q; old)
open import Wall1.RetainFour using
  (Command; Test; read; t0011; t1100; t0101; t1010; t1001; t0110; Word; stop; add; prior
  ; run; after; module Rule; maximal; cannot-miss)

-- A generic finite worklist. The bound counts individual insertions.
-- Testing closure uses the whole cover, even after an entry is removed.
private
  variable
    A B : Set

either : Dec A → Dec B → Dec (A ⊎ B)
either (inl a) _ = inl (inl a)
either (inr _) (inl b) = inl (inr b)
either (inr n) (inr m) = inr λ { (inl a) → n a ; (inr b) → m b }

pair : Dec A → Dec B → Dec (A × B)
pair (inl a) (inl b) = inl (a , b)
pair (inr n) _ = inr λ { (a , _) → n a }
pair _ (inr m) = inr λ { (_ , b) → m b }

neg : Dec A → Dec (¬ A)
neg (inl a) = inr (λ n → n a)
neg (inr n) = inl n

module Work {R : Set} (eq : ∀ x y → Dec (_≡_ {A = R} x y))
            (xs : List R) (cover : ∀ x → Member x xs)
            (base : R) (p a : R → R) where
  data Reach : R → Set where
    root : Reach base
    left : ∀ {x} → Reach x → Reach (p x)
    right : ∀ {x} → Reach x → Reach (a x)

  data Size : List R → Nat → Set where
    nil : Size [] 0
    more : ∀ {x l n} → Size l n → Size (x ∷ l) (suc n)

  size : ∀ l → Σ Nat (Size l)
  size [] = 0 , nil
  size (x ∷ l) with size l
  ... | n , b = suc n , more b

  drop : ∀ {x l n} → Size l (suc n) → Member x l →
         Σ (List R) (λ k → Size k n × (∀ z → Member z l → (z ≡ x) ⊎ Member z k))
  drop (more b) here = _ , b , λ { _ here → inl refl ; _ (there m) → inr m }
  drop (more nil) (there ())
  drop (more (more b)) (there m) with drop (more b) m
  ... | k , c , use = _ , more c , λ { _ here → inr here ; z (there j) → lift (use z j) }
    where
    lift : ∀ {z y x} → (z ≡ x) ⊎ Member z k → (z ≡ x) ⊎ Member z (y ∷ k)
    lift (inl e) = inl e
    lift (inr h) = inr (there h)

  search : ∀ n {l} → Size l n → (K : R → Set) → (∀ x → Dec (K x)) →
           K base → (∀ x → K x → Reach x) → (∀ x → ¬ K x → Member x l) →
           ∀ x → Dec (Reach x)
  search zero nil K test _ sound remaining x with test x
  ... | inl k = inl (sound x k)
  ... | inr no = ⊥-elim (absent (remaining x no))
    where
    absent : Member x [] → ⊥
    absent ()
  search (suc n) slots K test first sound remaining x with
    exists? (λ r → K r × (¬ K (p r) ⊎ ¬ K (a r)))
      (λ r → pair (test r) (either (neg (test (p r))) (neg (test (a r))))) xs cover
  ... | inr closed = decide (test x)
    where
    total : ∀ {z} → Reach z → K z
    total root = first
    total (left {z} w) with test (p z)
    ... | inl k = k
    ... | inr no = ⊥-elim (closed (z , total w , inl no))
    total (right {z} w) with test (a z)
    ... | inl k = k
    ... | inr no = ⊥-elim (closed (z , total w , inr no))

    decide : Dec (K x) → Dec (Reach x)
    decide (inl k) = inl (sound x k)
    decide (inr no) = inr (λ r → no (total r))
  ... | inl (r , known , gap) = insert next
    where
    next : Σ R (λ z → Reach z × ¬ K z)
    next = choose gap
      where
      choose : ¬ K (p r) ⊎ ¬ K (a r) → Σ R (λ z → Reach z × ¬ K z)
      choose (inl no) = p r , left (sound r known) , no
      choose (inr no) = a r , right (sound r known) , no

    insert : Σ R (λ z → Reach z × ¬ K z) → Dec (Reach x)
    insert (z , w , no) with drop slots (remaining z no)
    ... | rest , smaller , split = search n smaller (λ y → (y ≡ z) ⊎ K y)
      (λ y → either (eq y z) (test y)) (inr first)
      (λ { .z (inl refl) → w ; y (inr k) → sound y k }) keep x
      where
      keep : ∀ y → ¬ ((y ≡ z) ⊎ K y) → Member y rest
      keep y fresh with split y (remaining y (λ k → fresh (inr k)))
      ... | inl e = ⊥-elim (fresh (inl e))
      ... | inr m = m

  decide : ∀ x → Dec (Reach x)
  decide = search (fst (size xs)) (snd (size xs)) (λ x → x ≡ base)
    (λ x → eq x base) refl (λ { .base refl → root }) (λ x _ → cover x)

-- No assumption that every intermediate reading is balanced.
Row = Bool × Bool × Bool × Bool

table : (State → Bool) → Row
table f = f (false , false) , f (false , true) , f (true , false) , f (true , true)

look : Row → State → Bool
look (i , j , k , l) (false , false) = i
look (i , j , k , l) (false , true) = j
look (i , j , k , l) (true , false) = k
look (i , j , k , l) (true , true) = l

rows : List Row
rows = (false , false , false , false) ∷
       (false , false , false , true) ∷
       (false , false , true , false) ∷
       (false , false , true , true) ∷
       (false , true , false , false) ∷
       (false , true , false , true) ∷
       (false , true , true , false) ∷
       (false , true , true , true) ∷
       (true , false , false , false) ∷
       (true , false , false , true) ∷
       (true , false , true , false) ∷
       (true , false , true , true) ∷
       (true , true , false , false) ∷
       (true , true , false , true) ∷
       (true , true , true , false) ∷
       (true , true , true , true) ∷ []

covers : ∀ x → Member x rows
covers (false , false , false , false) = here
covers (false , false , false , true) = there (here)
covers (false , false , true , false) = there (there (here))
covers (false , false , true , true) = there (there (there (here)))
covers (false , true , false , false) = there (there (there (there (here))))
covers (false , true , false , true) = there (there (there (there (there (here)))))
covers (false , true , true , false) = there (there (there (there (there (there (here))))))
covers (false , true , true , true) = there (there (there (there (there (there (there (here)))))))
covers (true , false , false , false) = there (there (there (there (there (there (there (there (here))))))))
covers (true , false , false , true) = there (there (there (there (there (there (there (there (there (here)))))))))
covers (true , false , true , false) = there (there (there (there (there (there (there (there (there (there (here))))))))))
covers (true , false , true , true) = there (there (there (there (there (there (there (there (there (there (there (here)))))))))))
covers (true , true , false , false) = there (there (there (there (there (there (there (there (there (there (there (there (here))))))))))))
covers (true , true , false , true) = there (there (there (there (there (there (there (there (there (there (there (there (there (here)))))))))))))
covers (true , true , true , false) = there (there (there (there (there (there (there (there (there (there (there (there (there (there (here))))))))))))))
covers (true , true , true , true) = there (there (there (there (there (there (there (there (there (there (there (there (there (there (there (here)))))))))))))))

bit : ∀ (a b : Bool) → Dec (a ≡ b)
bit false false = inl refl
bit false true = inr (λ ())
bit true false = inr (λ ())
bit true true = inl refl

product : (∀ (x y : A) → Dec (x ≡ y)) → (∀ (x y : B) → Dec (x ≡ y)) →
          ∀ (x y : A × B) → Dec (x ≡ y)
product f h (a , b) (c , d) with f a c | h b d
... | inl refl | inl refl = inl refl
... | inr no | _ = inr λ { refl → no refl }
... | _ | inr no = inr λ { refl → no refl }

pull : (State → State) → Row → Row
pull op t = table (λ z → look t (op z))

module Check (g : Command) where
  module W = Work (product bit (product bit (product bit bit))) rows covers
                  (table old) (pull (forward q)) (pull (Iso.to g))
  open W using (Reach; root; left; right)

  tab : ∀ {f h} → (∀ z → f z ≡ h z) → table f ≡ table h
  tab same rewrite same (false , false) | same (false , true)
                 | same (true , false) | same (true , true) = refl

  fetch : ∀ f z → look (table f) z ≡ f z
  fetch f (false , false) = refl
  fetch f (false , true) = refl
  fetch f (true , false) = refl
  fetch f (true , true) = refl

  sound : ∀ {x} → Reach x → Σ Word (λ w → ∀ z → run g w z ≡ look x z)
  sound root = stop , λ z → sym (fetch old z)
  sound (left {x} p) with sound p
  ... | w , ok = prior w , λ z → trans (ok (forward q z))
              (sym (fetch (λ y → look x (forward q y)) z))
  sound (right {x} p) with sound p
  ... | w , ok = add w , λ z → trans (ok (Iso.to g z))
              (sym (fetch (λ y → look x (Iso.to g y)) z))

  complete : ∀ w → Reach (table (run g w))
  complete stop = root
  complete (prior w) = subst Reach
    (tab {λ z → look (table (run g w)) (forward q z)} {run g (prior w)}
      (λ z → fetch (run g w) (forward q z))) (left (complete w))
  complete (add w) = subst Reach
    (tab {λ z → look (table (run g w)) (Iso.to g z)} {run g (add w)}
      (λ z → fetch (run g w) (Iso.to g z))) (right (complete w))

  can : ∀ t → Dec (after g t)
  can t with W.decide (table (read t))
  ... | inr no = inr λ { (w , eq) → no (subst Reach (tab {run g w} {read t} eq) (complete w)) }
  ... | inl w with sound w
  ...   | u , ok = inl (u , λ z → trans (ok z) (fetch (read t) z))

  obtain : Rule.Eligible g → ∀ t → ¬ (t ≡ t0011) → after g t
  obtain e t fresh with can t
  ... | inl w = w
  ... | inr no = ⊥-elim (cannot-miss g e t fresh no)

  full : Rule.Eligible g → ∀ t → after g t
  full e t0011 = stop , λ _ → refl
  full e t1100 = obtain e t1100 (λ ())
  full e t0101 = obtain e t0101 (λ ())
  full e t1010 = obtain e t1010 (λ ())
  full e t1001 = obtain e t1001 (λ ())
  full e t0110 = obtain e t0110 (λ ())

  wins? : Dec (Rule.Eligible g)
  wins? with can t1100 | can t0101 | can t1010 | can t1001 | can t0110
  ... | inr n | _ | _ | _ | _ = inr (λ e → n (full e t1100))
  ... | _ | inr n | _ | _ | _ = inr (λ e → n (full e t0101))
  ... | _ | _ | inr n | _ | _ = inr (λ e → n (full e t1010))
  ... | _ | _ | _ | inr n | _ = inr (λ e → n (full e t1001))
  ... | _ | _ | _ | _ | inr n = inr (λ e → n (full e t0110))
  ... | inl b | inl c | inl d | inl e | inl f = inl (maximal g λ
    { t0011 → stop , λ _ → refl ; t1100 → b ; t0101 → c ; t1010 → d ; t1001 → e ; t0110 → f })
