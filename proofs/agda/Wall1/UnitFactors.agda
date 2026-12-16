{-# OPTIONS --safe --without-K #-}

-- Unary Unit expressions. After normalization a nonpoint tree is a
-- variable, a node with point base, or a node with two live children.
-- Substitution in live trees grafts at every variable leaf.
module Wall1.UnitFactors where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (¬_; _⊎_; inl; inr; ⊥; ⊥-elim; sym; trans; cong; _≤_; _<_; ≤-refl; ≤-trans; s≤s; z≤n)
open import Wall1.OpenNormalization
open import Wall1.TerminalRecovery using (U; _[_]; congruent; plug; collapse)
import Wall1.ReverseOrder as O

data Live : Set where
  eye : Live
  pad : Live → Live
  fork : Live → Live → Live

data Form : Set where
  pt : Form
  up : Live → Form

combine : Form → Form → Form
combine a pt = a
combine pt (up b) = up (pad b)
combine (up a) (up b) = up (fork a b)

form : U → Form
form star = pt
form z = up eye
form (R a b) = combine (form a) (form b)

raw : Live → U
raw eye = z
raw (pad b) = R star (raw b)
raw (fork a b) = R (raw a) (raw b)

read : Form → U
read pt = star
read (up a) = raw a

private
  variable
    a b c d s t u v p q : Live
    i j k : Nat
    x y : U
  map₂ : ∀ {A B : Set} (f : A → A → B) {a b c d} → a ≡ b → c ≡ d → f a c ≡ f b d
  map₂ f refl refl = refl

canonical : x ≈ y → form x ≡ form y
canonical same = refl
canonical (back e) = sym (canonical e)
canonical (join e f) = trans (canonical e) (canonical f)
canonical (beta _) = refl
canonical (under l r) = map₂ combine (canonical l) (canonical r)

quote-live : ∀ a → form (raw a) ≡ up a
quote-live eye = refl
quote-live (pad a) rewrite quote-live a = refl
quote-live (fork a b) rewrite quote-live a | quote-live b = refl

quote-form : ∀ a → form (read a) ≡ a
quote-form pt = refl
quote-form (up a) = quote-live a

reduce : ∀ x → x ≈ read (form x)
reduce star = same
reduce z = same
reduce (R a b) = join (under (reduce a) (reduce b)) (step′ (form a) (form b))
  where
  step′ : ∀ a b → R (read a) (read b) ≈ read (combine a b)
  step′ a pt = beta _
  step′ pt (up b) = same
  step′ (up a) (up b) = same

reflect : form x ≡ form y → x ≈ y
reflect {x} {y} e = join (reduce x) (join (identical (cong read e)) (back (reduce y)))

un-up : up a ≡ up b → a ≡ b
un-up refl = refl

raw-inj : raw a ≈ raw b → a ≡ b
raw-inj {a} {b} e = un-up (trans (sym (quote-live a)) (trans (canonical e) (quote-live b)))

active : ∀ a → ¬ (raw a ≈ star)
active a e with trans (sym (quote-live a)) (canonical e)
... | ()

infixl 7 _∙_
_∙_ : Live → Live → Live
eye ∙ t = t
pad a ∙ t = pad (a ∙ t)
fork a b ∙ t = fork (a ∙ t) (b ∙ t)

id-r : ∀ a → a ∙ eye ≡ a
id-r eye = refl
id-r (pad b) = cong pad (id-r b)
id-r (fork a b) = map₂ fork (id-r a) (id-r b)

assoc : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)
assoc eye b c = refl
assoc (pad a) b c = cong pad (assoc a b c)
assoc (fork a d) b c = map₂ fork (assoc a b c) (assoc d b c)

graft : ∀ a b → raw (a ∙ b) ≡ raw a [ raw b ]
graft eye b = refl
graft (pad a) b = cong (R star) (graft a b)
graft (fork a c) b = map₂ R (graft a b) (graft c b)

infixl 7 _·_
_·_ : Form → Form → Form
pt · t = pt
up a · pt = pt
up a · up t = up (a ∙ t)

action : ∀ x y → form (x [ y ]) ≡ form x · form y
action x y = trans (canonical (join (congruent (reduce x) y)
  (plug (read (form x)) (reduce y)))) (go (form x) (form y))
  where
  go : ∀ a b → form (read a [ read b ]) ≡ a · b
  go pt _ = refl
  go (up a) pt = canonical (collapse (raw a) same)
  go (up a) (up b) = trans (cong form (sym (graft a b))) (quote-live _)

-- The length of the path from the root always taking the right edge.
depth : Live → Nat
depth eye = 0
depth (pad a) = suc (depth a)
depth (fork _ b) = suc (depth b)

additive : ∀ a b → depth (a ∙ b) ≡ depth a + depth b
additive eye b = refl
additive (pad a) b = cong suc (additive a b)
additive (fork a c) b = cong suc (additive c b)

private
  grows : ∀ a b → depth b ≤ depth (a ∙ b)
  grows a b rewrite additive a b = O.pad (depth a) (depth b)

  smaller : ∀ a b → ¬ (suc (depth (a ∙ b)) ≡ depth b)
  smaller a b e = O.absurd (raise e (s≤s (grows a b)))
    where
    raise : ∀ {i j k} → j ≡ k → i ≤ j → i ≤ k
    raise refl h = h

  un-pad : pad a ≡ pad b → a ≡ b
  un-pad refl = refl

  left : fork a b ≡ fork c d → a ≡ c
  left refl = refl

  right : fork a b ≡ fork c d → b ≡ d
  right refl = refl

-- Both cancellations hold. The right cancellation says every
-- nonpoint substitution preserves AND reflects the old equations.
left-cancel : ∀ a → a ∙ t ≡ a ∙ u → t ≡ u
left-cancel eye h = h
left-cancel (pad a) h = left-cancel a (un-pad h)
left-cancel (fork a b) h = left-cancel b (right h)

right-cancel : ∀ a b t → a ∙ t ≡ b ∙ t → a ≡ b
right-cancel eye eye t h = refl
right-cancel eye (pad b) t h = ⊥-elim (smaller b t (cong depth (sym h)))
right-cancel eye (fork a b) t h = ⊥-elim (smaller b t (cong depth (sym h)))
right-cancel (pad a) eye t h = ⊥-elim (smaller a t (cong depth h))
right-cancel (fork a b) eye t h = ⊥-elim (smaller b t (cong depth h))
right-cancel (pad a) (pad b) t h = cong pad (right-cancel a b t (un-pad h))
right-cancel (fork a b) (fork c d) t h =
  map₂ fork (right-cancel a c t (left h)) (right-cancel b d t (right h))

faithful : ∀ a b t → a · up t ≡ b · up t → a ≡ b
faithful pt pt _ _ = refl
faithful (up a) (up b) t e = cong up (right-cancel a b t (un-up e))

conservative : ∀ x y t → ¬ (t ≈ star) → x [ t ] ≈ y [ t ] → x ≈ y
conservative x y t live e with form t in h
... | pt = ⊥-elim (live (reflect h))
... | up a = reflect (faithful (form x) (form y) a (trans (sym (rewrite′ x))
    (trans (canonical e) (rewrite′ y))))
  where
  rewrite′ : ∀ x → form (x [ t ]) ≡ form x · up a
  rewrite′ x = trans (action x t) (cong (form x ·_) h)

-- Every suffix factor is on the right branch. Two decompositions of
-- a common live image have comparable factors. No linearity assumption
-- on the number of occurrences of the substituted variable is used.
infix 4 _≼_
_≼_ : Live → Live → Set
a ≼ b = Σ Live λ k → a ∙ k ≡ b

suffix : ∀ a b t u → a ∙ t ≡ b ∙ u →
         (Σ Live λ k → t ≡ k ∙ u) ⊎ (Σ Live λ k → u ≡ k ∙ t)
suffix eye b t u e = inl (b , e)
suffix (pad a) eye t u e = inr (pad a , sym e)
suffix (fork a b) eye t u e = inr (fork a b , sym e)
suffix (pad a) (pad b) t u e = suffix a b t u (un-pad e)
suffix (fork a b) (fork c d) t u e = suffix b d t u (right e)

common : ∀ a b t u → a ∙ t ≡ b ∙ u → (a ≼ b) ⊎ (b ≼ a)
common a b t u e with suffix a b t u e
... | inl (k , g) = inl (k , right-cancel (a ∙ k) b u
  (trans (assoc a k u) (trans (cong (a ∙_) (sym g)) e)))
... | inr (k , g) = inr (k , right-cancel (b ∙ k) a t
  (trans (assoc b k t) (trans (cong (b ∙_) (sym g)) (sym e))))

meet : ∀ a b → (a ≼ b) ⊎ (b ≼ a) → Σ Live λ t → Σ Live λ u → a ∙ t ≡ b ∙ u
meet a b (inl (k , h)) = k , eye , trans h (sym (id-r b))
meet a b (inr (k , h)) = eye , k , trans (id-r a) (sym h)
