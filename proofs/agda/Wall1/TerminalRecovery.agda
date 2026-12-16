{-# OPTIONS --safe --without-K #-}

-- A one-variable Unit expression is constant modulo beta, or has a
-- computable left inverse on its images. This is an external reader.
module Wall1.TerminalRecovery where

open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (¬_; _×_; _,_; inl; inr; ⊥-elim; cong; trans; sym)
open import Wall1.OpenNormalization
open import Wall1.TiedEvidence using (inspect)

U = Term zero

private
  variable
    a b s t p q : U

infixl 7 _[_]
_[_] : U → U → U
p [ t ] = sub (images t (λ ())) p

congruent : p ≈ q → ∀ t → p [ t ] ≈ q [ t ]
congruent e t = along (images t (λ ())) e

plug : ∀ p → s ≈ t → p [ s ] ≈ p [ t ]
plug star e = same
plug z e = e
plug (R a b) e = under (plug a e) (plug b e)

collapse : ∀ p → t ≈ star → p [ t ] ≈ star
collapse star e = same
collapse z e = e
collapse (R a b) e = join (under (collapse a e) (collapse b e)) (beta star)

split : R a b ≈ star → (a ≈ star) × (b ≈ star)
split {a} {b} h with invert (nf a) (nf b) (sound h)
  where
  invert : ∀ (a b : U) → contract a b ≡ star → (a ≡ star) × (b ≡ star)
  invert a star p = p , refl
  invert a z ()
  invert a (R _ _) ()
... | i , j = complete a star i , complete b star j

-- If an active context returns the point, its input was the point.
reflect : ∀ p → ¬ (p ≈ star) → p [ t ] ≈ star → t ≈ star
reflect star active _ = ⊥-elim (active same)
reflect z _ h = h
reflect (R a b) active h with split h | inspect b
... | l , r | inr k = reflect b k r
... | l , r | inl k = reflect a (λ j → active (join (under j k) (beta star))) l

-- At a surviving recursor take the right child. At the constructor
-- even this path has disappeared, so fill in a point instead.
child : U → U
child star = star
child z = star
child (R a b) = b

private
  descend : ∀ a b t u → ¬ (b ≈ star) → u ≈ (R a b) [ t ] →
            child (nf u) ≈ b [ t ]
  descend a b t u active e with inspect (b [ t ])
  ... | inl gone = join (identical (cong child (sound whole))) (back gone)
    where
    whole = join e (collapse (R a b) (reflect b active gone))
  ... | inr live = join (identical (cong child (sound e))) (peel _ _ no)
    where
    no : ¬ (nf (b [ t ]) ≡ star)
    no n = live (complete _ star n)
    peel : ∀ (x y : U) → ¬ (nf y ≡ star) → child (contract x (nf y)) ≈ y
    peel x y ok = join (identical (pick x (nf y) ok)) (back (reduces y))
      where
      pick : ∀ (x y : U) → ¬ (y ≡ star) → child (contract x y) ≡ y
      pick x star h = ⊥-elim (h refl)
      pick x z _ = refl
      pick x (R _ _) _ = refl

decode : U → U → U
decode star u = star
decode z u = u
decode (R a b) u with inspect b
... | inl _ = decode a u
... | inr _ = decode b (child (nf u))

recover : ∀ p → ¬ (p ≈ star) → ∀ t u → u ≈ p [ t ] → decode p u ≈ t
recover star a _ _ _ = ⊥-elim (a same)
recover z _ t u e = e
recover (R a b) active t u e with inspect b
... | inl k = recover a (λ j → active (join (under j k) (beta star))) t u
  (join e (join (under same (congruent k t)) (beta _)))
... | inr k = recover b k t _ (descend a b t u k e)

cancel : ∀ p → ¬ (p ≈ star) → ∀ s t → p [ s ] ≈ p [ t ] → s ≈ t
cancel p h s t eq = join (back (recover p h s _ same)) (recover p h t _ eq)

-- Can the change w ↦ R(*,w) be justified as an invertible change
-- of presentation? Even a one-sided inverse in this grammar forces
-- both expressions to be the variable, up to constructor conversion.
private
  fresh : ¬ (z {zero} ≈ star)
  fresh h with sound h
  ... | ()

  expose : R a b ≈ z → (a ≈ z) × (b ≈ star)
  expose {a} {b} e with inv (nf a) (nf b) (sound e)
    where
    inv : ∀ (i j : U) → contract i j ≡ z → (i ≡ z) × (j ≡ star)
    inv i star h = h , refl
    inv i z ()
    inv i (R _ _) ()
  ... | h , k = complete a z h , complete b star k

inverse : ∀ p q → p [ q ] ≈ z → (p ≈ z) × (q ≈ z)
inverse star q e = ⊥-elim (fresh (back e))
inverse z q e = same , e
inverse (R a b) q e with expose e
... | l , r with inverse a q l
... | h , k = join (under h (join (show b) r)) (beta z) , k
  where
  show : ∀ t → t ≈ t [ q ]
  show star = same
  show z = back k
  show (R a b) = under (show a) (show b)

no-retraction : ∀ p → ¬ (p [ R star z ] ≈ z)
no-retraction p e with inverse p (R star z) e
... | _ , h with sound h
... | ()

-- Nevertheless substitution by this expression reflects every old
-- conversion. On normal images no ordinary R node can have right
-- child z, since even the image of z has an R at its root.
tag : U
tag = R star z

unpack : U → U
unpack star = star
unpack z = z
unpack (R a star) = unpack a
unpack (R a z) = z
unpack (R a (R b t)) = contract (unpack a) (unpack (R b t))

private
  not-z : ∀ t → ¬ (nf (t [ tag ]) ≡ z)
  not-z star ()
  not-z z ()
  not-z (R a b) e = not-z a (prior (nf (a [ tag ])) (nf (b [ tag ])) e)
    where
    prior : ∀ (a b : U) → contract a b ≡ z → a ≡ z
    prior a star h = h
    prior a z ()
    prior a (R _ _) ()

  distributes : ∀ (a b : U) → ¬ (b ≡ z) →
    unpack (contract a b) ≡ contract (unpack a) (unpack b)
  distributes a star _ = refl
  distributes a z no = ⊥-elim (no refl)
  distributes a (R _ _) _ = refl

retract : ∀ p → unpack (nf (p [ tag ])) ≡ nf p
retract star = refl
retract z = refl
retract (R a b) = trans (distributes (nf (a [ tag ])) (nf (b [ tag ])) (not-z b))
  (combine (retract a) (retract b))
  where
  combine : ∀ {a b c d : U} → a ≡ b → c ≡ d → contract a c ≡ contract b d
  combine refl refl = refl

conservative : ∀ p q → p [ tag ] ≈ q [ tag ] → p ≈ q
conservative p q e = complete p q (trans (sym (retract p))
  (trans (cong unpack (sound e)) (retract q)))
