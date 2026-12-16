{-# OPTIONS --safe --without-K #-}

module Wall1.ProbeBranch where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import LawV2.SelfContainmentGenerativity using (fzero; ¬_; cong; sym; trans)
open import Wall1.OpenNormalization hiding (stable)
import Wall1.FixedNeutral as F

-- External inspection of the NORMAL FORM of one live response. The
-- code's two fields are selector-free terms in the original z context.
-- The key and BOTH fields must undergo the same substitution. Neither
-- this branch on syntax nor a raw normalizer is an object-level rule.
probe : Term 1
probe = ask fzero star star

keyPlain keyTagged : Term zero
keyPlain = sub F.plain probe
keyTagged = sub F.tagged probe

inspect : ∀ {n} → Term n → Bool
inspect (R star _) = false
inspect (R z _) = true
inspect (R (R _ _) _) = true
inspect (R (ask _ _ _) _) = true
inspect _ = false

pick : ∀ {n} → Bool → Term n → Term n → Term n
pick false x y = x
pick true x y = y

decode : ∀ {n} → Term n → Term n → Term n → Term n
decode k x y = pick (inspect (nf k)) x y

congruent : ∀ {n} {k l x x′ y y′ : Term n} →
            k ≈ l → x ≈ x′ → y ≈ y′ → decode k x y ≈ decode l x′ y′
congruent {l = l} eq p q rewrite sound eq with inspect (nf l)
... | false = p
... | true = q

-- A vanishing mark makes the entire selector-free input language
-- collapse. This is why losing the bit on that branch is harmless.
collapse : ∀ {n} (τ : Sub zero n) → nf (image τ) ≡ star →
           ∀ a → sub τ a ≈ star
collapse τ h star = same
collapse τ h z = complete (image τ) star h
collapse τ h (R a t) = join (under (collapse τ h a) (collapse τ h t)) (beta star)

private
  alive : ∀ {n} → Term n → Bool
  alive star = false
  alive _ = true

  low : ∀ {n} (τ : Sub zero n) → inspect (nf (sub τ keyPlain)) ≡ false
  low τ with nf (image τ)
  ... | star = refl
  ... | z = refl
  ... | R _ _ = refl
  ... | ask _ _ _ = refl

  high : ∀ {n} (τ : Sub zero n) → inspect (nf (sub τ keyTagged)) ≡ alive (nf (image τ))
  high τ with nf (image τ)
  ... | star = refl
  ... | z = refl
  ... | R _ _ = refl
  ... | ask _ _ _ = refl

-- Exactly the degeneracy at which the two keys can no longer be told
-- apart. Otherwise the tagged response still has a nonpoint first field.
collision : ∀ {n} (τ : Sub zero n) → sub τ keyPlain ≈ sub τ keyTagged →
            nf (image τ) ≡ star
collision τ h = gone (nf (image τ))
  (trans (sym (high τ)) (trans (cong inspect (sym (sound h))) (low τ)))
  where
  gone : ∀ {m} (t : Term m) → alive t ≡ false → t ≡ star
  gone star _ = refl
  gone z ()
  gone (R _ _) ()
  gone (ask _ _ _) ()

coincide : ∀ {n} (τ : Sub zero n) → nf (image τ) ≡ star →
           sub τ keyPlain ≈ sub τ keyTagged
coincide τ e = join (collapse τ e keyPlain) (back (collapse τ e keyTagged))

plain : ∀ {n} (τ : Sub zero n) a b →
        decode (sub τ keyPlain) (sub τ a) (sub τ b) ≈ sub τ a
plain τ a b rewrite low τ = same

tagged : ∀ {n} (τ : Sub zero n) a b →
         decode (sub τ keyTagged) (sub τ a) (sub τ b) ≈ sub τ b
tagged τ a b rewrite high τ with nf (image τ) in h
... | star = join (collapse τ h a) (back (collapse τ h b))
... | z = same
... | R _ _ = same
... | ask _ _ _ = same

-- The generated domain is closed under every substitution, including
-- those adding fresh selector premises, and under changing any of the
-- three representatives. The decoder receives NO generation witness.
key : Bool → Term zero
key false = keyPlain
key true = keyTagged

record Generated {n} (k x y : Term n) : Set where
  constructor instance-of
  field
    path : Sub zero n
    side : Bool
    a b : Term zero
    key-ok : k ≈ sub path (key side)
    left-ok : x ≈ sub path a
    right-ok : y ≈ sub path b
open Generated

initial : ∀ bit x y → Generated (key bit) x y
initial bit x y = instance-of identity bit x y
  (back (identical (unchanged (key bit))))
  (back (identical (unchanged x))) (back (identical (unchanged y)))

representatives : ∀ {n} {k x y k′ x′ y′ : Term n} → Generated k x y →
                  k′ ≈ k → x′ ≈ x → y′ ≈ y → Generated k′ x′ y′
representatives g r s t = instance-of (path g) (side g) (a g) (b g)
  (join r (key-ok g)) (join s (left-ok g)) (join t (right-ok g))

reindex : ∀ {m n} (σ : Sub m n) {k x y} → Generated k x y →
          Generated (sub σ k) (sub σ x) (sub σ y)
reindex σ g = instance-of (compose (path g) σ) (side g) (a g) (b g)
  (join (along σ (key-ok g)) (identical (composes (path g) σ (key (side g)))))
  (join (along σ (left-ok g)) (identical (composes (path g) σ (a g))))
  (join (along σ (right-ok g)) (identical (composes (path g) σ (b g))))

answer : ∀ {n} {k x y : Term n} (g : Generated k x y) →
         decode k x y ≈ sub (path g) (pick (side g) (a g) (b g))
answer (instance-of τ false a b p q r) = join (congruent p q r) (plain τ a b)
answer (instance-of τ true a b p q r) = join (congruent p q r) (tagged τ a b)

stable : ∀ {m n} (σ : Sub m n) {k x y} → Generated k x y →
         sub σ (decode k x y) ≈ decode (sub σ k) (sub σ x) (sub σ y)
stable σ g = join (along σ (answer g))
  (join (identical (composes (path g) σ (pick (side g) (a g) (b g))))
        (back (answer (reindex σ g))))

-- Restricting to this domain matters even if the KEY is a legitimate
-- reindexed response. Here a selector position in the mark is closed
-- to star while the unrelated right payload remains the neutral z.
module Outside where
  introduce : Sub zero 1
  introduce = images probe (λ ())

  erase : Sub 1 zero
  erase = images z (λ _ → point)

  k : Term 1
  k = sub introduce keyTagged

  changes : ¬ (sub erase (decode k star z) ≈
               decode (sub erase k) (sub erase star) (sub erase z))
  changes h with sound h
  ... | ()

  excluded : ¬ Generated k star z
  excluded g = changes (stable erase g)

-- A stricter test of the gap. Some pairs of answers on the generated
-- domain cannot be restrictions of ANY single open expression. Both
-- fixed substitutions preserve the same test for reducing to star.
private
  is-point : ∀ {n} → Term n → Bool
  is-point star = true
  is-point _ = false

  both : Bool → Bool → Bool
  both true b = b
  both false _ = false

  point-step : ∀ (a t : Term zero) →
               is-point (contract a t) ≡ both (is-point t) (is-point a)
  point-step a star = refl
  point-step a z = refl
  point-step a (R _ _) = refl

same-point : ∀ (p : Term 1) →
             is-point (nf (sub F.plain p)) ≡ is-point (nf (sub F.tagged p))
same-point star = refl
same-point z = refl
same-point (R p q)
  rewrite point-step (nf (sub F.plain p)) (nf (sub F.plain q))
        | point-step (nf (sub F.tagged p)) (nf (sub F.tagged q))
        | same-point p | same-point q = refl
same-point (ask fzero p q) = refl

no-generic : ∀ (p : Term 1) → sub F.plain p ≈ star → ¬ (sub F.tagged p ≈ z)
no-generic p l r = apart
  (trans (sym (cong is-point (sound l))) (trans (same-point p) (cong is-point (sound r))))
  where
  apart : ¬ (true ≡ false)
  apart ()

-- At the concrete pair (star,z) the decoder delivers precisely those
-- incompatible answers. When the two fields are promised to come from
-- one term instead, F.recover still reconstructs that term's normal form.
not-represented : ∀ (p : Term 1) →
                  sub F.plain p ≈ decode keyPlain star z →
                  ¬ (sub F.tagged p ≈ decode keyTagged star z)
not-represented = no-generic
