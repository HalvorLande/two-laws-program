{-# OPTIONS --safe --without-K #-}

-- Every direct program from S(*,u) to S(u,u) has to eliminate u
-- itself (up to conversion). It may make other calls as well.
module Wall1.NecessaryCall where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (fzero; ¬_; ⊥; ⊥-elim; cong; trans; sym; _×_; _,_; _⊎_; inl; inr)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence
open import Wall1.AmbiguityFamily using (u; x; y)
open import Wall1.ObservedProgram using (run; actual; naturality)
open import Wall1.PointObservation using (reply)
open import Wall1.TerminalRecovery using (split; U)
open import Wall1.TiedEvidence using (inspect)

private
  variable
    a b c t : Term 1
    p q r s : U

example : x ↝ y
example = use (call fzero first (call fzero point point)) u

-- A program avoids u if no scrutinee is convertible to it.
Avoids : a ↝ b → Set
Avoids (cast _) = ⊤
Avoids (use _ t) = ¬ (t ≈ u)
Avoids (then-do h k) = Avoids h × Avoids k

private
  before : a ↝ b → b ≈ star → a ≈ star
  before h e = cycle (then-do h (cast e)) (forward _)

  earlier : ∀ (A : Body 1) → at A t ≈ star → at A star ≈ star
  earlier {t} A = before (use A t)

  -- If a recursor is a selector up to conversion the right child
  -- has to disappear, and must already disappear at the point.
  peel : R a b ≈ ask fzero c t → (a ≈ ask fzero c t) × (b ≈ star)
  peel {a} {b} {c} {t} e with invert (nf a) (nf b) (sound e)
    where
    invert : ∀ i j → contract i j ≡ nf (ask fzero c t) →
             (i ≡ nf (ask fzero c t)) × (j ≡ star)
    invert i star eq = eq , refl
    invert i z ()
    invert i (R _ _) ()
    invert i (ask _ _ _) ()
  ... | h , k = complete _ _ h , complete _ _ k

  args : ask fzero a b ≈ ask fzero c t → (a ≈ c) × (b ≈ t)
  args {a} {b} {c} {t} e with invert (sound e)
    where
    invert : ∀ {p q r s : Term 1} → ask fzero p q ≡ ask fzero r s → (p ≡ r) × (q ≡ s)
    invert refl = refl , refl
  ... | h , k = complete a c h , complete b t k

  atom : ∀ (A : Body 1) → ¬ (t ≈ u) → at A t ≈ u → at A star ≈ u
  atom first no eq = ⊥-elim (no eq)
  atom second _ eq = eq
  atom point _ eq = eq
  atom neutral _ eq = eq
  atom {t} (rec A B) no eq with peel eq
  ... | l , r = join (under (atom A no l) (earlier {t} B r)) (beta u)
  atom {t} (call fzero A B) _ eq with args eq
  ... | l , r = inside fzero (earlier {t} A l) (earlier {t} B r)

  Prior : Term 1 → Set
  Prior a = (a ≈ y) ⊎ (a ≈ star)

  one : ∀ (A : Body 1) → ¬ (t ≈ u) → at A t ≈ y → Prior (at A star)
  one first _ _ = inr same
  one second _ _ = inr same
  one point _ _ = inr same
  one neutral _ e = inl e
  one {t} (rec A B) no e with peel e
  ... | l , r with one A no l
  ...   | inl g = inl (join (under g (earlier {t} B r)) (beta y))
  ...   | inr g = inr (join (under g (earlier {t} B r)) (beta star))
  one (call fzero A B) no e with args e
  ... | l , r = inl (inside fzero (atom A no l) (atom B no r))

  prior : (h : a ↝ b) → Avoids h → b ≈ y → Prior a
  prior (cast e) _ g = inl (join e g)
  prior (use A t) no g = one A no g
  prior (then-do h k) (l , r) e with prior k r e
  ... | inl g = prior h l g
  ... | inr g = inr (before h g)

required : (h : x ↝ y) → ¬ Avoids h
required h no with prior h no same
... | inl e with sound e
...   | ()
required h no | inr e with sound e
...   | ()

-- With the ambient mark gone, two live operations agree about
-- exactly which scrutinees are points. They need not agree otherwise.
record Live (σ : Sub 1 zero) : Set where
  field
    cleared : image σ ≈ star
    present : ¬ (sub σ u ≈ star)
open Live public

module Compare (σ τ : Sub 1 zero) (l : Live σ) (right-live : Live τ) where
  private
    points : ∀ t → sub σ t ≈ star → sub τ t ≈ star
    points star e = same
    points z e = cleared right-live
    points (R a b) e with split e
    ... | i , j = join (under (points a i) (points b j)) (beta star)
    points (ask fzero a b) e = ⊥-elim (present l
      (cycle (then-do (reindex σ (map-S fzero (forward a) (forward b))) (cast e)) (forward _)))

    no-mixed : ∀ t → sub τ t ≈ star → sub σ t ≈ star
    no-mixed star e = same
    no-mixed z e = cleared l
    no-mixed (R a b) e with split e
    ... | i , j = join (under (no-mixed a i) (no-mixed b j)) (beta star)
    no-mixed (ask fzero a b) e = ⊥-elim (present right-live
      (cycle (then-do (reindex τ (map-S fzero (forward a) (forward b))) (cast e)) (forward _)))

    keep-both : R p q ≈ R r s → ¬ (q ≈ star) → ¬ (s ≈ star) → (p ≈ r) × (q ≈ s)
    keep-both {p} {q} {r} {s} eq h k with invert (nf p) (nf q) (nf r) (nf s)
        (λ e → h (complete q star e)) (λ e → k (complete s star e)) (sound eq)
      where
      invert : ∀ (a b c d : U) → ¬ (b ≡ star) → ¬ (d ≡ star) →
               contract a b ≡ contract c d → (a ≡ c) × (b ≡ d)
      invert a star c d f _ _ = ⊥-elim (f refl)
      invert a b c star _ f _ = ⊥-elim (f refl)
      invert a z .a z _ _ refl = refl , refl
      invert a (R b t) .a (R .b .t) _ _ refl = refl , refl
    ... | i , j = complete _ _ i , complete _ _ j

    peel-step : ∀ t → R p (sub σ t) ≈ R q (sub τ t) → (p ≈ q) × (sub σ t ≈ sub τ t)
    peel-step t e with inspect (sub σ t)
    ... | inl i = join (back (drop i)) (join e (drop (points t i))) , join i (back (points t i))
      where
      drop : ∀ {a b : U} → b ≈ star → R a b ≈ a
      drop g = join (under same g) (beta _)
    ... | inr i = keep-both e i (λ j → i (no-mixed t j))

    agree : (h : a ↝ b) → ∀ d → ¬ (sub σ u ≈ sub τ u) →
            sub σ (run h d) ≈ sub τ (run h d) →
            (sub σ d ≈ sub τ d) × Avoids h
    agree (cast _) _ _ e = e , tt
    agree (use A t) d apart e with peel-step t e
    ... | i , j = i , (λ g → apart (join (back (along σ g)) (join j (along τ g))))
    agree (then-do h k) d apart e with agree k (run h d) apart e
    ... | i , j with agree h d apart i
    ...   | g , f = g , (f , j)

  -- A disagreement in the seed must survive every direct program.
  separates : (h : x ↝ y) → ¬ (sub σ u ≈ sub τ u) →
              ¬ (reply (reindex σ h) ≈ reply (reindex τ h))
  separates h apart e with agree h star apart
    (join (back (identical (trans (actual (reindex σ h)) (naturality σ h star))))
      (join e (identical (trans (actual (reindex τ h)) (naturality τ h star)))))
  ... | _ , bad = required h bad
