{-# OPTIONS --safe --without-K #-}

-- Decide the existence of ANY finite Unit recipe for an earlier h.
-- Search just the normalized reply and the specified finite fields.
module Wall1.FieldDecision where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (_⊎_; Fin; fzero; fsuc; inl; inr; ¬_; ⊥; ⊥-elim; sym; trans; cong)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence using (Dec)
open import Wall1.TerminalRecovery using (U; collapse)
open import Wall1.UnitFactors
open import Wall1.RetentionView using (equal)
open import Wall1.RetainedField
import Wall1.FixedIndices as F
open import Wall1.ReplyGrammar using (Based; Ready; push; hit; more; begin)

private
  variable
    n : Nat
    a b : Live

  Field : (Fin n → U) → Live → Set
  Field {n} C t = Σ (Fin n) λ i → form (C i) ≡ up t

  member : (n : Nat) (C : Fin n → U) (t : Live) → Dec (Field C t)
  member zero C t = inr (λ { (() , _) })
  member (suc n) C t with equal (form (C fzero)) (up t)
  ... | inl p = inl (fzero , p)
  ... | inr no with member n (λ i → C (fsuc i)) t
  ...   | inl (i , e) = inl (fsuc i , e)
  ...   | inr r = inr (λ { (fzero , e) → no e ; (fsuc i , e) → r (i , e) })

module Search {n : Nat} (C : Fin n → U) where
  open Record C

  data Built : Live → Set where
    copy : Field C a → Built a
    left-point : Built b → Built (pad b)
    node : Built a → Built b → Built (fork a b)

  test : ∀ a → Dec (Built a)
  test eye with member n C eye
  ... | inl p = inl (copy p)
  ... | inr no = inr (λ { (copy p) → no p })
  test (pad b) with member n C (pad b)
  ... | inl p = inl (copy p)
  ... | inr no with test b
  ...   | inl p = inl (left-point p)
  ...   | inr r = inr (λ { (copy p) → no p ; (left-point p) → r p })
  test (fork a b) with member n C (fork a b)
  ... | inl p = inl (copy p)
  ... | inr no with test a | test b
  ...   | inl p | inl q = inl (node p q)
  ...   | inr l | _ = inr (λ { (copy p) → no p ; (node p _) → l p })
  ...   | _ | inr r = inr (λ { (copy p) → no p ; (node _ q) → r q })

  Can : Form → Set
  Can pt = ⊤
  Can (up a) = Built a

  private
    from-field : ∀ i x → form (C i) ≡ x → Can x
    from-field i pt e = tt
    from-field i (up a) e = copy (i , e)

    merge : ∀ x y → Can x → Can y → Can (combine x y)
    merge x pt l _ = l
    merge pt (up _) _ r = left-point r
    merge (up _) (up _) l r = node l r

    parse : ∀ a → Can (gen a)
    parse (fixed _) = tt
    parse (get i) = from-field i _ refl
    parse (pair a b) = merge (gen a) (gen b) (parse a) (parse b)

    Result : Form → Set
    Result x = Σ (Recipe (Fin n)) λ a → Σ (eval a star ≈ star) λ _ → gen a ≡ x

    build : ∀ {t} → Built t → Result (up t)
    build (copy (i , e)) = get i , collapse (C i) same , e
    build (left-point p) with build p
    ... | a , l , e = pair (fixed star) a , join (under same l) (beta _) , cong (combine pt) e
    build (node p q) with build p | build q
    ... | a , l , e | b , r , f = pair a b , join (under l r) (beta _) ,
      trans (cong (λ x → combine x (gen b)) e) (cong (combine _) f)

    synth : ∀ x → Dec (Result x)
    synth pt = inl (fixed star , same , refl)
    synth (up t) with test t
    ... | inl p = inl (build p)
    ... | inr no = inr (λ { (a , _ , e) → no (move e (parse a)) })
      where
      move : ∀ {x y} → x ≡ y → Can x → Can y
      move refl p = p

  decide : ∀ h → Dec (Σ (Recipe (Fin n)) λ a → Valid a h)
  decide h with synth (form (F.pattern-of h))
  ... | inl (a , l , e) = inl (a , enough a h l e)
  ... | inr no = inr (λ { (a , ok) → no (a , empty {a} {h} ok , matches a h ok) })

-- With one stored expression, synthesis amounts to right divisibility.
module One (c : U) where
  open Record (λ (_ : ⊤) → c)

  client : Recipe ⊤ → U
  client (fixed _) = star
  client (get _) = z
  client (pair a b) = R (client a) (client b)

  private
    factor : ∀ a → form (client a) · form c ≡ gen a
    factor (fixed _) = refl
    factor (get _) with form c
    ... | pt = refl
    ... | up _ = refl
    factor (pair a b) rewrite distribute (form (client a)) (form (client b)) (form c)
                            | factor a | factor b = refl

  only : ∀ a h → Valid a h → form (client a) · form c ≡ form (F.pattern-of h)
  only a h ok = trans (factor a) (matches a h ok)

  enough′ : ∀ A (h : Program) → form A · form c ≡ form (F.pattern-of h) → Valid (alone tt A) h
  enough′ A h e = enough (alone tt A) h p (trans (sym (factor (alone tt A)))
    (trans (cong (λ t → form t · form c) (back′ A)) e))
    where
    p : eval (alone tt A) star ≈ star
    p = join (identical (single tt A star)) (collapse A (collapse c same))
    back′ : ∀ t → client (alone tt t) ≡ t
    back′ star = refl
    back′ z = refl
    back′ (R a b) rewrite back′ a | back′ b = refl

-- Two sharp controls. A duplicating field is informative but cannot
-- replay ANY choice. The shortest program admits exactly two codes.
duplicate : U
duplicate = R z z

private
  no-base : ∀ {v} → Based v → v ≡ up eye → ⊥
  no-base begin ()
  no-base (push {pt} _ _) ()
  no-base (push {up _} _ _) ()

  no-leaf : ∀ {v} → Ready v → v ≡ up eye → ⊥
  no-leaf (hit {pt} _) ()
  no-leaf (hit {up _} _) ()
  no-leaf (more {pt} _ _) ()
  no-leaf (more {up _} _ _) ()

  no-dup : ∀ {v} → Ready v → v ≡ form duplicate → ⊥
  no-dup (hit {pt} _) ()
  no-dup (hit {up _} p) refl = no-base p refl
  no-dup (more {pt} _ _) ()
  no-dup (more {up _} _ p) refl = no-leaf p refl

no-replay : ∀ {I : Set} a h → ¬ Record.Valid (λ (_ : I) → duplicate) a h
no-replay {I} a h ok with Record.extract (λ (_ : I) → duplicate) a h ok
... | _ , inl ()
... | _ , inr p = no-dup p refl

short : ∀ a c → a · c ≡ form (F.pattern-of F.example) →
        (c ≡ up eye) ⊎ (c ≡ up (pad eye))
short (up eye) (up _) refl = inr refl
short (up (pad eye)) (up _) refl = inl refl
short (up (pad (pad _))) (up _) ()
short (up (pad (fork _ _))) (up _) ()

short-only : ∀ c a → Record.Valid (λ (_ : ⊤) → c) a F.example →
             (form c ≡ up eye) ⊎ (form c ≡ up (pad eye))
short-only c a ok = short (form (One.client c a)) (form c) (One.only c a F.example ok)
