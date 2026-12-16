{-# OPTIONS --safe --without-K #-}

-- A record is a family of unary Unit expressions of the hidden input.
-- A client can read any field, use any fixed Unit term, and eliminate
-- into constant Unit. A client is chosen before the hidden value.
module Wall1.RetainedField where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (_,_; _⊎_; inl; inr; ¬_; ⊥; ⊥-elim; sym; trans; cong)
open import Wall1.OpenNormalization hiding (generic)
open import Wall1.DirectedEvidence using (_↝_)
open import Wall1.TerminalRecovery using (U; _[_]; congruent; plug; collapse; split)
open import Wall1.UnitFactors
open import Wall1.ReplyGrammar
import Wall1.FixedIndices as F

Program = F.x ↝ F.y

data Recipe (I : Set) : Set where
  fixed : U → Recipe I
  get : I → Recipe I
  pair : Recipe I → Recipe I → Recipe I

private
  variable
    I : Set

alone : ∀ {I} → I → U → Recipe I
alone i star = fixed star
alone i z = get i
alone i (R a b) = pair (alone i a) (alone i b)

-- Point and generic inputs suffice to verify a proposed recipe.
-- In particular the client is allowed the external neutral w.
module Record (C : I → U) where
  eval : Recipe I → U → U
  eval (fixed t) v = t
  eval (get i) v = C i [ v ]
  eval (pair a b) v = R (eval a v) (eval b v)

  gen : Recipe I → Form
  gen (fixed _) = pt
  gen (get i) = form (C i)
  gen (pair a b) = combine (gen a) (gen b)

  Valid : Recipe I → Program → Set
  Valid a h = ∀ v → eval a v ≈ F.response h v

  -- Substitution preserves normalized combination.
  distribute : ∀ a b x → combine a b · x ≡ combine (a · x) (b · x)
  distribute a pt x = refl
  distribute pt (up _) pt = refl
  distribute pt (up _) (up _) = refl
  distribute (up _) (up _) pt = refl
  distribute (up _) (up _) (up _) = refl

  natural : ∀ a → eval a star ≈ star → ∀ v → form (eval a v) ≡ gen a · form v
  natural (fixed t) e v = canonical e
  natural (get i) _ v = action (C i) v
  natural (pair a b) e v with split e
  ... | l , r rewrite natural a l v | natural b r v = sym (distribute (gen a) (gen b) (form v))

  empty : ∀ {a h} → Valid a h → eval a star ≈ star
  empty {a} {h} ok = join (ok star) (join (identical (F.instantiate h star))
    (collapse (F.pattern-of h) same))

  private
    identity′ : ∀ a → a · up eye ≡ a
    identity′ pt = refl
    identity′ (up a) = cong up (id-r a)

    generic : ∀ t → form (t [ z ]) ≡ form t
    generic t = trans (action t z) (identity′ (form t))

  needed : ∀ a (h : Program) → eval a star ≈ star → eval a z ≈ F.response h z → gen a ≡ form (F.pattern-of h)
  needed a h p e = trans (sym (identity′ (gen a))) (trans (sym (natural a p z))
    (trans (canonical (join e (identical (F.instantiate h z)))) (generic (F.pattern-of h))))

  matches : ∀ a h → Valid a h → gen a ≡ form (F.pattern-of h)
  matches a h ok = needed a h (empty {a} {h} ok) (ok z)

  enough : ∀ a h → eval a star ≈ star → gen a ≡ form (F.pattern-of h) → Valid a h
  enough a h p e v = join (reflect (trans (natural a p v)
    (trans (cong (_· form v) e) (sym (action (F.pattern-of h) v)))))
    (back (identical (F.instantiate h v)))

  single : ∀ i A v → eval (alone i A) v ≡ A [ C i [ v ] ]
  single i star v = refl
  single i z v = refl
  single i (R a b) v rewrite single i a v | single i b v = refl

  raw-enough : ∀ i → form (C i) ≡ up eye → ∀ h → Valid (alone i (F.pattern-of h)) h
  raw-enough i e h v = join (identical (single i (F.pattern-of h) v))
    (join (plug (F.pattern-of h) (congruent (reflect {x = C i} {y = z} e) v))
      (back (identical (F.instantiate h v))))

  -- A successful recipe can be reduced to a single field if the
  -- provider is free to select which program to commit to.
  Useful : Form → Set
  Useful x = (x ≡ up eye) ⊎ Ready x

  private
    step-right : ∀ x y b c → combine x (up b) ≡ combine y (up c) → b ≡ c
    step-right pt pt b .b refl = refl
    step-right (up _) (up _) b .b refl = refl

    step-left : ∀ x y b c → combine x (up b) ≡ combine y (up c) → x ≡ y
    step-left pt pt _ _ _ = refl
    step-left (up _) (up _) _ _ refl = refl

    unfold′ : ∀ {v} x b → Ready v → v ≡ combine x (up b) → Useful x ⊎ Useful (up b)
    unfold′ x b (hit {a} p) e = inr (inl (sym (cong up (step-right a x eye b e))))
    unfold′ x b (more {a} c p) e with step-left a x c b e
    ... | refl = inl (inr p)

    unroll : ∀ x y → Useful (combine x y) → Useful x ⊎ Useful y
    unroll x pt p = inl p
    unroll pt (up b) (inl ())
    unroll (up _) (up b) (inl ())
    unroll x (up b) (inr p) = unfold′ x b p refl

    impossible : ∀ {v} → Ready v → v ≡ pt → ⊥
    impossible (hit {pt} _) ()
    impossible (hit {up _} _) ()
    impossible (more {pt} _ _) ()
    impossible (more {up _} _ _) ()

    find : ∀ a → Useful (gen a) → Σ I λ i → Useful (form (C i))
    find (fixed _) (inl ())
    find (fixed _) (inr p) = ⊥-elim (impossible p refl)
    find (get i) p = i , p
    find (pair a b) p with unroll (gen a) (gen b) p
    ... | inl l = find a l
    ... | inr r = find b r

  extract : ∀ a h → Valid a h → Σ I λ i → Useful (form (C i))
  extract a h ok = find a (inr (move (matches a h ok) (forced h)))
    where
    move : ∀ {x y} → x ≡ y → Ready y → Ready x
    move refl p = p

  choose : ∀ i → Useful (form (C i)) → Σ Program λ h → Σ (Recipe I) λ a → Valid a h
  choose i (inl e) = F.example , alone i (F.pattern-of F.example) , raw-enough i e F.example
  choose i (inr p) with realize p
  ... | h , e = h , get i , enough (get i) h (collapse (C i) same) (sym e)
