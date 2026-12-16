{-# OPTIONS --safe --without-K #-}

-- Client requests a ↝ reply, for a chosen independently of the
-- program. Determine every possible positive, and construct one
-- program realizing all the possible positives in any finite menu.
module Wall1.DirectedQuestions where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (_⊎_; inl; inr; _×_; _,_; ¬_; ⊥; ⊥-elim; sym; cong)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence
open import Wall1.TerminalRecovery using (U; _[_]; congruent)
open import Wall1.ObservedProgram using (run)
open import Wall1.BlindRecovery using (value; special)
open import Wall1.UseSection using (Section; forced)
open import Wall1.UnitFactors using (read; form; reduce; combine; Form; pt; up; eye; raw)
open import Wall1.ReplyGrammar using (Ready; hit; more)
open import Wall1.AnswerChannel using (preserve)
open import Wall1.Envelope using (Embed; atom; split; negative)

private
  variable
    p q a b v w t : U
    x : Form

-- Prefixing the old source is a permitted move. A program's reply
-- is a left-associated sequence of R nodes starting at the point.
enter : ∀ (a b : U) → a ↝ R a b
enter a b = then-do (cast (back (beta a))) (map-R (cast same) (forward b))

data Spine : U → Set where
  start : Spine star
  extend : Spine a → Spine (R a b)

private
  trace : (h : a ↝ b) → ∀ d → Spine d → Spine (run h d)
  trace (cast _) _ s = s
  trace (use _ _) _ s = extend s
  trace (then-do h k) d s = trace k (run h d) (trace h d s)

  base : ∀ (p q : U) → z ⊑ contract p q → z ⊑ p
  base p star h = h
  base p z (skip h) = h
  base p (R _ _) (skip h) = h

  never : Spine t → ∀ v → ¬ (z ⊑ nf (t [ v ]))
  never start _ ()
  never (extend {a} {b} s) v h = never s v (base (nf (a [ v ])) (nf (b [ v ])) h)

  layer : ∀ p q → R a b ⊑ contract p q → (R a b ⊑ p) ⊎ ((a ⊑ p) × (b ⊑ q))
  layer p star h = inl h
  layer p z (skip h) = inl h
  layer p z (keep l r) = inr (l , r)
  layer p (R _ _) (skip h) = inl h
  layer p (R _ _) (keep l r) = inr (l , r)

  project : Spine t → ∀ a b v → R (nf a) (nf b) ⊑ nf (t [ v ]) → Embed b v
  project start a b v ()
  project (extend {p} {q} s) a b v h with layer (nf (p [ v ])) (nf (q [ v ])) h
  ... | inl l = project s a b v l
  ... | inr (_ , r) = q , realize b (q [ v ]) r

  arg : Spine t → ∀ a b v → R a b ↝ t [ v ] → Embed b v
  arg s a b v h with nf b in e | prune h
  ... | star | _ = star , cast (complete b star e)
  ... | z | q = project s a b v (restore e q)
    where
    restore : ∀ {x y : U} → x ≡ z → R (nf a) z ⊑ y → R (nf a) x ⊑ y
    restore refl p = p
  ... | R c d | q = project s a b v (restore e q)
    where
    restore : ∀ {x y : U} → x ≡ R c d → R (nf a) (R c d) ⊑ y → R (nf a) x ⊑ y
    restore refl p = p

Can : U → U → Set
Can v star = ⊤
Can v z = ⊥
Can v (R a b) = Can v a × Embed b v

private
  parse : Spine t → ∀ v a → a ↝ t [ v ] → Can v a
  parse s v star h = tt
  parse s v z h = never s v (prune h)
  parse s v (R a b) h = parse s v a (then-do (enter a b) h) , arg s a b v h

only : ∀ h v a → a ↝ value h v → Can v a
only h v a p = parse (trace h star start) v a (then-do p (cast (identical (special h v))))

-- One wrapper per requested subtree suffices for all its embeddings.
-- Replace every leaf, including the point, by the input variable.
cap : U → U
cap star = z
cap z = z
cap (R a b) = R (cap a) (cap b)

private
  reach : ∀ a v → v ↝ cap a [ v ]
  reach star v = cast same
  reach z v = cast same
  reach (R a b) v = then-do (reach a v) (enter _ _)

cover : ∀ a v → Embed a v → a ↝ cap a [ v ]
cover star v _ = forward _
cover z v e = atom v e
cover (R a b) v e with split a b v e
... | inl p = then-do p (reach (R a b) v)
... | inr (l , r) = map-R (cover a v l) (cover b v r)

-- Extra calls at constant index can be appended to any section.
append : U → Section → Section
append star h = h
append z h = h
append (R a b) h = then-do (append a h) (use neutral (cap b))

private
  step′ : ∀ a b h v → value (append (R a b) h) v ≈ R (value (append a h) v) (cap b [ v ])
  step′ a b h v = join (identical (special (append (R a b) h) v))
    (under (back (identical (special (append a h) v))) same)

larger : ∀ a h v → value h v ↝ value (append a h) v
larger star h v = cast same
larger z h v = cast same
larger (R a b) h v = then-do (larger a h v)
  (then-do (enter _ _) (cast (back (step′ a b h v))))

enough : ∀ a h v → Can v a → a ↝ value (append a h) v
enough star _ _ _ = forward _
enough z _ _ ()
enough (R a b) h v (l , r) = then-do (map-R (enough a h v l) (cover b v r))
  (cast (back (step′ a b h v)))

-- Every section has a bare call. Prefixing the point to the
-- argument is the least possible reply in the pruning order.
L : U → U
L = R star

private
  small : Ready x → ∀ v → L v ↝ read x [ v ]
  small (hit {pt} _) v = cast same
  small (hit {up a} _) v = map-R (forward _) (cast same)
  small (more {pt} b p) v = then-do (small p v) (forward _)
  small (more {up a} b p) v = then-do (small p v) (enter _ _)

least : ∀ h v → L v ↝ value h v
least h v = then-do (small (forced h) v) (cast (back (join (identical (special h v))
  (congruent (reduce (run h star)) v))))

separates : ¬ Embed v w → ∀ h k → (L v ↝ value h v) × ¬ (L v ↝ value k w)
separates {v} {w} n h k = least h v , λ e → reject (only k w (L v) e)
  where
  reject : ¬ Can w (L v)
  reject (_ , p) = n p

pair-test : ∀ h k → (L z ↝ value h z) × ¬ (L z ↝ value k (L z))
pair-test = separates negative
