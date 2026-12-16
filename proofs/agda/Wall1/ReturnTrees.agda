{-# OPTIONS --safe --without-K #-}

-- A generic single-variable query. A reader may use every rule of Der,
-- including cuts through arbitrary dependent signatures. With several
-- variables use the diagonal query here and ReturnSections for the
-- corresponding statement about all assignments.
module Wall1.ReturnTrees where

open import Wall1.ReturnSyntax
open import Wall1.ReturnModel
open import Wall1.ReturnBoundary hiding (first)
open import Wall1.PointSyntax using (Tm; v; pt; rec)
open import Agda.Builtin.Sigma using (Σ) renaming (_,_ to pack)

Tree = Tm ⊤
z : Tree
z = v tt

node : Expr → Expr → Expr
node = elim unit-type

draw : Tree → Expr
draw (v _) = x
draw pt = point
draw (rec a b) = node (draw a) (draw b)

first : Tree → Bool
first (v _) = true
first pt = false
first (rec a b) = first a

live : Tree → Bool
live (v _) = true
live pt = false
live (rec a b) = step basic (live a) (live b)

Goal : Policy → Tree → Set
Goal p t = Σ Expr (λ e → Der p (on (draw t)) nil e (P point))

typed : ∀ {p u Δ} t → Der p (on u) Δ (draw t) unit-type
typed (v _) = index
typed pt = intro
typed (rec a b) = use unit (typed a) (typed b)

frozen : ∀ δ t → plug δ (draw t) ≡ draw t
frozen δ (v _) = refl
frozen δ pt = refl
frozen δ (rec a b) rewrite frozen δ a | frozen δ b = refl

-- First threshold. Exactly the trees with no variable occurrence
-- permit return in the original calculus, even with arbitrary cuts.
denote : ∀ t → Eval.val basic bad base (draw t) ≡ live t
denote (v _) = refl
denote pt = refl
denote (rec a b) rewrite denote a | denote b = refl

necessary : ∀ t → Goal basic t → live t ≡ false
necessary t (pack e d) with live t | denote t
... | false | _ = refl
... | true | h = impossible (Test.blocks basic {draw t} {point}
  (subst (El basic) (sym h) tt) (λ ()) d)
  where
  impossible : ⊥ → true ≡ false
  impossible ()

-- The opposite one-sided policy adds no new tree-to-point answers.
denote-to : ∀ t → Eval.val toSeed bad base (draw t) ≡ live t
denote-to (v _) = refl
denote-to pt = refl
denote-to (rec a b) rewrite denote-to a | denote-to b with live b
... | false = refl
... | true = refl

necessary-to : ∀ t → Goal toSeed t → live t ≡ false
necessary-to t (pack e d) with live t | denote-to t
... | false | _ = refl
... | true | h = impossible (Test.blocks toSeed {draw t} {point}
  (subst (El toSeed) (sym h) tt) (λ ()) d)
  where
  impossible : ⊥ → true ≡ false
  impossible ()

closed : ∀ t → live t ≡ false → draw t ≈ point
closed (v _) ()
closed pt h = same
closed (rec a b) h with live b | closed b
... | false | k = chain (argument (k refl))
                       (chain compute (closed a h))
... | true | _ = impossible h
  where
  impossible : true ≡ false → draw (rec a b) ≈ point
  impossible ()

given : ∀ {p} t → Der p (on (draw t)) nil m (P (draw t))
given {p} t = subst (λ a → Der p (on (draw t)) nil m (P a))
                     (frozen pad t) (call last done)

ground : ∀ {p} t → live t ≡ false → Goal p t
ground t h = pack m (conv (given t) (through (P (local 0)) (closed t h)))

-- From recovers a constant section. Use it once along each left edge.
descend : ∀ {u q} t → first t ≡ false →
          Der fromSeed (on u) nil q (P (draw t)) → Der fromSeed (on u) nil q (P point)
descend (v _) () d
descend pt h d = d
descend {u} {q} (rec a b) h d = descend a h (down d)
  where
  down : Der fromSeed (on u) nil q (P (node (draw a) (draw b))) →
         Der fromSeed (on u) nil q (P (draw a))
  down with from {A = unit-type} {f = draw a} {t = draw b} {q}
                 (P (local 0)) outward (typed {u = u} a) (typed b)
  ... | k rewrite frozen (push point local) a | frozen (push (draw b) local) a = k

point-seed : ∀ t → first t ≡ false → Goal fromSeed t
point-seed t h = pack m (descend t h (given t))

-- Move up one edge by using the dependent motive z ↦ P(R(a,z)).
climb : ∀ {p} t → first t ≡ true →
        Σ Expr (λ e → Der p Γ nil e (P (draw t)))
climb (v _) h = pack m evidence
climb pt ()
climb {p} (rec a b) h with climb {p} a h
... | pack e d = pack (elim A e (draw b)) (move d)
  where
  A = P (node (draw a) (local 0))
  well : Der p Γ (nil ▹ unit-type) A (sort 0)
  well = call (old (old last)) (more (use unit (typed a) (var here)) done)
  move : Der p Γ nil e (P (draw a)) → Der p Γ nil (elim A e (draw b)) (P (draw (rec a b)))
  move w with use {b = e} {t = draw b} well | typed {p} {x} {nil} b
  ... | k | t rewrite frozen (push point local) a | frozen (push (draw b) local) a =
    k (conv w (through (P (local 0)) (back compute))) t

-- Reindex the opaque family, argument and evidence simultaneously.
assign : Expr → Expr → Images
assign arg datum 0 = P (local 0)
assign arg datum 1 = arg
assign arg datum (suc (suc _)) = datum

fixed : ∀ datum t → act (assign x datum) (draw t) ≡ draw t
fixed datum (v _) = refl
fixed datum pt = refl
fixed datum (rec a b) rewrite fixed datum a | fixed datum b = refl

-- The only argument of P is a real parameter of the image. Its
-- lambda in the backend is not an object-level grant in this syntax.
mapping : ∀ {p u t arg datum} →
  Der p (on u) nil arg unit-type →
  Der p (on u) nil datum (P (act (assign arg datum) t)) →
  MapTo p (on u) (on t) (assign arg datum)
mapping w d = bodies λ where
  last → d
  (old last) → w
  (old (old last)) → motive
  (old (old (old ())))

-- No preservation of the evidence term is assumed for the added answer.
force : ∀ {p} t → first t ≡ true → Goal p t → Goal p z
force {p} t eq (pack e d) with climb {p} t eq
... | pack u w = pack (act (assign x u) e)
  (cut d (mapping {t = draw t} {arg = x} {datum = u} index
    (subst (λ a → Der p Γ nil u (P a)) (sym (fixed u t)) w)) refl)

supply : ∀ {p} t → Goal p z → Goal p t
supply t (pack e d) = pack (act (assign (draw t) m) e)
  (cut d (mapping {t = x} {arg = draw t} {datum = m} (typed t)
    (call last done)) refl)

all-paired : ∀ t → Goal paired t
all-paired t = supply t (pack m pair-works)

all-direct : ∀ t → Goal direct t
all-direct t = supply t (pack m direct-works)

-- Second threshold. The intermediate policy already answers every
-- point-seeded tree at once. It cannot answer a variable-seeded one.
only-point : ∀ t → Goal fromSeed t → first t ≡ false
only-point t g with first t | force t
... | false | _ = refl
... | true | k with k refl g
...   | pack e h = impossible (from-alone h)
  where
  impossible : ⊥ → true ≡ false
  impossible ()
