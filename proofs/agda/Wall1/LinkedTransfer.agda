{-# OPTIONS --safe --without-K #-}

-- An arbitrary nonpoint change of the single variable reflects even
-- the DIRECTION of direct evidence transfer, and hence also conversion.
module Wall1.LinkedTransfer where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (inl; inr; ¬_; ⊥; ⊥-elim; _≤_; _<_; ≤-refl; ≤-trans; s≤s; cong; sym; trans)
open import Wall1.OpenNormalization
open import Wall1.TerminalRecovery using (U; _[_]; split)
open import Wall1.UnitFactors
open import Wall1.DirectedEvidence hiding (through)
import Wall1.ReverseOrder as O
import Wall1.SmallEvidence as E

private
  variable
    k i j : Nat
    a b c d : U
    p q v : Live

-- A path to an occurrence of the variable, with at most k right
-- turns. A surviving variable in a pruning has a path at the same
-- budget in the larger tree. Skipping into the base costs nothing.
data Path : U → Nat → Set where
  end : Path z k
  base : Path a k → Path (R a b) k
  arg : Path b k → Path (R a b) (suc k)

private
  find : ∀ v → Σ Nat (Path (raw v))
  find eye = 0 , end
  find (pad v) with find v
  ... | k , h = suc k , arg h
  find (fork _ v) with find v
  ... | k , h = suc k , arg h

  widen : Path a k → Path a (suc k)
  widen end = end
  widen (base h) = base (widen h)
  widen (arg h) = arg (widen h)

  lift : a ⊑ b → Path a k → Path b k
  lift mark h = h
  lift (skip e) h = base (lift e h)
  lift (keep l r) (base h) = base (lift l h)
  lift (keep l r) (arg h) = arg (lift r h)

  peel : ∀ b v → Path (raw (b ∙ v)) k → Path (raw v) k
  peel eye v h = h
  peel (pad b) v (base ())
  peel (pad b) v (arg h) = widen (peel b v h)
  peel (fork a b) v (base h) = peel a v h
  peel (fork a b) v (arg h) = widen (peel b v h)

  -- If the original variable does not fit in q, every path spends
  -- at least one right edge before it reaches a substituted copy.
  spend : ∀ q v → ¬ (z ⊑ raw q) → ∀ k → Path (raw (q ∙ v)) k →
          Σ Nat λ i → Σ (suc i ≡ k) λ _ → Path (raw v) i
  spend eye _ no _ _ = ⊥-elim (no mark)
  spend (pad b) v _ _ (base ())
  spend (pad b) v _ (suc k) (arg h) = k , refl , peel b v h
  spend (fork a b) v no k (base h) = spend a v (λ p → no (skip p)) k h
  spend (fork a b) v _ (suc k) (arg h) = k , refl , peel b v h

  leaf : ∀ v q → raw v ⊑ raw (q ∙ v) → z ⊑ raw q
  leaf v q h with cmp q
    where
    cmp : ∀ a → Dec (z ⊑ raw a)
    cmp eye = inl mark
    cmp (pad a) = inr (λ { (skip ()) })
    cmp (fork a b) with cmp a
    ... | inl e = inl (skip e)
    ... | inr no = inr (λ { (skip e) → no e })
  ... | inl e = e
  ... | inr no with find v
  ...   | n , p = ⊥-elim (descend n p)
    where
    descend : ∀ k → ¬ Path (raw v) k
    descend zero e with spend q v no zero (lift h e)
    ... | _ , () , _
    descend (suc k) e with spend q v no (suc k) (lift h e)
    ... | .k , refl , f = descend k f

  not-smaller : ∀ a v → size (raw v) ≤ size (raw (a ∙ v))
  not-smaller eye v = ≤-refl
  not-smaller (pad a) v = ≤-trans (not-smaller a v) O.inc
  not-smaller (fork a b) v =
    ≤-trans (not-smaller b v) (≤-trans (O.pad (size (raw (a ∙ v))) (size (raw (b ∙ v)))) O.inc)

  upper : a ⊑ b → size a ≤ size b
  upper e with growth e
  ... | equal = ≤-refl
  ... | strict l = ≤-trans O.inc l

  large : ∀ a b v → ¬ (R a (raw (b ∙ v)) ⊑ raw v)
  large a b v h = O.absurd (≤-trans (s≤s (≤-trans (not-smaller b v)
    (O.pad (size a) (size (raw (b ∙ v)))))) (upper h))

-- A strict comparison cannot be introduced by simultaneous reindexing.
recover-live : ∀ p q v → raw (p ∙ v) ⊑ raw (q ∙ v) → raw p ⊑ raw q
recover-live eye q v h = leaf v q h
recover-live (pad b) eye v h = ⊥-elim (large star b v h)
recover-live (fork a b) eye v h = ⊥-elim (large _ b v h)
recover-live (pad b) (pad d) v (skip ())
recover-live (pad b) (pad d) v (keep _ r) = keep bottom (recover-live b d v r)
recover-live (fork a b) (pad d) v (skip ())
recover-live (fork a b) (pad d) v (keep l _) = ⊥-elim (impossible _ l)
  where
  impossible : ∀ p → ¬ (raw p ⊑ star)
  impossible eye ()
  impossible (pad p) ()
  impossible (fork p q) ()
recover-live (pad b) (fork c d) v (skip k) = skip (recover-live (pad b) c v k)
recover-live (pad b) (fork c d) v (keep _ r) = keep bottom (recover-live b d v r)
recover-live (fork a b) (fork c d) v (skip k) = skip (recover-live (fork a b) c v k)
recover-live (fork a b) (fork c d) v (keep l r) =
  keep (recover-live a c v l) (recover-live b d v r)

canonical-nf : ∀ a → nf (raw a) ≡ raw a
canonical-nf eye = refl
canonical-nf (pad a) rewrite canonical-nf a = norm star a
  where
  norm : ∀ p v → contract p (raw v) ≡ R p (raw v)
  norm p eye = refl
  norm p (pad _) = refl
  norm p (fork _ _) = refl
canonical-nf (fork a b) rewrite canonical-nf a | canonical-nf b = norm _ b
  where
  norm : ∀ p v → contract p (raw v) ≡ R p (raw v)
  norm p eye = refl
  norm p (pad _) = refl
  norm p (fork _ _) = refl

pruned : ∀ p q → raw p ↝ raw q → raw p ⊑ raw q
pruned p q h = reduce-order (canonical-nf p) (canonical-nf q) (prune h)
  where
  reduce-order : ∀ {a b c d : U} → a ≡ b → c ≡ d → a ⊑ c → b ⊑ d
  reduce-order refl refl h = h

private
  after : ∀ p q v → read (p · up v) ↝ read (q · up v) → read p ↝ read q
  after pt _ _ _ = forward _
  after (up p) pt v h = ⊥-elim (active (p ∙ v) (cycle h (forward _)))
  after (up p) (up q) v h = compile (recover-live p q v
    (pruned (p ∙ v) (q ∙ v) h))

recover : ∀ a b v → ¬ (v ≈ star) → a [ v ] ↝ b [ v ] → a ↝ b
recover a b v live h with form v in e
... | pt = ⊥-elim (live (reflect e))
... | up t = then-do (cast (reduce a)) (then-do (after (form a) (form b) t
  (then-do (cast (back (lift′ a))) (then-do h (cast (lift′ b))))) (cast (back (reduce b))))
  where
  lift′ : ∀ p → p [ v ] ≈ read (form p · up t)
  lift′ p = join (reduce (p [ v ])) (identical (cong read
    (trans (action p v) (cong (form p ·_) e))))

-- Same test, starting and ending with a raw small-calculus existence
-- judgment. The derived proof need not be the one submitted earlier.
reflects-delivery : ∀ a b v → ¬ (v ≈ star) → E.Delivers (a [ v ]) (b [ v ]) → E.Delivers a b
reflects-delivery a b v live e = E.build (recover a b v live (E.read {a [ v ]} {b [ v ]} e))

preserves-delivery : ∀ a b v → E.Delivers a b → E.Delivers (a [ v ]) (b [ v ])
preserves-delivery a b v e = E.build (reindex (images v (λ ())) (E.read {a} {b} e))
