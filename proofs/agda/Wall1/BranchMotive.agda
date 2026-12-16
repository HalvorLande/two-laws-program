{-# OPTIONS --safe --without-K #-}

-- Normalize one surviving dependent call at a live scrutinee.
-- A fresh bound variable and the old free z are different names.
module Wall1.BranchMotive where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LawV2.SelfContainmentGenerativity using (⊥; ¬_; ⊥-elim; _⊎_; inl; inr; trans; sym; cong)
open import Wall1.PointSyntax
import Wall1.SuffixSyntax as D
import Wall1.TerminalEvidence as E
import Wall1.OpenNormalization as O
import Wall1.DirectedEvidence as A

M = D.Motive ⊤
Out = D.Expr ⊤ ⊤
T = Tm ⊤

index : Bool → T
index false = pt
index true = v tt

at : Bool → M
at false = pt
at true = v (D.old tt)

slot : M
slot = v D.here

private variable
  b : M
  i j u : T

apart : pt ≈ v {⊤} tt → ⊥
apart p = Probe.distinct tt (flip p)

cut : rec i j ≈ pt → Σ (i ≈ pt) (λ _ → j ≈ pt)
cut {i} {j} e with out (nf i) (nf j) (sound e)
  where
  out : ∀ (a c : T) → step a c ≡ pt → Σ (a ≡ pt) (λ _ → c ≡ pt)
  out _ pt h = h , refl
  out _ (v _) ()
  out _ (rec _ _) ()
... | a , c = complete a , complete c

peel : rec i j ≈ v tt → Σ (i ≈ v tt) (λ _ → j ≈ pt)
peel {i} {j} e with out (nf i) (nf j) (sound e)
  where
  out : ∀ (a c : T) → step a c ≡ v tt → Σ (a ≡ v tt) (λ _ → c ≡ pt)
  out _ pt h = h , refl
  out _ (v _) ()
  out _ (rec _ _) ()
... | a , c = complete a , complete c

-- If all images of variables are live, the point has no other preimages.
empty : (b : M) → ¬ (u ≈ pt) → (b D.[ u ]) ≈ pt → b ≈ pt
empty pt live e = same
empty (v D.here) live e = ⊥-elim (live e)
empty (v (D.old _)) live e = ⊥-elim (Probe.distinct tt e)
empty (rec a c) live e with cut e
... | h , k = chain (both (empty a live h) (empty c live k)) (beta _)

-- To return the variable either the motive selects its free occurrence,
-- or it selects the formal binder and the scrutinee must be the variable.
which : (b : M) → ¬ (u ≈ pt) → (b D.[ u ]) ≈ v tt →
  (b ≈ at true) ⊎ Σ (b ≈ slot) (λ _ → u ≈ v tt)
which pt live e = ⊥-elim (apart e)
which (v D.here) live e = inr (same , e)
which (v (D.old _)) live e = inl same
which (rec a c) live e with peel e
... | h , k with which a live h
...   | inl p = inl (chain (both p (empty c live k)) (beta _))
...   | inr (p , q) = inr (chain (both p (empty c live k)) (beta _) , q)

stay : ∀ s (b : M) → ¬ (u ≈ pt) → b D.[ pt ] ≈ index s →
  b D.[ u ] ≈ index s → b ≈ at s
stay false b h _ e = empty b h e
stay true b h p e with which b h e
... | inl a = a
... | inr (a , _) = ⊥-elim (apart (chain (flip (along (D.eval pt) a)) p))

moves : (b : M) → b D.[ pt ] ≈ pt → b D.[ u ] ≈ v tt →
        Σ (b ≈ slot) (λ _ → u ≈ v tt)
moves {u = u} b p e with which b live e
  where
  live : ¬ (u ≈ pt)
  live q = apart (chain (flip p) (chain (flip (respect eq b)) e))
    where
    eq : ∀ i → D.eval u i ≈ D.eval pt i
    eq D.here = q
    eq (D.old _) = same
... | inl a = ⊥-elim (apart (chain (flip p) (along (D.eval pt) a)))
... | inr r = r

-- Obtain exactly the motive compiled by TerminalEvidence, without
-- exposing its private implementation. Both endpoints are checked.
label : O.Body 0 → M
label A = get (fst (E.build (A.use A O.star)))
  where
  get : Out → M
  get (D.arg _) = pt
  get (D.call b _ _) = b

indexed : ∀ A t → (label A D.[ E.index t ]) ≡ E.index (A.at A t)
indexed O.first t = refl
indexed O.second t = refl
indexed O.point t = refl
indexed O.neutral t = refl
indexed (O.rec a b) t rewrite indexed a t | indexed b t = refl
