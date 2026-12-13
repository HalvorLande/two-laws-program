{-# OPTIONS --safe --without-K #-}

module Wall1.ChoiceSyntax where

-- The only object terms here are those of PointSyntax. Program, Side
-- and the factors through a surviving record live in the metatheory.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using ([]; _∷_)
open import LawV2.SelfContainmentGenerativity using (⊥)
open import LawV2.GenericSubstitutionNaturality as K using (cong; cong₂; sym; trans)
open import Wall1.PointSyntax as P
  using (Tm; v; pt; rec; plug; _≈_; same; flip; chain; beta; along; nf;
         normalize; sound; complete)
open import Wall1.SuffixSyntax using (More; here; old; wk; drop; lift; eval; _[_])

private
  variable X Y Z : Set
  from : ∀ {s t : Tm X} → s ≡ t → s ≈ t
  from refl = same

-- The earlier message may retain a term modulo the old computation
-- laws, or select the later argument without retaining such a term.
data Program (X : Set) : Set where
  hold : Tm X → Program X
  ask : Program X

change : (X → Tm Y) → Program X → Program Y
change σ (hold a) = hold (plug σ a)
change σ ask = ask

run : Program X → Tm X → Tm X
run (hold a) z = a
run ask z = z

fresh : Program X → Tm (More X)
fresh (hold a) = wk a
fresh ask = v here

specialize : (p : Program X) (z : Tm X) → (fresh p [ z ]) ≡ run p z
specialize (hold a) z = drop a z
specialize ask z = refl

replay : (σ : X → Tm Y) (p : Program X) (z : Tm X) →
         plug σ (run p z) ≡ run (change σ p) (plug σ z)
replay σ (hold a) z = refl
replay σ ask z = refl

private
  lifted : (σ : X → Tm Y) (a : Tm X) → plug (lift σ) (wk a) ≡ wk (plug σ a)
  lifted σ (v x) = refl
  lifted σ pt = refl
  lifted σ (rec b z) = cong₂ rec (lifted σ b) (lifted σ z)

reopen : (σ : X → Tm Y) (p : Program X) →
         plug (lift σ) (fresh p) ≡ fresh (change σ p)
reopen σ (hold a) = lifted σ a
reopen σ ask = refl

-- A branch test on any direct open term. Follow the base of each rec.
-- It tells which projection was promised ONLY for a correct answer.
data Side : Set where
  prior later : Side

side : Program X → Side
side (hold _) = prior
side ask = later

branch : Tm (More X) → Side
branch (v here) = later
branch (v (old x)) = prior
branch pt = prior
branch (rec b z) = branch b

weakened : (a : Tm X) → branch (wk a) ≡ prior
weakened (v x) = refl
weakened pt = refl
weakened (rec b z) = weakened b

stable : (σ : X → Tm Y) (t : Tm (More X)) → branch (plug (lift σ) t) ≡ branch t
stable σ (v here) = refl
stable σ (v (old x)) = weakened (σ x)
stable σ pt = refl
stable σ (rec b z) = stable σ b

invariant : ∀ {s t : Tm (More X)} → s ≈ t → branch s ≡ branch t
invariant same = refl
invariant (flip p) = sym (invariant p)
invariant (chain p q) = trans (invariant p) (invariant q)
invariant (P.both p q) = invariant p
invariant (beta b) = refl

selects : (p : Program X) → branch (fresh p) ≡ side p
selects (hold a) = weakened a
selects ask = refl

-- Read a canonical key from the answer in the one-variable extension.
-- At a constant output, substituting the point recovers the old term.
key : Program X → Program X
key (hold a) = hold (nf a)
key ask = ask

pick : Side → Tm X → Program X
pick prior a = hold a
pick later a = ask

read : Tm (More X) → Program X
read t = pick (branch t) (nf (t [ pt ]))

respects : ∀ {s t : Tm (More X)} → s ≈ t → read s ≡ read t
respects p = cong₂ pick (invariant p) (sound (along (eval pt) p))

decodes : (p : Program X) → read (fresh p) ≡ key p
decodes (hold a) rewrite weakened a | drop a pt = refl
decodes ask = refl

-- A correct answer on this single fresh query forces recoverability
-- of the entire key. No naturality, uniqueness or definability of the
-- protocol's encoder or decoder is assumed. M includes any information
-- available at the receiver, including an accessible program key.
module Archive {X M : Set} (save : Program X → M)
               (respond : M → Tm (More X))
               (correct : ∀ p → respond (save p) ≈ fresh p) where
  extract : M → Program X
  extract m = read (respond m)

  exact : ∀ p → extract (save p) ≡ key p
  exact p = trans (respects (correct p)) (decodes p)

  collision : ∀ p q → save p ≡ save q → key p ≡ key q
  collision p q e = trans (sym (exact p)) (trans (cong extract e) (exact q))

  separated : ∀ a → save (hold a) ≡ save ask → ⊥
  separated a eq with collision (hold a) ask eq
  ... | ()

-- Equality on a fresh open query is exactly equality of the old
-- canonical keys. It is also equality on all future specializations.
fresh-key : ∀ (p q : Program X) → fresh p ≈ fresh q → key p ≡ key q
fresh-key p q eq = trans (sym (decodes p)) (trans (respects eq) (decodes q))

clean : (p : Program X) → fresh p ≈ fresh (key p)
clean (hold a) = along (λ x → v (old x)) (normalize a)
clean ask = same

key-fresh : (p q : Program X) → key p ≡ key q → fresh p ≈ fresh q
key-fresh p q eq = chain (clean p) (chain (from (cong fresh eq)) (flip (clean q)))

All : Program X → Program X → Set₁
All {X} p q = ∀ {Y : Set} (σ : X → Tm Y) (z : Tm Y) →
              run (change σ p) z ≈ run (change σ q) z

every : (p q : Program X) → fresh p ≈ fresh q → All p q
every p q eq σ z = chain (from (sym (specialize (change σ p) z))) (chain
  (along (eval z) (chain (from (sym (reopen σ p))) (chain (along (lift σ) eq)
    (from (reopen σ q))))) (from (specialize (change σ q) z)))

one : (p q : Program X) → All p q → fresh p ≈ fresh q
one p q ok = chain (from (at p)) (chain (ok (λ x → v (old x)) (v here))
                         (from (sym (at q))))
  where
  at : (r : Program _) → fresh r ≡ run (change (λ x → v (old x)) r) (v here)
  at (hold a) = refl
  at ask = refl

-- Saving the canonical key and running its image suffices for all
-- requests. Normalize again after reindexing, since new beta-redexes
-- can appear under substitution.
suffices : (p : Program X) → All p (key p)
suffices p = every p (key p) (clean p)

coherent : (σ : X → Tm Y) (p : Program X) →
           key (change σ (key p)) ≡ key (change σ p)
coherent σ (hold a) = cong hold (sym (sound (along σ (normalize a))))
coherent σ ask = refl

-- If a is still available, the *only additional* distinction for a
-- fresh query is the branch. With a supplied, a two-case external
-- selector suffices and is a retract of every adequate record.
module Fixed {X : Set} (a : Tm X) where
  plan : Side → Program X
  plan s = pick s a

  choose : ∀ s → branch (fresh (plan s)) ≡ s
  choose prior = weakened a
  choose later = refl

  module Retain {M : Set} (save : Side → M) (respond : M → Tm (More X))
                (ok : ∀ s → respond (save s) ≈ fresh (plan s)) where
    recover : M → Side
    recover m = branch (respond m)

    exact : ∀ s → recover (save s) ≡ s
    exact s = trans (invariant (ok s)) (choose s)

    needed : save prior ≡ save later → ⊥
    needed e with trans (sym (exact prior)) (trans (cong recover e) (exact later))
    ... | ()

  -- Losing the branch is harmless on a restricted request class iff
  -- every admissible late argument is equal to the old payload there.
  module Restricted (Q : Set) (Y : Q → Set) (σ : ∀ i → X → Tm (Y i))
                    (z : ∀ i → Tm (Y i)) where
    Blind : (∀ i → Tm (Y i)) → Set
    Blind f = ∀ i s → f i ≈ run (change (σ i) (plan s)) (z i)

    forced : ∀ f → Blind f → ∀ i → plug (σ i) a ≈ z i
    forced f h i = chain (flip (h i prior)) (h i later)

    enough : (∀ i → plug (σ i) a ≈ z i) → Blind z
    enough h i prior = flip (h i)
    enough h i later = same

  closed : (σ : X → Tm ⊥) (z : Tm ⊥) → plug σ a ≈ z
  closed σ z = chain (P.Probe.closed (plug σ a)) (flip (P.Probe.closed z))

-- No old term can implement the external selector. This is stronger
-- than an argument from cardinality or closed inputs. Permit different
-- old parameter contexts, arbitrary tuples of old terms and any common
-- evaluator in the grammar. Its result leaf is fixed before plugging
-- those tuples. Shared old parameters can be included among the slots.
module Internal {W : Set} (e : Tm (More W)) where
  impossible : (σ : W → Tm X) (τ : W → Tm Y) (a : Tm X) →
               plug (lift σ) e ≈ wk a → plug (lift τ) e ≈ v here → ⊥
  impossible σ τ a c d with trans (sym (weakened a))
    (trans (sym (invariant c)) (trans (stable σ e)
      (trans (sym (stable τ e)) (invariant d))))
  ... | ()

-- A concrete common client: choose the seed for the same registered
-- Unit response, keeping the motive fixed. The applied beta alone
-- recovers the semantic answer. Substitution also keeps the actual
-- raw production filler and its equation linked to the chosen seed.
point : Program X → Tm X → Tm X
point p z = rec (run p z) pt

computes : (p : Program X) (z : Tm X) → point p z ≈ run p z
computes p z = beta (run p z)

reflected : (p q : Program X) (z : Tm X) → point p z ≈ point q z → run p z ≈ run q z
reflected p q z eq = chain (flip (computes p z)) (chain eq (computes q z))

module Raw (head : Nat) where
  module B = P.Backend head
  module S = B.Rule

  packet : Program X → Tm X → K.Discharge X
  packet p z = S.linked B.motive (B.send (run p z))

  linked : (σ : X → Tm Y) (p : Program X) (z : Tm X) →
           K.reindex-discharge (λ x → B.send (σ x)) (packet p z) ≡
           packet (change σ p) (plug σ z)
  linked σ p z = trans (S.remains-linked (λ x → B.send (σ x)) B.motive
    (B.send (run p z))) (cong (S.linked B.motive)
      (trans (B.natural σ (run p z)) (cong B.send (replay σ p z))))

  extract : K.Discharge X → K.KTm X
  extract (K.discharge-data _ []) = K.k-unit
  extract (K.discharge-data _ (e ∷ _)) = K.EqContract.rhs e

  identifies : (p q : Program X) (z : Tm X) →
               packet p z ≡ packet q z → run p z ≡ run q z
  identifies p q z eq = B.injective (run p z) (run q z) (cong extract eq)

  -- A choice to preserve the literal packet rather than the beta
  -- behavior changes the minimal record. One redundant redex suffices.
  equal-behavior : All {X} (hold (rec pt pt)) (hold pt)
  equal-behavior σ z = beta pt

  unequal-records : (z : Tm X) →
                    packet (hold (rec pt pt)) z ≡ packet (hold pt) z → ⊥
  unequal-records z e with identifies (hold (rec pt pt)) (hold pt) z e
  ... | ()

  -- Keep the choice fixed BEFORE the further argument. The packet
  -- instantiated at the fresh variable identifies the original
  -- spelling among the two families of templates.
  template : Program X → K.Discharge (More X)
  template p = S.linked B.motive (B.send (fresh p))

  at-template : (p : Program X) (z : Tm X) →
    K.reindex-discharge (λ x → B.send (eval z x)) (template p) ≡ packet p z
  at-template p z = trans (S.remains-linked (λ x → B.send (eval z x)) B.motive
    (B.send (fresh p))) (cong (S.linked B.motive)
      (trans (B.natural (eval z) (fresh p)) (cong B.send (specialize p z))))

  private
    raw : Tm (More X) → Program X
    raw t = pick (branch t) (t [ pt ])

    correct : (p : Program X) → raw (fresh p) ≡ p
    correct (hold a) rewrite weakened a | drop a pt = refl
    correct ask = refl

  faithful : (p q : Program X) → template p ≡ template q → p ≡ q
  faithful p q e = trans (sym (correct p)) (trans
    (cong raw (B.injective (fresh p) (fresh q) (cong extract e))) (correct q))
