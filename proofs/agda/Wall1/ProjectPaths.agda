{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectPaths where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.FunIndexBackend using (C; d; F; C-map)
import Wall1.ConsumerSyntax as K
open K using (use; Empty)

open import Wall1.ProjectStep
open import Wall1.CompositionSyntax using (up; here)
import Wall1.CompositionSyntax as D
import Wall1.SpecializeDiamond as S

private variable
  V W : Set
  a b c x y t u : KTm V

open import Wall1.ProjectOld
import Wall1.TransportJoin as J
import Wall1.ProjectSub as Subst
import Wall1.ProjectLocal as L
import Wall1.ProjectTyped as T
import Wall1.ProjectKlop as Bad

-- A path alternates valleys (Join) with peaks at their shared ends.
-- Exactly the latter terms require a certificate.
Peak : KTm V → Set
Peak {V} t = ∀ {a b : KTm V} → Steps t a → Steps t b → Join a b

Splice : KTm V → Set
Splice {V} t = ∀ {a b : KTm V} → Join a t → Join t b → Join a b

sufficient : Peak t → Splice t
sufficient h (join _ p q) (join _ l r) with h q l
... | join z m n = join z (append p m) (append r n)

necessary : Splice t → Peak t
necessary h p q = h (back (forward p)) (forward q)

data Path {V : Set} (a : KTm V) : KTm V → Set where
  valley : ∀ {b} → Join a b → Path a b
  via : ∀ {t b} → Join a t → Peak t → Path t b → Path a b

flatten : Path a b → Join a b
flatten (valley j) = j
flatten (via j h d) = sufficient h j (flatten d)

-- The greatest possible *uniform* class of intermediate peaks
-- for conversion by joining. Individual forks may need much less.
admissible : (P : KTm V → Set) →
  (∀ {a t b} → Join a t → P t → Join t b → Join a b) →
  ∀ {t} → P t → Peak t
admissible P h p = necessary (λ l r → h l p r)

original : Old t → Peak t
original h p q = extend (J.church-rosser (sequence p h) (sequence q h))

normalizing : SN t → Peak t
normalizing h p q = L.confluent h p q

typed : ∀ {Γ A} → T.Der Γ t A → Peak t
typed d = normalizing (T.terminating d)

fails : Splice (Bad.F (Bad.X {Empty})) → Empty
fails h with necessary h Bad.first Bad.second
... | join _ p q = Bad.apart p q

-- Eliminate the peaks before substituting: newly created matches or
-- loss of termination in a substitution do not affect the diagram.
later : (σ : Sub V W) {a b : KTm V} → Path a b →
        Join (subst σ a) (subst σ b)
later σ h with flatten h
... | join _ p q = join _ (Subst.along σ p) (Subst.along σ q)

conservative : Old a → Old b → Path a b → a J.≈ b
conservative h k e = reflect h k (flatten e)

complete : a J.≈ b → Path a b
complete = valley ∘ extend

conservative-after : (σ : Sub V W) {a b : KTm V} →
  Old (subst σ a) → Old (subst σ b) → Path a b → subst σ a J.≈ subst σ b
conservative-after σ h k p = reflect h k (later σ p)
