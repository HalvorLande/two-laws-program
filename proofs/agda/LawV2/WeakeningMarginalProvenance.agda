{-# OPTIONS --safe --without-K #-}

module LawV2.WeakeningMarginalProvenance where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

open import LawV2.SelfContainmentGenerativity
  using
    ( ⊥; ⊥-elim; ¬_; ⊤; tt
    ; _⊎_; inl; inr
    ; _×_; _,_
    ; sym; trans; cong; subst
    ; _≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans
    ; Fin; fzero; fsuc; fin-zero-elim; fzero≠fsuc; fsuc-inj
    ; Injective; Iso; iso; iso-to-inj; iso-from-inj
    ; fin-inj-le; strict-enlargement-fin
    ; CapabilityRole
    ; role-formation; role-abstraction; role-aggregation
    ; role-transport; role-comparison; role-compiler
    ; role-discharge-transformer
    ; MarginalCount; marginal-count
    ; CertifiedPhaseJG
    )
open _×_ public
import LawV2.IndexedInterfaceClassifier as IIC
import LawV2.CapabilityCarrierAndQuotient as CCQ

------------------------------------------------------------------------
-- Scope and authority (JG4 + JG5 + JG6 + JG7)
------------------------------------------------------------------------
--
-- This module mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. JG4 (Injective Weakening & Predecessor Conservativity):
--      Constructs `wk-gcap : QBefore → QAfter` over the JG3 quotient,
--      proves injectivity (`jg4-wk-injective`), exact equation-provenance
--      preservation (`jg4-wk-preserves-eq-provenance`), and predecessor
--      conservativity (`nBefore ≤ nAfter`);
--   2. JG5 (Exact Marginal Extraction & Partition Identity):
--      Constructs the explicit disjoint-union bijection
--      `Fin nBefore ⊎ Fin gamma ↔ Fin nAfter` and proves the exact
--      partition cardinality law `nBefore + gamma ≡ nAfter`;
--   3. JG6 (Strict Enlargement & `CertifiedPhaseJG` Instantiation):
--      Proves the biconditional `(nBefore < nAfter) ↔ (1 ≤ gamma)` and
--      directly constructs a `LawV2.SelfContainmentGenerativity.CertifiedPhaseJG`
--      instance from JG3–JG6 data;
--   4. JG7 (Independent Capability Provenance Injection & Anti-Minting
--      Bound, Prop. A.22):
--      Proves `gamma ≤ 7 * kappa + genReq` from any injective provenance
--      assignment `Fin gamma ↪ (Fin kappa × CapabilityRole) ⊎ Fin genReq`,
--      together with the zero-source sterility corollary.
--
-- Target-blind and strictly isolated from the semantic novelty (nu)
-- register.

------------------------------------------------------------------------
-- 1. Arithmetic, order, and finite-cardinality bijections
------------------------------------------------------------------------

+-zero-right : (n : Nat) → n + zero ≡ n
+-zero-right zero    = refl
+-zero-right (suc n) = cong suc (+-zero-right n)

+-suc-right : (m n : Nat) → m + suc n ≡ suc (m + n)
+-suc-right zero    _ = refl
+-suc-right (suc m) n = cong suc (+-suc-right m n)

+-comm : (m n : Nat) → m + n ≡ n + m
+-comm zero    n = sym (+-zero-right n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc-right n m))

+-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+-assoc zero    _ _ = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

*-zero-right : (n : Nat) → n * zero ≡ zero
*-zero-right zero    = refl
*-zero-right (suc n) = *-zero-right n

*-suc-right : (m n : Nat) → m * suc n ≡ m + m * n
*-suc-right zero    _ = refl
*-suc-right (suc m) n =
  cong suc
    (trans (cong (n +_) (*-suc-right m n))
           (trans (sym (+-assoc n m (m * n)))
                  (trans (cong (_+ m * n) (+-comm n m))
                         (+-assoc m n (m * n)))))

*-comm : (m n : Nat) → m * n ≡ n * m
*-comm zero    n = sym (*-zero-right n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc-right n m))

≤-antisym : {m n : Nat} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n       z≤n       = refl
≤-antisym (s≤s m≤n) (s≤s n≤m) = cong suc (≤-antisym m≤n n≤m)

¬suc≤self : {n : Nat} → ¬ (suc n ≤ n)
¬suc≤self {zero}  ()
¬suc≤self {suc _} (s≤s p) = ¬suc≤self p

≤-add-right : (m k : Nat) → m ≤ m + k
≤-add-right zero    _ = z≤n
≤-add-right (suc m) k = s≤s (≤-add-right m k)

-- Iso combinators.
iso-sym : {A B : Set} → Iso A B → Iso B A
iso-sym e = iso (Iso.from e) (Iso.to e) (Iso.from-to e) (Iso.to-from e)

iso-compose : {A B C : Set} → Iso A B → Iso B C → Iso A C
iso-compose e₁ e₂ = iso
  (λ a → Iso.to e₂ (Iso.to e₁ a))
  (λ c → Iso.from e₁ (Iso.from e₂ c))
  (λ c → trans (cong (Iso.to e₂) (Iso.to-from e₁ (Iso.from e₂ c))) (Iso.to-from e₂ c))
  (λ a → trans (cong (Iso.from e₁) (Iso.from-to e₂ (Iso.to e₁ a))) (Iso.from-to e₁ a))

iso-sum : {A B C D : Set} → Iso A C → Iso B D → Iso (A ⊎ B) (C ⊎ D)
iso-sum e₁ e₂ = iso to-fn from-fn to-from-fn from-to-fn
  where
    to-fn : _ → _
    to-fn (inl a) = inl (Iso.to e₁ a)
    to-fn (inr b) = inr (Iso.to e₂ b)

    from-fn : _ → _
    from-fn (inl c) = inl (Iso.from e₁ c)
    from-fn (inr d) = inr (Iso.from e₂ d)

    to-from-fn : ∀ x → to-fn (from-fn x) ≡ x
    to-from-fn (inl c) = cong inl (Iso.to-from e₁ c)
    to-from-fn (inr d) = cong inr (Iso.to-from e₂ d)

    from-to-fn : ∀ x → from-fn (to-fn x) ≡ x
    from-to-fn (inl a) = cong inl (Iso.from-to e₁ a)
    from-to-fn (inr b) = cong inr (Iso.from-to e₂ b)

iso-prod : {A B C D : Set} → Iso A C → Iso B D → Iso (A × B) (C × D)
iso-prod e₁ e₂ = iso
  (λ p → Iso.to e₁ (proj₁ p) , Iso.to e₂ (proj₂ p))
  (λ q → Iso.from e₁ (proj₁ q) , Iso.from e₂ (proj₂ q))
  (λ q → cong₂ _,_ (Iso.to-from e₁ (proj₁ q)) (Iso.to-from e₂ (proj₂ q)))
  (λ p → cong₂ _,_ (Iso.from-to e₁ (proj₁ p)) (Iso.from-to e₂ (proj₂ p)))
  where
    cong₂ : {X Y Z : Set} (f : X → Y → Z) {x₁ x₂ : X} {y₁ y₂ : Y} →
            x₁ ≡ x₂ → y₁ ≡ y₂ → f x₁ y₁ ≡ f x₂ y₂
    cong₂ _ refl refl = refl

fin-iso-eq : {m n : Nat} → Iso (Fin m) (Fin n) → m ≡ n
fin-iso-eq e =
  ≤-antisym
    (fin-inj-le (Iso.to e) (iso-to-inj e))
    (fin-inj-le (Iso.from e) (iso-from-inj e))

-- Disjoint-union bijection: Fin m ⊎ Fin n ↔ Fin (m + n).
fin-sum-to : {m n : Nat} → Fin m ⊎ Fin n → Fin (m + n)
fin-sum-to {suc _} (inl fzero)    = fzero
fin-sum-to {suc _} (inl (fsuc i)) = fsuc (fin-sum-to (inl i))
fin-sum-to {zero}  (inr j)        = j
fin-sum-to {suc _} (inr j)        = fsuc (fin-sum-to (inr j))

fin-sum-from : {m n : Nat} → Fin (m + n) → Fin m ⊎ Fin n
fin-sum-from {zero}  k        = inr k
fin-sum-from {suc _} fzero    = inl fzero
fin-sum-from {suc _} (fsuc k) with fin-sum-from k
... | inl i = inl (fsuc i)
... | inr j = inr j

fin-sum-to-from : {m n : Nat} (k : Fin (m + n)) → fin-sum-to {m} {n} (fin-sum-from {m} {n} k) ≡ k
fin-sum-to-from {zero}  _        = refl
fin-sum-to-from {suc _} fzero    = refl
fin-sum-to-from {suc m} {n} (fsuc k) with fin-sum-from {m} {n} k | fin-sum-to-from {m} {n} k
... | inl _ | ih = cong fsuc ih
... | inr _ | ih = cong fsuc ih

fin-sum-from-to : {m n : Nat} (x : Fin m ⊎ Fin n) → fin-sum-from {m} {n} (fin-sum-to {m} {n} x) ≡ x
fin-sum-from-to {suc _} (inl fzero)    = refl
fin-sum-from-to {suc m} {n} (inl (fsuc i)) with fin-sum-from {m} {n} (fin-sum-to {m} {n} (inl i)) | fin-sum-from-to {m} {n} (inl i)
... | inl _ | refl = refl
fin-sum-from-to {zero}  (inr _)        = refl
fin-sum-from-to {suc m} {n} (inr j) with fin-sum-from {m} {n} (fin-sum-to {m} {n} (inr j)) | fin-sum-from-to {m} {n} (inr j)
... | inr _ | refl = refl

fin-sum-iso : (m n : Nat) → Iso (Fin m ⊎ Fin n) (Fin (m + n))
fin-sum-iso m n = iso (fin-sum-to {m} {n}) (fin-sum-from {m} {n}) (fin-sum-to-from {m} {n}) (fin-sum-from-to {m} {n})

-- Cartesian-product bijection: Fin m × Fin n ↔ Fin (m * n).
fin-prod-step-iso : (m n : Nat) → Iso (Fin (suc m) × Fin n) (Fin n ⊎ (Fin m × Fin n))
fin-prod-step-iso m n = iso to-fn from-fn to-from-fn from-to-fn
  where
    to-fn : Fin (suc m) × Fin n → Fin n ⊎ (Fin m × Fin n)
    to-fn (fzero  , j) = inl j
    to-fn (fsuc i , j) = inr (i , j)

    from-fn : Fin n ⊎ (Fin m × Fin n) → Fin (suc m) × Fin n
    from-fn (inl j)       = fzero , j
    from-fn (inr (i , j)) = fsuc i , j

    to-from-fn : ∀ x → to-fn (from-fn x) ≡ x
    to-from-fn (inl _)       = refl
    to-from-fn (inr (_ , _)) = refl

    from-to-fn : ∀ p → from-fn (to-fn p) ≡ p
    from-to-fn (fzero  , _) = refl
    from-to-fn (fsuc _ , _) = refl

fin-prod-iso : (m n : Nat) → Iso (Fin m × Fin n) (Fin (m * n))
fin-prod-iso zero    _ = iso (λ p → fin-zero-elim (proj₁ p)) fin-zero-elim (λ ()) (λ p → fin-zero-elim (proj₁ p))
fin-prod-iso (suc m) n =
  iso-compose
    (fin-prod-step-iso m n)
    (iso-compose
      (iso-sum (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)) (fin-prod-iso m n))
      (fin-sum-iso n (m * n)))

------------------------------------------------------------------------
-- 2. Exact 7-role bijections (`R_cap ≃ Fin 7`)
------------------------------------------------------------------------

role-to-fin7 : CapabilityRole → Fin 7
role-to-fin7 role-formation             = fzero
role-to-fin7 role-abstraction           = fsuc fzero
role-to-fin7 role-aggregation           = fsuc (fsuc fzero)
role-to-fin7 role-transport             = fsuc (fsuc (fsuc fzero))
role-to-fin7 role-comparison            = fsuc (fsuc (fsuc (fsuc fzero)))
role-to-fin7 role-compiler              = fsuc (fsuc (fsuc (fsuc (fsuc fzero))))
role-to-fin7 role-discharge-transformer = fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))

fin7-to-role : Fin 7 → CapabilityRole
fin7-to-role fzero                                            = role-formation
fin7-to-role (fsuc fzero)                                     = role-abstraction
fin7-to-role (fsuc (fsuc fzero))                              = role-aggregation
fin7-to-role (fsuc (fsuc (fsuc fzero)))                       = role-transport
fin7-to-role (fsuc (fsuc (fsuc (fsuc fzero))))                = role-comparison
fin7-to-role (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))         = role-compiler
fin7-to-role (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))  = role-discharge-transformer

role-to-from-fin7 : (i : Fin 7) → role-to-fin7 (fin7-to-role i) ≡ i
role-to-from-fin7 fzero                                           = refl
role-to-from-fin7 (fsuc fzero)                                    = refl
role-to-from-fin7 (fsuc (fsuc fzero))                             = refl
role-to-from-fin7 (fsuc (fsuc (fsuc fzero)))                      = refl
role-to-from-fin7 (fsuc (fsuc (fsuc (fsuc fzero))))               = refl
role-to-from-fin7 (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))        = refl
role-to-from-fin7 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl

role-from-to-fin7 : (r : CapabilityRole) → fin7-to-role (role-to-fin7 r) ≡ r
role-from-to-fin7 role-formation             = refl
role-from-to-fin7 role-abstraction           = refl
role-from-to-fin7 role-aggregation           = refl
role-from-to-fin7 role-transport             = refl
role-from-to-fin7 role-comparison            = refl
role-from-to-fin7 role-compiler              = refl
role-from-to-fin7 role-discharge-transformer = refl

role-iso-fin7 : Iso CapabilityRole (Fin 7)
role-iso-fin7 = iso role-to-fin7 fin7-to-role role-to-from-fin7 role-from-to-fin7

-- Bridge between `IndexedInterfaceClassifier.CapabilityRole` and
-- `SelfContainmentGenerativity.CapabilityRole`.
iic-to-scg-role : IIC.CapabilityRole → CapabilityRole
iic-to-scg-role IIC.role-formation             = role-formation
iic-to-scg-role IIC.role-abstraction           = role-abstraction
iic-to-scg-role IIC.role-aggregation           = role-aggregation
iic-to-scg-role IIC.role-transport             = role-transport
iic-to-scg-role IIC.role-comparison            = role-comparison
iic-to-scg-role IIC.role-compiler              = role-compiler
iic-to-scg-role IIC.role-discharge-transformer = role-discharge-transformer

scg-to-iic-role : CapabilityRole → IIC.CapabilityRole
scg-to-iic-role role-formation             = IIC.role-formation
scg-to-iic-role role-abstraction           = IIC.role-abstraction
scg-to-iic-role role-aggregation           = IIC.role-aggregation
scg-to-iic-role role-transport             = IIC.role-transport
scg-to-iic-role role-comparison            = IIC.role-comparison
scg-to-iic-role role-compiler              = IIC.role-compiler
scg-to-iic-role role-discharge-transformer = IIC.role-discharge-transformer

iic-role-iso-scg : Iso IIC.CapabilityRole CapabilityRole
iic-role-iso-scg = iso iic-to-scg-role scg-to-iic-role to-from from-to
  where
    to-from : (r : CapabilityRole) → iic-to-scg-role (scg-to-iic-role r) ≡ r
    to-from role-formation             = refl
    to-from role-abstraction           = refl
    to-from role-aggregation           = refl
    to-from role-transport             = refl
    to-from role-comparison            = refl
    to-from role-compiler              = refl
    to-from role-discharge-transformer = refl

    from-to : (r : IIC.CapabilityRole) → scg-to-iic-role (iic-to-scg-role r) ≡ r
    from-to IIC.role-formation             = refl
    from-to IIC.role-abstraction           = refl
    from-to IIC.role-aggregation           = refl
    from-to IIC.role-transport             = refl
    from-to IIC.role-comparison            = refl
    from-to IIC.role-compiler              = refl
    from-to IIC.role-discharge-transformer = refl

------------------------------------------------------------------------
-- 3. JG4: Injective Weakening & Predecessor Conservativity
------------------------------------------------------------------------

-- A JG4 one-stage weakening step over the JG3 capability quotient.
-- Both raw carriers carry elements decoded into the shared JG3
-- `CapNormalForm` key scheme; `wk-raw` embeds every predecessor raw
-- member into the successor raw carrier with identical normal form
-- (hence identical role, canonical payload key, and universal-equation
-- provenance key).
record JG4WeakeningStep : Set₁ where
  field
    VarSpace        : Set
    scheme          : CCQ.CanonicalKeyScheme VarSpace

    RawBefore       : Set
    RawAfter        : Set
    decodeBefore    : RawBefore → CCQ.CapNormalForm scheme
    decodeAfter     : RawAfter  → CCQ.CapNormalForm scheme

    -- Raw weakening across the sealed one-stage extension H → (H, x),
    -- preserving the exact JG3 canonical normal form (and therefore
    -- equation provenance).
    wk-raw          : RawBefore → RawAfter
    wk-raw-nf       : (g : RawBefore) → decodeAfter (wk-raw g) ≡ decodeBefore g

    -- Finite quotient carriers GCap2(H) and GCap2(I-hat(H, x)).
    GCapBefore      : Set
    GCapAfter       : Set
    qBefore         : RawBefore → GCapBefore
    qAfter          : RawAfter  → GCapAfter
    qBefore-surj    : (b : GCapBefore) → Σ RawBefore (λ g → qBefore g ≡ b)
    qBefore-sound   : ∀ {x y} → decodeBefore x ≡ decodeBefore y → qBefore x ≡ qBefore y
    qBefore-complete : ∀ {x y} → qBefore x ≡ qBefore y → decodeBefore x ≡ decodeBefore y
    qAfter-sound    : ∀ {x y} → decodeAfter x ≡ decodeAfter y → qAfter x ≡ qAfter y
    qAfter-complete : ∀ {x y} → qAfter x ≡ qAfter y → decodeAfter x ≡ decodeAfter y

    -- Exact finite cardinalities of the predecessor and successor quotients.
    nBefore         : Nat
    nAfter          : Nat
    countBefore     : Iso GCapBefore (Fin nBefore)
    countAfter      : Iso GCapAfter  (Fin nAfter)

  _≈Before_ : RawBefore → RawBefore → Set
  x ≈Before y = decodeBefore x ≡ decodeBefore y

  _≈After_ : RawAfter → RawAfter → Set
  x ≈After y = decodeAfter x ≡ decodeAfter y

  -- Quotient-level weakening map wk^{GCap}_x : GCap2(H) → GCap2(I-hat(H, x)).
  wk-gcap : GCapBefore → GCapAfter
  wk-gcap b = qAfter (wk-raw (fst (qBefore-surj b)))

  -- Commutation with quotient projections: wk-gcap (qBefore g) ≡ qAfter (wk-raw g).
  jg4-wk-comm : (g : RawBefore) → wk-gcap (qBefore g) ≡ qAfter (wk-raw g)
  jg4-wk-comm g =
    let g'   = fst (qBefore-surj (qBefore g))
        eq'  = snd (qBefore-surj (qBefore g))
        nf≡  = qBefore-complete eq'
    in qAfter-sound (trans (wk-raw-nf g') (trans nf≡ (sym (wk-raw-nf g))))

  -- JG4 Theorem 1 (Injectivity): wk^{GCap}_x is injective on quotient classes.
  jg4-wk-injective : Injective wk-gcap
  jg4-wk-injective {b₁} {b₂} wk-eq =
    let g₁  = fst (qBefore-surj b₁)
        e₁  = snd (qBefore-surj b₁)
        g₂  = fst (qBefore-surj b₂)
        e₂  = snd (qBefore-surj b₂)
        nf₁ = trans (sym (wk-raw-nf g₁)) (trans (qAfter-complete wk-eq) (wk-raw-nf g₂))
    in trans (sym e₁) (trans (qBefore-sound nf₁) e₂)

  -- JG4 Theorem 2 (Equation-Provenance Preservation / Interface-Fidelity):
  -- If wk-gcap [g] ≡ [tau] in the successor quotient, then g already had
  -- tau's exact universal-property equation provenance in H.
  jg4-wk-preserves-eq-provenance :
    {g : RawBefore} {tau : RawAfter} →
    wk-gcap (qBefore g) ≡ qAfter tau →
    CCQ.CapNormalForm.nf-eq-provenance (decodeBefore g)
      ≡
    CCQ.CapNormalForm.nf-eq-provenance (decodeAfter tau)
  jg4-wk-preserves-eq-provenance {g} {tau} eq =
    let after-eq = qAfter-complete (trans (sym (jg4-wk-comm g)) eq)
        nf-eq    = trans (sym (wk-raw-nf g)) after-eq
    in cong CCQ.CapNormalForm.nf-eq-provenance nf-eq

  -- JG4 Theorem 3 (Predecessor Conservativity / Non-Shrinking):
  -- |GCap2(H)| ≤ |GCap2(I-hat(H, x))|.
  jg4-predecessor-conservativity : nBefore ≤ nAfter
  jg4-predecessor-conservativity =
    fin-inj-le wk-fin wk-fin-inj
    where
      wk-fin : Fin nBefore → Fin nAfter
      wk-fin i = Iso.to countAfter (wk-gcap (Iso.from countBefore i))

      wk-fin-inj : Injective wk-fin
      wk-fin-inj eq =
        iso-from-inj countBefore (jg4-wk-injective (iso-to-inj countAfter eq))

------------------------------------------------------------------------
-- 4. JG5 & JG6: Exact Marginal Partition, Strict Enlargement &
--    Direct Instantiation of `CertifiedPhaseJG`
------------------------------------------------------------------------

-- Decidable membership in im(wk^{GCap}_x) + exact finite marginal count
-- (JG5).
record JG5MarginalExtraction (W : JG4WeakeningStep) : Set where
  open JG4WeakeningStep W
  field
    dec-in-im :
      (c : GCapAfter) →
      (Σ GCapBefore (λ b → wk-gcap b ≡ c)) ⊎ ((b : GCapBefore) → ¬ (wk-gcap b ≡ c))
    gamma     : Nat
    countMarg : MarginalCount GCapBefore GCapAfter wk-gcap gamma

  -- Explicit partition bijection: Fin nBefore ⊎ Fin gamma ↔ Fin nAfter.
  jg5-partition-iso : Iso (Fin nBefore ⊎ Fin gamma) (Fin nAfter)
  jg5-partition-iso = iso to-fn from-fn to-from-fn from-to-fn
    where
      to-fn : Fin nBefore ⊎ Fin gamma → Fin nAfter
      to-fn (inl i) = Iso.to countAfter (wk-gcap (Iso.from countBefore i))
      to-fn (inr j) = Iso.to countAfter (MarginalCount.from-fin countMarg j)

      from-fn : Fin nAfter → Fin nBefore ⊎ Fin gamma
      from-fn k with dec-in-im (Iso.from countAfter k)
      ... | inl (b , _) = inl (Iso.to countBefore b)
      ... | inr not-im  = inr (MarginalCount.to-fin countMarg (Iso.from countAfter k) not-im)

      to-from-fn : (k : Fin nAfter) → to-fn (from-fn k) ≡ k
      to-from-fn k with dec-in-im (Iso.from countAfter k)
      ... | inl (b , wk-eq) =
        trans (cong (λ x → Iso.to countAfter (wk-gcap x)) (Iso.from-to countBefore b))
              (trans (cong (Iso.to countAfter) wk-eq)
                     (Iso.to-from countAfter k))
      ... | inr not-im =
        trans (cong (Iso.to countAfter) (MarginalCount.from-to countMarg (Iso.from countAfter k) not-im))
              (Iso.to-from countAfter k)

      from-to-fn : (x : Fin nBefore ⊎ Fin gamma) → from-fn (to-fn x) ≡ x
      from-to-fn (inl i) with dec-in-im (Iso.from countAfter (Iso.to countAfter (wk-gcap (Iso.from countBefore i))))
      ... | inl (b , wk-eq) =
        let b≡i = jg4-wk-injective (trans wk-eq (Iso.from-to countAfter (wk-gcap (Iso.from countBefore i))))
        in cong inl (trans (cong (Iso.to countBefore) b≡i) (Iso.to-from countBefore i))
      ... | inr not-im =
        ⊥-elim (not-im (Iso.from countBefore i) (sym (Iso.from-to countAfter (wk-gcap (Iso.from countBefore i)))))
      from-to-fn (inr j) with dec-in-im (Iso.from countAfter (Iso.to countAfter (MarginalCount.from-fin countMarg j)))
      ... | inl (b , wk-eq) =
        ⊥-elim (MarginalCount.from-not-in countMarg j b
          (trans wk-eq (Iso.from-to countAfter (MarginalCount.from-fin countMarg j))))
      ... | inr not-im =
        let c-eq = Iso.from-to countAfter (MarginalCount.from-fin countMarg j)
            not-im' : (b : GCapBefore) → ¬ (wk-gcap b ≡ MarginalCount.from-fin countMarg j)
            not-im' b eq = not-im b (trans eq (sym c-eq))
        in cong inr (from-to-inr-helper j c-eq not-im)
        where
          from-to-inr-helper :
            (j' : Fin gamma)
            {c : GCapAfter}
            (eq : c ≡ MarginalCount.from-fin countMarg j')
            (ni : (b : GCapBefore) → ¬ (wk-gcap b ≡ c)) →
            MarginalCount.to-fin countMarg c ni ≡ j'
          from-to-inr-helper j' refl ni = MarginalCount.to-from countMarg j' ni

  -- JG5 Exact Partition Cardinality Theorem:
  -- |GCap2(H)| + |GenCapMarg2(H; x)| ≡ |GCap2(I-hat(H, x))|.
  jg5-exact-partition-cardinality : nBefore + gamma ≡ nAfter
  jg5-exact-partition-cardinality =
    fin-iso-eq (iso-compose (iso-sym (fin-sum-iso nBefore gamma)) jg5-partition-iso)

  -- JG6 Theorem (Forward): gamma > 0 implies |GCap2(H)| < |GCap2(I-hat(H, x))|.
  jg6-gamma-pos-implies-strict : 1 ≤ gamma → nBefore < nAfter
  jg6-gamma-pos-implies-strict gamma-pos = helper gamma jg5-exact-partition-cardinality gamma-pos
    where
      helper : (g : Nat) → nBefore + g ≡ nAfter → 1 ≤ g → nBefore < nAfter
      helper (suc k) eq _ =
        subst (suc nBefore ≤_)
              (trans (sym (+-suc-right nBefore k)) eq)
              (s≤s (≤-add-right nBefore k))

  -- JG6 Theorem (Converse): |GCap2(H)| < |GCap2(I-hat(H, x))| implies gamma > 0.
  jg6-strict-implies-gamma-pos : nBefore < nAfter → 1 ≤ gamma
  jg6-strict-implies-gamma-pos lt = helper gamma jg5-exact-partition-cardinality lt
    where
      helper : (g : Nat) → nBefore + g ≡ nAfter → nBefore < nAfter → 1 ≤ g
      helper zero eq nB<nA =
        ⊥-elim (¬suc≤self (subst (suc nBefore ≤_) (trans (sym eq) (+-zero-right nBefore)) nB<nA))
      helper (suc _) _ _ = s≤s z≤n

  -- JG6 Strict-Enlargement Biconditional:
  -- (|GCap2(H)| < |GCap2(I-hat(H, x))|) ↔ (gamma > 0).
  jg6-strict-enlargement-iff :
    (nBefore < nAfter → 1 ≤ gamma) × (1 ≤ gamma → nBefore < nAfter)
  jg6-strict-enlargement-iff = jg6-strict-implies-gamma-pos , jg6-gamma-pos-implies-strict

  -- Direct instantiation of `LawV2.SelfContainmentGenerativity.CertifiedPhaseJG`!
  -- Connects the concrete JG3–JG6 stack directly to `cl5-forces-positive-gamma`
  -- and `cl5-s0-implies-splus`.
  to-certified-phase-jg : CertifiedPhaseJG
  to-certified-phase-jg = record
    { RawGCapBefore   = RawBefore
    ; RawGCapAfter    = RawAfter
    ; _≈Before_       = _≈Before_
    ; _≈After_        = _≈After_
    ; wk-raw          = wk-raw
    ; GCapBefore      = GCapBefore
    ; GCapAfter       = GCapAfter
    ; qBefore         = qBefore
    ; qAfter          = qAfter
    ; qBefore-surj    = qBefore-surj
    ; qAfter-sound    = qAfter-sound
    ; qAfter-complete = qAfter-complete
    ; wk              = wk-gcap
    ; wk-inj          = jg4-wk-injective
    ; wk-comm         = jg4-wk-comm
    ; nBefore         = nBefore
    ; nAfter          = nAfter
    ; gamma           = gamma
    ; countBefore     = countBefore
    ; countAfter      = countAfter
    ; countMarg       = countMarg
    }

------------------------------------------------------------------------
-- 5. JG7: Independent Capability Provenance Injection &
--    Anti-Minting Bound (Prop. A.22: gamma ≤ 7 * |K_H(x)| + |GenReq_H|)
------------------------------------------------------------------------

-- Frozen JG1 / Prop. A.22 capability receipt codomain:
--   (K_H(x) × R_cap) ⊔ GenReq_H
-- Completely isolated from semantic novelty (nu) provenance.
CapabilityReceiptCodomain : Nat → Nat → Set
CapabilityReceiptCodomain kappa genReq =
  (Fin kappa × CapabilityRole) ⊎ Fin genReq

-- Exact finite cardinality of the receipt codomain:
--   (Fin kappa × R_cap) ⊔ Fin genReq  ↔  Fin (7 * kappa + genReq).
receipt-codomain-iso-fin :
  (kappa genReq : Nat) →
  Iso (CapabilityReceiptCodomain kappa genReq) (Fin (7 * kappa + genReq))
receipt-codomain-iso-fin kappa genReq =
  subst (λ n → Iso (CapabilityReceiptCodomain kappa genReq) (Fin (n + genReq)))
        (*-comm kappa 7)
        (iso-compose
          (iso-sum
            (iso-compose
              (iso-prod (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)) role-iso-fin7)
              (fin-prod-iso kappa 7))
            (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)))
          (fin-sum-iso (kappa * 7) genReq))

-- JG7 Anti-Minting Bound Theorem (Prop. A.22):
-- Any injective capability provenance map
--   prov : GenCapMarg2(H; x) ↪ (K_H(x) × R_cap) ⊔ GenReq_H
-- forces the exact upper bound
--   gamma ≤ 7 * |K_H(x)| + |GenReq_H|.
jg7-anti-minting-bound :
  {gamma kappa genReq : Nat}
  (prov : Fin gamma → CapabilityReceiptCodomain kappa genReq) →
  Injective prov →
  gamma ≤ 7 * kappa + genReq
jg7-anti-minting-bound {gamma} {kappa} {genReq} prov prov-inj =
  fin-inj-le composed composed-inj
  where
    cod-iso : Iso (CapabilityReceiptCodomain kappa genReq) (Fin (7 * kappa + genReq))
    cod-iso = receipt-codomain-iso-fin kappa genReq

    composed : Fin gamma → Fin (7 * kappa + genReq)
    composed i = Iso.to cod-iso (prov i)

    composed-inj : Injective composed
    composed-inj eq = prov-inj (iso-to-inj cod-iso eq)

-- Companion form directly using `IndexedInterfaceClassifier.CapabilityRole`.
jg7-anti-minting-bound-iic :
  {gamma kappa genReq : Nat}
  (prov : Fin gamma → (Fin kappa × IIC.CapabilityRole) ⊎ Fin genReq) →
  Injective prov →
  gamma ≤ 7 * kappa + genReq
jg7-anti-minting-bound-iic {gamma} {kappa} {genReq} prov prov-inj =
  jg7-anti-minting-bound lifted lifted-inj
  where
    role-map-iso : Iso ((Fin kappa × IIC.CapabilityRole) ⊎ Fin genReq)
                       (CapabilityReceiptCodomain kappa genReq)
    role-map-iso =
      iso-sum
        (iso-prod (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)) iic-role-iso-scg)
        (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl))

    lifted : Fin gamma → CapabilityReceiptCodomain kappa genReq
    lifted i = Iso.to role-map-iso (prov i)

    lifted-inj : Injective lifted
    lifted-inj eq = prov-inj (iso-to-inj role-map-iso eq)

-- Zero-source sterility corollary: if both K_H(x) and GenReq_H are empty
-- (kappa = 0, genReq = 0), then no marginal capability can be minted
-- (gamma ≡ 0).
jg7-zero-sources-forces-zero-gamma :
  {gamma : Nat}
  (prov : Fin gamma → CapabilityReceiptCodomain zero zero) →
  Injective prov →
  gamma ≡ zero
jg7-zero-sources-forces-zero-gamma prov prov-inj =
  ≤-antisym (jg7-anti-minting-bound prov prov-inj) z≤n
