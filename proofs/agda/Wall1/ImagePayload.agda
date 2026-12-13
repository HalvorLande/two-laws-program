{-# OPTIONS --safe --without-K #-}

module Wall1.ImagePayload where

-- Split an idempotent on a telescope of owner variables followed by
-- any number of inputs of an opaque family D at varying indices.
-- The family is fixed. The owner terms may change simultaneously.
-- Terms, conversions and dependent substitution are those of SuffixSyntax.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.GenericSubstitutionNaturality using (cong; cong₂; sym; trans)
open import LawV2.SelfContainmentGenerativity using (⊥)
open import Wall1.PointSyntax as U
  using (Tm; v; pt; rec; plug; _≈_; same; flip; chain; both; nf; sound)
open import Wall1.SuffixSyntax
  using (Expr; arg; call; Check; input; use; conv; cast; _≃_; rid; rev; via;
         inside; compute; More; old; here; lift; wk; image; sub; source;
         source-eq; source-sub; module Sub)

private
  variable X Y A B K L : Set

  from : {s t : Tm X} → s ≡ t → s ≈ t
  from refl = same

  raw : {s t : Expr X Y} → s ≡ t → s ≃ t
  raw refl = rid

  ext : (σ : X → Tm A) (ρ : A → Tm K) (p : X → Tm K) →
        (∀ x → plug ρ (σ x) ≈ p x) → ∀ t → plug ρ (plug σ t) ≈ plug p t
  ext σ ρ p eq t = chain (from (U.compose σ ρ t)) (U.respect eq t)

  unit : ∀ (t : Tm X) → plug v t ≈ t
  unit (v x) = same
  unit pt = same
  unit (rec b z) = both (unit b) (unit z)

  shifted : (ρ : A → Tm K) (t : Tm A) → plug (lift ρ) (wk t) ≡ wk (plug ρ t)
  shifted ρ (v x) = refl
  shifted ρ pt = refl
  shifted ρ (rec b z) = cong₂ rec (shifted ρ b) (shifted ρ z)

  lifted : (σ : X → Tm A) (ρ : A → Tm K) (p : X → Tm K) →
           (∀ x → plug ρ (σ x) ≈ p x) →
           ∀ x → plug (lift ρ) (lift σ x) ≈ lift p x
  lifted σ ρ p eq here = same
  lifted σ ρ p eq (old x) = chain (from (shifted ρ (σ x)))
    (U.along (λ y → v (old y)) (eq x))

-- Every expression has just one source argument. This matters: the
-- source-renaming used below is not a typed map on unused inputs.
only : (σ : X → Tm A) (τ : Y → Expr A B) →
       ∀ {δ : Y → Tm X} {δ′ : B → Tm A} {e t} → Check δ e t →
       Check δ′ (τ (source e)) (plug σ (δ (source e))) →
       Check δ′ (sub σ τ e) (plug σ t)
only σ τ (input y) q = q
only σ τ (use M z p) q = cast (use (plug (lift σ) M) (plug σ z)
  (cast (only σ τ p q) (sym (image σ M pt)))) (image σ M z)
only σ τ (conv p eq) q = conv (only σ τ p q) (U.along σ eq)

twice : (σ : X → Tm A) (τ : Y → Expr A B) (ρ : A → Tm K) (θ : B → Expr K L)
        (p : X → Tm K) (q : Y → Expr K L) →
        (∀ x → plug ρ (σ x) ≈ p x) → ∀ e →
        sub ρ θ (τ (source e)) ≃ q (source e) →
        sub ρ θ (sub σ τ e) ≃ sub p q e
twice σ τ ρ θ p q h (arg y) k = k
twice σ τ ρ θ p q h (call M e z) k = inside
  (ext (lift σ) (lift ρ) (lift p) (lifted σ ρ p h) M)
  (twice σ τ ρ θ p q h e k) (ext σ ρ p h z)

-- Count only calls that cannot contract by constructor beta. The
-- index itself may contain arbitrarily many nested redexes.
weight : Tm X → Nat
weight (v x) = suc zero
weight pt = zero
weight (rec b z) = suc zero

depth : Expr X Y → Nat
depth (arg y) = zero
depth (call M e z) = weight (nf z) + depth e

invariant : {e f : Expr X Y} → e ≃ f → depth e ≡ depth f
invariant rid = refl
invariant (rev q) = sym (invariant q)
invariant (via p q) = trans (invariant p) (invariant q)
invariant (inside m p q) = cong₂ _+_ (cong weight (sound q)) (invariant p)
invariant compute = refl

private
  assoc : ∀ a b c → a + (b + c) ≡ (a + b) + c
  assoc zero b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  cancel : ∀ a b → a + b ≡ b → a ≡ zero
  cancel zero b e = refl
  cancel (suc a) b e = absurd (exceeds a b e)
    where
    absurd : ⊥ → suc a ≡ zero
    absurd ()
    exceeds : ∀ a b → suc (a + b) ≡ b → ⊥
    exceeds a zero ()
    exceeds a (suc b) h = exceeds a b (trans (sym (shift a b)) (inject h))
      where
      inject : ∀ {k m} → suc k ≡ suc m → k ≡ m
      inject refl = refl
      shift : ∀ a b → a + suc b ≡ suc (a + b)
      shift zero b = refl
      shift (suc a) b = cong suc (shift a b)

  point : (z : Tm X) → weight (nf z) ≡ zero → z ≈ pt
  point z h = U.complete (go (nf z) h)
    where
    go : (t : Tm _) → weight t ≡ zero → t ≡ pt
    go pt _ = refl
    go (v x) ()
    go (rec b u) ()

  zeros : ∀ a b → a + b ≡ zero → Σ (a ≡ zero) (λ _ → b ≡ zero)
  zeros zero b h = refl , h
  zeros (suc a) b ()

erase : (e : Expr X Y) → depth e ≡ zero → e ≃ arg (source e)
erase (arg y) _ = rid
erase (call M e z) h with zeros (weight (nf z)) (depth e) h
... | a , b = via (inside same (erase e b) (point z a)) compute

additive : (σ : X → Tm A) (τ : Y → Expr A B) (e : Expr X Y) →
           depth (sub σ τ e) ≡ depth (sub σ arg e) + depth (τ (source e))
additive σ τ (arg y) = refl
additive σ τ (call M e z) = trans
  (cong (weight (nf (plug σ z)) +_) (additive σ τ e))
  (assoc (weight (nf (plug σ z))) (depth (sub σ arg e)) (depth (τ (source e))))

-- A chosen list or set of names for the image of the source map.
record Names {Y : Set} (r : Y → Y) : Set₁ where
  field
    Core : Set
    keep : Core → Y
    cut : Y → Core
    key : ∀ y → keep (cut y) ≡ r y
    section : ∀ c → cut (keep c) ≡ c

  fixed : ∀ c → r (keep c) ≡ keep c
  fixed c = trans (sym (key (keep c))) (cong keep (section c))

-- Decidable comparison of payload slots suffices to build these names
-- without uniqueness of identity proofs for arbitrary types.
open import Wall1.ImageUnit as OwnerSplit using (yes; no; Equality) renaming (Dec to Decision)

module Filter (Y : Set) (test : (a b : Y) → Decision (a ≡ b)) where
  private
    Bit : {T : Set} → Decision T → Set
    Bit (yes _) = ⊤
    Bit (no _) = ⊥

    make : ∀ {T} (d : Decision T) → T → Bit d
    make (yes _) _ = tt
    make (no k) p with k p
    ... | ()

    get : ∀ {T} (d : Decision T) → Bit d → T
    get (yes p) _ = p
    get (no _) ()

    unique : ∀ {T} (d : Decision T) (p q : Bit d) → p ≡ q
    unique (yes _) _ _ = refl
    unique (no _) ()

  filtered : (r : Y → Y) → (∀ y → r (r y) ≡ r y) → Names r
  Names.Core (filtered r e) = Σ Y (λ y → Bit (test (r y) y))
  Names.keep (filtered r e) = fst
  Names.cut (filtered r e) y = r y , make (test (r (r y)) (r y)) (e y)
  Names.key (filtered r e) y = refl
  Names.section (filtered r e) (y , p) = agree _ _ (get (test (r y) y) p)
    where
    agree : (a b : Σ Y (λ z → Bit (test (r z) z))) → fst a ≡ fst b → a ≡ b
    agree (x , u) (.x , w) refl = cong (x ,_) (unique (test (r x) x) u w)

-- A typed idempotent pair (σ,τ), in substitution order. Images of
-- owner variables are given by σ, images of D-payloads by τ.
module Extend {X Y : Set} (δ : Y → Tm X) (σ : X → Tm X) (τ : Y → Expr X Y)
              (typed : ∀ y → Check δ (τ y) (plug σ (δ y)))
              (idem : ∀ y → sub σ τ (τ y) ≃ τ y) where
  r : Y → Y
  r y = source (τ y)

  once : ∀ y → r (r y) ≡ r y
  once y = trans (sym (source-sub σ τ (τ y))) (source-eq (idem y))

  finite : ((a b : Y) → Decision (a ≡ b)) → Names r
  finite test = Filter.filtered Y test r once

  -- At a retained slot the image already supplies its own full
  -- depth as a seed. Every call outside that seed must disappear
  -- when its indices are reindexed along the owner endomorphism.
  idle : ∀ y → r y ≡ y → sub σ arg (τ y) ≃ arg y
  idle y h = via (erase (sub σ arg (τ y)) silent)
    (raw (cong arg (trans (source-sub σ arg (τ y)) h)))
    where
    d = depth (sub σ arg (τ y))
    silent : d ≡ zero
    silent = cancel d (depth (τ y)) (trans (cong (d +_) (cong (λ z → depth (τ z)) (sym h)))
      (trans (sym (additive σ τ (τ y))) (invariant (idem y))))

  -- Supply any splitting of the owner substitution. In particular
  -- the idempotence of σ follows from these two displayed laws.
  module Split {K : Set} (p : X → Tm K) (j : K → Tm X)
               (pj : ∀ x → plug j (p x) ≈ σ x)
               (jp : ∀ k → plug p (j k) ≈ v k) (N : Names r) where
    open Names N
    indices : Core → Tm K
    indices c = plug p (δ (keep c))

    -- First send all owner expressions through p, and the unique
    -- source of the image τ y through cut. Its source is fixed by r.
    pack : Y → Expr K Core
    pack y = sub p (λ z → arg (cut z)) (τ y)

    unpack : Core → Expr X Y
    unpack c = τ (keep c)

    absorbs : ∀ x → plug p (σ x) ≈ p x
    absorbs x = chain (flip (U.along p (pj x)))
      (chain (ext j p v jp (p x)) (unit (p x)))

    pack-typed : ∀ y → Check indices (pack y) (plug p (δ y))
    pack-typed y = conv
      (only p (λ z → arg (cut z)) (typed y)
        (conv (input (cut (r y)))
          (from (cong (λ z → plug p (δ z)) (trans (key (r y)) (once y))))))
      (ext σ p p absorbs (δ y))

    unpack-typed : ∀ c → Check δ (unpack c) (plug j (indices c))
    unpack-typed c = conv (typed (keep c)) (flip (ext p j σ pj (δ (keep c))))

    restores : ∀ y → sub j unpack (pack y) ≃ τ y
    restores y = via (twice p (λ z → arg (cut z)) j unpack σ τ pj (τ y)
      (raw (cong τ (trans (key (r y)) (once y))))) (idem y)

    -- The same wrappers vanish after p alone, for every choice of
    -- the image of their source in the reduced context.
    passes : ∀ {L} (f : Y → Expr K L) c → sub p f (unpack c) ≃ f (keep c)
    passes f c = via (rev (twice σ arg p f p f absorbs (unpack c) rid))
      (Sub.equation p f (idle (keep c) (fixed c)))

    reduces : ∀ c → sub p pack (unpack c) ≃ arg c
    reduces c = via (passes pack c) (via (passes (λ z → arg (cut z)) c)
      (raw (cong arg (section c))))

    -- The two substitution equations act on whole client expressions.
    restores-all : (e : Expr X Y) → sub j unpack (sub p pack e) ≃ sub σ τ e
    restores-all e = twice p pack j unpack σ τ pj e (restores (source e))

    reduces-all : (e : Expr K Core) → sub p pack (sub j unpack e) ≃ e
    reduces-all e = via (twice j unpack p pack v arg jp e (reduces (source e))) (id-expr e)
      where
      id-lift : ∀ (x : More K) → lift v x ≈ v x
      id-lift here = same
      id-lift (old _) = same

      id-expr : ∀ (e : Expr K Core) → sub v arg e ≃ e
      id-expr (arg _) = rid
      id-expr (call M e z) = inside (chain (U.respect id-lift M) (unit M))
        (id-expr e) (unit z)

    -- For any new context, an assignment fixed by the original
    -- substitution factors uniquely through these reduced names.
    -- Arbitrary assignments give the factor for their normalized image.
    module Assignment {G Z : Set} (ε : Z → Tm G)
                      (s : X → Tm G) (t : Y → Expr G Z)
                      (ok : ∀ y → Check ε (t y) (plug s (δ y))) where
      owners : K → Tm G
      owners k = plug s (j k)

      values : Core → Expr G Z
      values c = sub s t (unpack c)

      values-typed : ∀ c → Check ε (values c) (plug owners (indices c))
      values-typed c = conv (Sub.typing s t ok (unpack-typed c))
        (from (U.compose j s (indices c)))

      normalized-index : ∀ x → plug owners (p x) ≈ plug s (σ x)
      normalized-index x = chain (flip (from (U.compose j s (p x)))) (U.along s (pj x))

      normalized-value : ∀ y → sub owners values (pack y) ≃ sub s t (τ y)
      normalized-value y = via
        (rev (twice j unpack s t owners values (λ _ → same) (pack y) rid))
        (Sub.equation s t (restores y))

      module Fixed (owner-law : ∀ x → plug s (σ x) ≈ s x)
                   (value-law : ∀ y → sub s t (τ y) ≃ t y) where
        factors-index : ∀ x → plug owners (p x) ≈ s x
        factors-index x = chain (normalized-index x) (owner-law x)

        factors-value : ∀ y → sub owners values (pack y) ≃ t y
        factors-value y = via (normalized-value y) (value-law y)

      -- These conclusions even hold for an untyped competing factor.
      module Other (a : K → Tm G) (b : Core → Expr G Z)
                   (old-U : ∀ x → plug a (p x) ≈ s x)
                   (old-D : ∀ y → sub a b (pack y) ≃ t y) where
        unique-index : ∀ k → owners k ≈ a k
        unique-index k = chain (flip (ext p a s old-U (j k))) (U.along a (jp k))

        unique-value : ∀ c → values c ≃ b c
        unique-value c = via
          (rev (twice p pack a b s t old-U (unpack c) (old-D (source (unpack c)))))
          (Sub.equation a b (reduces c))

-- A proper dependent example. x remains and z becomes the point.
-- a : D(*) is kept, b : D(x) is replaced by the varying use of a.
-- The image of a contains an open call which disappears only on a
-- subsequent substitution. The image of b keeps a live outer call.
module Example where
  data Owner : Set where x z : Owner
  data Payload : Set where a b : Payload

  δ : Payload → Tm Owner
  δ a = pt
  δ b = v x

  σ : Owner → Tm Owner
  σ x = v x
  σ z = pt

  τ : Payload → Expr Owner Payload
  τ a = call pt (arg a) (v z)
  τ b = call (v here) (τ a) (v x)

  typed : ∀ y → Check δ (τ y) (plug σ (δ y))
  typed a = use pt (v z) (input a)
  typed b = use (v here) (v x) (typed a)

  idem : ∀ y → sub σ τ (τ y) ≃ τ y
  idem a = compute
  idem b = inside same (idem a) same

  module E = Extend δ σ τ typed idem

  p : Owner → Tm ⊤
  p x = v tt
  p z = pt

  j : ⊤ → Tm Owner
  j _ = v x

  pj : ∀ i → plug j (p i) ≈ σ i
  pj x = same
  pj z = same

  N : Names E.r
  Names.Core N = ⊤
  Names.keep N _ = a
  Names.cut N _ = tt
  Names.key N a = refl
  Names.key N b = refl
  Names.section N tt = refl

  module Result = E.Split p j pj (λ _ → same) N

  retained : Result.pack a ≃ arg tt
  retained = compute

  generated : Result.pack b ≃ call (v here) (arg tt) (v tt)
  generated = inside same compute same

  used-index : Check Result.indices (Result.pack b) (v tt)
  used-index = Result.pack-typed b

-- Combined theorem for every typed idempotent in this fixed-family
-- fragment. Neither name type needs a cardinal bound. With finite
-- inputs the two filtered name types are finite as well.
module Total {X Y : Set} (eqX : Equality X) (eqY : Equality Y)
             (δ : Y → Tm X) (σ : X → Tm X) (τ : Y → Expr X Y)
             (typed : ∀ y → Check δ (τ y) (plug σ (δ y)))
             (base-idem : OwnerSplit.Idem σ)
             (data-idem : ∀ y → sub σ τ (τ y) ≃ τ y) where
  module E = Extend δ σ τ typed data-idem

  Owners = OwnerSplit.Prune.Build.K σ eqX
  base : OwnerSplit.Split σ Owners
  base = OwnerSplit.split eqX base-idem
  open OwnerSplit.Split base public using (p; j; pj; jp)

  retained : Names E.r
  retained = E.finite eqY
  open Names retained public using (Core; keep; cut)
  open E.Split p j pj jp retained public
