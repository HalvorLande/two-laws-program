{-# OPTIONS --safe --without-K #-}

module Wall1.HandoffSyntax where

-- Private issuer variables H may disappear entirely. Public variables X
-- include the slots that a receiver will fill only after the handoff.
-- We ask for reproducible outputs on all raw substitutions. None of the
-- syntax lemmas asserts typing, authorization, or survival of a global.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (⊥; _⊎_; inl; inr)
import Wall1.SealedSubstitution as S
import Wall1.CompositionSyntax as C

private
  variable V W Z : Set

-- Substitution laws, including compatibility with pointwise equal images.
record Action : Set₁ where
  constructor action
  field
    F : Set → Set
    act : Sub V W → F V → F W
    unit : (t : F V) → act id-sub t ≡ t
    comp : (τ : Sub W Z) (σ : Sub V W) (t : F V) → act τ (act σ t) ≡ act (τ ∘s σ) t
    ext : {σ τ : Sub V W} → σ ≗ τ → (t : F V) → act σ t ≡ act τ t

terms equations discharges grammars : Action
terms = action KTm subst subst-id subst-comp subst-cong
equations = action EqContract subst-eq subst-eq-id subst-eq-comp subst-eq-cong
discharges = action Discharge reindex-discharge functor-discharge-id
                    functor-discharge-comp S.discharge-cong
grammars = action SealedPublicGrammar reindex-grammar functor-grammar-id
                  functor-grammar-comp S.grammar-cong

-- The default is literal syntax. A weaker observation is allowed only
-- with explicit stability, including at the retraction used below.
record Observation (A : Action) : Set₁ where
  open Action A
  infix 4 _≈_
  field
    _≈_ : F V → F V → Set
    same : {u v : F V} → u ≡ v → u ≈ v
    flip : {u v : F V} → u ≈ v → v ≈ u
    chain : {u v w : F V} → u ≈ v → v ≈ w → u ≈ w
    stable : (σ : Sub V W) {u v : F V} → u ≈ v → act σ u ≈ act σ v

literal : (A : Action) → Observation A
literal A = record
  { _≈_ = _≡_ ; same = id ; flip = sym ; chain = trans
  ; stable = λ σ → cong (Action.act A σ) }

infixr 5 _+s_
_+s_ : Sub V Z → Sub W Z → Sub (V ⊎ W) Z
(σ +s τ) (inl x) = σ x
(σ +s τ) (inr y) = τ y

-- A receiver knows the template and the shared substitution. It receives
-- no private images. Even an arbitrary receiver, without a naturality
-- hypothesis, has to satisfy the two-copy test.
Reader : Action → Set → Set₁
Reader A X = {W : Set} → Sub X W → Action.F A W

module Erase (A : Action) (R : Observation A) (X H : Set) where
  open Action A
  open Observation R
  Origin = X ⊎ H
  Two = X ⊎ (H ⊎ H)

  keep : Sub X Origin
  keep x = k-var (inl x)

  shared : Sub X Two
  shared x = k-var (inl x)

  first second : Sub H Two
  first h = k-var (inr (inl h))
  second h = k-var (inr (inr h))

  Twin : F Origin → Set
  Twin t = act (shared +s first) t ≈ act (shared +s second) t

  Template : F Origin → Set
  Template t = Σ (F X) (λ u → act keep u ≈ t)

  Correct : F Origin → Reader A X → Set₁
  Correct t read = {W : Set} (σ : Sub X W) (η : Sub H W) →
    read σ ≈ act (σ +s η) t

  necessary : {t : F Origin} (read : Reader A X) → Correct t read → Twin t
  necessary read ok = chain (flip (ok shared first)) (ok shared second)

  replay : F X → Reader A X
  replay u σ = act σ u

  sufficient : {t : F Origin} (p : Template t) → Correct t (replay (fst p))
  sufficient (u , e) σ η =
    chain (same (sym (comp (σ +s η) keep u))) (stable (σ +s η) e)

  test : {t : F Origin} → Template t → Twin t
  test p = necessary (replay (fst p)) (sufficient p)

  -- An erasing substitution is only a metatheoretic proof device.
  -- Both copies of H are fresh. Map one copy back identically, and the
  -- other along keep after δ. No variable or term of H has to be stored.
  module With (δ : Sub H X) where
    drop : Sub Origin X
    drop = id-sub +s δ

    retract : Sub Two Origin
    retract = keep +s (k-var ∘ inr) +s (keep ∘s δ)

    unchanged : (retract ∘s (shared +s first)) ≗ id-sub
    unchanged (inl _) = refl
    unchanged (inr _) = refl

    changed : (retract ∘s (shared +s second)) ≗ (keep ∘s drop)
    changed (inl _) = refl
    changed (inr _) = refl

    cancel : (u : F X) → act drop (act keep u) ≡ u
    cancel u = trans (comp drop keep u) (unit u)

    -- The unique shared template is constructed before seeing the
    -- future substitutions. Its private slots have already disappeared.
    extract : (t : F Origin) → Twin t → Template t
    extract t p = act drop t , chain (same right) (chain (flip (stable retract p)) (same left))
      where
      left : act retract (act (shared +s first) t) ≡ t
      left = trans (comp retract (shared +s first) t) (trans (ext unchanged t) (unit t))
      right : act keep (act drop t) ≡ act retract (act (shared +s second) t)
      right = trans (comp keep drop t)
        (sym (trans (comp retract (shared +s second) t) (ext changed t)))

    unique : {t : F Origin} (p q : Template t) → fst p ≈ fst q
    unique (u , e) (v , d) = chain (same (sym (cancel u)))
      (chain (stable drop (chain e (flip d))) (same (cancel v)))

    deliver : (t : F Origin) → Twin t → Correct t (replay (act drop t))
    deliver t p = sufficient (extract t p)

    -- Every exact receiver is extensionally the canonical one.
    forced : {t : F Origin} (read : Reader A X) → Correct t read →
             (σ : Sub X W) → read σ ≈ act σ (act drop t)
    forced {t = t} read ok σ =
      chain (ok σ (σ ∘s δ)) (flip (deliver t (necessary read ok) σ (σ ∘s δ)))

  -- The raw syntax always has a constant. This need not be a well-typed
  -- value of any retired slot. Typed uses need a separate admissibility
  -- proof or another argument avoiding that step.
  module Raw = With (λ _ → k-unit)

-- Finite adaptive use. Each request chooses its own fresh context
-- and can depend on all preceding packets. The private assignment
-- in the reference execution can change with the request as well.
module Interaction (A : Action) (X H Result : Set) where
  open Action A
  open Erase A (literal A) X H

  data Client : Nat → Set₁ where
    done : Result → Client zero
    ask : {n : Nat} {W : Set} → Sub X W → (F W → Client n) → Client (suc n)

  run : {n : Nat} → Reader A X → Client n → Result
  run r (done z) = z
  run r (ask σ k) = run r (k (r σ))

  -- No issuer arguments enter run. This separate execution retains the
  -- issuer and is used only to specify the reference behavior.
  Private : Set₁
  Private = {W : Set} → Nat → Sub X W → Sub H W

  original : {n : Nat} → F Origin → Private → Client n → Result
  original t η (done z) = z
  original t η (ask {n} σ k) = original t η (k (act (σ +s η n σ) t))

  agreement : {n : Nat} (t : F Origin) (p : Twin t) (η : Private) (c : Client n) →
    run (replay (act Raw.drop t)) c ≡ original t η c
  agreement t p η (done z) = refl
  agreement t p η (ask {n} σ k) rewrite Raw.deliver t p σ (η n σ) =
    agreement t p η (k (act (σ +s η n σ) t))

-- A typed-claim *shape* and a linked discharge. Both parts have to
-- travel. The equality contract still refers to the same filler.
record Packet (V : Set) : Set where
  constructor packet
  field
    use : C.Claim V
    linked : Discharge V

move : Sub V W → Packet V → Packet W
move σ (packet c d) = packet (C.reindex σ c) (reindex-discharge σ d)

packets : Action
packets = action Packet move id-law comp-law ext-law
  where
  id-law : (p : Packet V) → move id-sub p ≡ p
  id-law (packet (C.ascribe t T) d) =
    cong₂ packet (cong₂ C.ascribe (subst-id t) (subst-id T)) (functor-discharge-id d)
  comp-law : (τ : Sub W Z) (σ : Sub V W) (p : Packet V) →
             move τ (move σ p) ≡ move (τ ∘s σ) p
  comp-law τ σ (packet (C.ascribe t T) d) =
    cong₂ packet (cong₂ C.ascribe (subst-comp τ σ t) (subst-comp τ σ T))
      (functor-discharge-comp τ σ d)
  ext-law : {σ τ : Sub V W} → σ ≗ τ → (p : Packet V) → move σ p ≡ move τ p
  ext-law h (packet (C.ascribe t T) d) =
    cong₂ packet (cong₂ C.ascribe (subst-cong h t) (subst-cong h T)) (S.discharge-cong h d)

module Unit (head : Nat) (Γ H : Set) (P : KTm Γ) where
  module U = S.UnitRule head

  -- P is available over Γ at handoff. b : P(*) and z : Unit are
  -- slots for the receiver. Alternatively take P to be a variable
  -- of Γ, itself supplied by the receiver. Globals stay fixed.
  X = Γ ⊎ Fin 2
  module E = Erase packets (literal packets) X H

  reply : KTm V → KTm V → KTm V → Packet V
  reply D b z = packet (C.ascribe (k-app (U.filler D b) z) (k-app D z)) (U.linked D b)

  early : Sub Γ X
  early = k-var ∘ inl

  b₀ z₀ : KTm X
  b₀ = k-var (inr (fsuc fzero))
  z₀ = k-var (inr fzero)

  portable : Packet X
  portable = reply (subst early P) b₀ z₀

  issued : Packet E.Origin
  issued = move E.keep portable

  test : E.Twin issued
  test = E.test (portable , refl)

  erased : move E.Raw.drop issued ≡ portable
  erased = E.Raw.cancel portable

  later : KTm W → KTm W → Sub (Fin 2) W
  later b z fzero = z
  later b z (fsuc fzero) = b
  later b z (fsuc (fsuc ()))

  receive : Sub Γ W → KTm W → KTm W → Packet W
  receive σ b z = move (σ +s later b z) portable

  -- Reconstruct the exact claim, its type, the filler and its beta
  -- contract at arbitrary new inputs. The receiver never takes η.
  exact : (σ : Sub Γ W) (b z : KTm W) →
    receive σ b z ≡ reply (subst σ P) b z
  exact σ b z = cong (λ D → reply D b z) (subst-comp (σ +s later b z) early P)

  same-as-issuer : (σ : Sub Γ W) (b z : KTm W) (η : Sub H W) →
    receive σ b z ≡ move ((σ +s later b z) +s η) issued
  same-as-issuer σ b z η = E.sufficient (portable , refl) (σ +s later b z) η

  further : (τ : Sub W Z) (σ : Sub Γ W) (b z : KTm W) →
    move τ (receive σ b z) ≡ receive (τ ∘s σ) (subst τ b) (subst τ z)
  further τ σ b z = trans (cong (move τ) (exact σ b z))
    (trans (cong (λ D → reply D (subst τ b) (subst τ z)) (subst-comp τ σ P))
      (sym (exact (τ ∘s σ) (subst τ b) (subst τ z))))

  -- If the promised seed was actually private, replacing it by a new
  -- seed supplied by the receiver changes the contract. No exact raw
  -- receiver on just X can satisfy all old private substitutions.
  hidden : H → Packet E.Origin
  hidden h = reply (subst E.keep (subst early P)) (k-var (inr h)) (subst E.keep z₀)

  clash : (h : H) → E.Twin (hidden h) → ⊥
  clash h ()

  impossible : (h : H) (r : Reader packets X) → E.Correct (hidden h) r → ⊥
  impossible h r ok = clash h (E.necessary {t = hidden h} r ok)

-- A purely syntactic failure cannot justify a negative determination
-- after conversion. A discarded argument distinguishes the raw terms
-- but both specialize by a single beta step to the same public result.
module Dead (X H : Set) (h : H) where
  open Erase terms (literal terms) X H
  unused : KTm Origin
  unused = k-app (k-lam k-unit-ty k-unit) (k-var (inr h))

  unequal : Twin unused → ⊥
  unequal ()

  computes : (σ : Sub Origin W) → subst σ unused C.↝ k-unit
  computes σ = C.beta _ _ _

-- If b was a private commitment made at Γ, the added channel need
-- only carry its contribution. The states I are arbitrary and can
-- contain unrelated data. Fix P. Both P and b can be specialized later,
-- and z can be chosen after saving. The original context and the
-- constructor are included among the receiver's permitted queries.
module Storage (head : Nat) (Γ : Set) (P : KTm Γ) where
  open Unit head Γ ⊥ P using (reply)

  -- The result below uses the contractual right side as an available
  -- readout. The fallback on a packet without a contract is immaterial.
  right : Packet V → KTm V
  right (packet _ (discharge-data _ [])) = k-unit
  right (packet _ (discharge-data _ (e ∷ _))) = EqContract.rhs e

  module At {I Store : Set} (seed : I → KTm Γ) (save : I → Store) where
    Recovers : Set
    Recovers = Σ (Store → KTm Γ) (λ read → ∀ i → read (save i) ≡ seed i)

    Receiver : Set₁
    Receiver = {W : Set} → Store → Sub Γ W → KTm W → Packet W

    Serves : Receiver → Set₁
    Serves run = {W : Set} (i : I) (σ : Sub Γ W) (z : KTm W) →
      run (save i) σ z ≡ reply (subst σ P) (subst σ (seed i)) z

    recover : (run : Receiver) → Serves run → Recovers
    recover run ok = (λ s → right (run s id-sub k-unit)) ,
      λ i → trans (cong right (ok i id-sub k-unit)) (subst-id (seed i))

    -- Even one late query suffices if its map admits a raw retraction.
    -- This does not require the receiver to be able to run back at Γ.
    One : Receiver → Sub Γ W → KTm W → Set
    One run σ z = (i : I) →
      run (save i) σ z ≡ reply (subst σ P) (subst σ (seed i)) z

    recover-at : (run : Receiver) (σ : Sub Γ W) (z : KTm W) (ρ : Sub W Γ) →
      (ρ ∘s σ) ≗ id-sub → One run σ z → Recovers
    recover-at run σ z ρ ret ok = (λ s → subst ρ (right (run s σ z))) ,
      λ i → trans (cong (subst ρ ∘ right) (ok i))
        (trans (subst-comp ρ σ (seed i))
          (trans (subst-cong ret (seed i)) (subst-id (seed i))))

    -- Run with the new variable z : Unit. Contract it to the old
    -- constructor solely in the proof recovering the saved seed.
    fresh : (run : Receiver) →
      One run (k-var ∘ free) (k-var bound) → Recovers
    fresh run = recover-at run (k-var ∘ free) (k-var bound) (C.one k-unit) (λ _ → refl)

    rebuild : Recovers → Receiver
    rebuild (read , _) s σ z = reply (subst σ P) (subst σ (read s)) z

    complete : (d : Recovers) → Serves (rebuild d)
    complete (read , e) i σ z = cong (λ b → reply (subst σ P) (subst σ b) z) (e i)

    -- A separating promise for any two states is enough for exclusion.
    separates : (run : Receiver) → Serves run → (i j : I) →
      save i ≡ save j → seed i ≡ seed j
    separates run ok i j eq with recover run ok
    ... | read , e = trans (sym (e i)) (trans (cong read eq) (e j))

  module SendSeed {I : Set} (seed : I → KTm Γ) where
    open At seed seed
    retained : Recovers
    retained = id , λ _ → refl

    all-queries : Serves (rebuild retained)
    all-queries = complete retained
