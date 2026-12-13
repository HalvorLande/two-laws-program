{-# OPTIONS --safe --without-K #-}

module Wall1.ImageIdle where

-- One opaque family D, one seed b : D(*) and arbitrary owner slots.
-- The endomorphism may now precompose D by F and replace b by e.
-- It is crucial that this is simultaneous substitution: the image of
-- the seed is already a term for the NEW family at the constructor.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.GenericSubstitutionNaturality using (cong; sym; trans)
open import Wall1.PointSyntax as U
  using (Tm; v; pt; rec; plug; _≈_; same; chain; flip; nf)
open import Wall1.SuffixSyntax
  using (Expr; arg; call; Check; input; use; conv; _≃_; rid; rev; via;
         inside; compute; Motive; More; here; old; eval; _[_]; lift; sub;
         module Sub; module Family)
open import Wall1.ImagePayload using (depth; invariant; additive; erase; twice)

private
  variable X K : Set

act : (F : Motive K) → (p : X → Tm K) → Expr K ⊤ → Expr X ⊤ → Expr K ⊤
act F p w (arg _) = w
act F p w (call A e z) =
  call (plug (Family.insert F (plug (lift p) A)) F) (act F p w e) (plug p z)

private
  replace : Expr K ⊤ → Expr K ⊤ → Expr K ⊤
  replace w (arg _) = w
  replace w (call A e z) = call A (replace w e) z

  stages : (F : Motive K) (p : X → Tm K) (w : Expr K ⊤) (e : Expr X ⊤) →
           act F p w e ≡ replace w (Family.change F (sub p arg e))
  stages F p w (arg _) = refl
  stages F p w (call A e z) rewrite stages F p w e = refl

  replace-typed : (w : Expr K ⊤) {t : Tm K} → Check (λ _ → pt) w t →
                  ∀ {e i} → Check (λ _ → t) e i → Check (λ _ → pt) (replace w e) i
  replace-typed w a (input _) = a
  replace-typed w a (use M z b) = use M z (replace-typed w a b)
  replace-typed w a (conv b h) = conv (replace-typed w a b) h

  replace-eq : (w : Expr K ⊤) {e f : Expr K ⊤} → e ≃ f → replace w e ≃ replace w f
  replace-eq w rid = rid
  replace-eq w (rev h) = rev (replace-eq w h)
  replace-eq w (via h k) = via (replace-eq w h) (replace-eq w k)
  replace-eq w (inside h b k) = inside h (replace-eq w b) k
  replace-eq w compute = compute

act-typed : (G : Motive K) (p : X → Tm K) (w : Expr K ⊤) →
            Check (λ _ → pt) w (G [ pt ]) →
            ∀ {e i} → Check (λ _ → pt) e i →
            Check (λ _ → pt) (act G p w e) (G [ plug p i ])
act-typed G p w a {e} b rewrite stages G p w e =
  replace-typed w a (Family.typing G (Sub.typing p arg {δ′ = λ _ → pt} input b))

act-eq : (G : Motive K) (p : X → Tm K) (w : Expr K ⊤) {e f : Expr X ⊤} →
         e ≃ f → act G p w e ≃ act G p w f
act-eq G p w {e} {f} h rewrite stages G p w e | stages G p w f =
  replace-eq w (Family.equation G (Sub.equation p arg h))

-- Every change of family and every replacement seed give the same
-- return once p makes this particular client the identity on its seed.
reuse : (G : Motive K) (p : X → Tm K) (w : Expr K ⊤) (e : Expr X ⊤) →
        sub p arg e ≃ arg tt → act G p w e ≃ w
reuse G p w e h rewrite stages G p w e = replace-eq w (Family.equation G h)

private
  -- Although the family substitution changes every motive annotation,
  -- it changes neither the scrutinee nor the number of active calls.
  count : (G : Motive K) (p : X → Tm K) (w : Expr K ⊤) (e : Expr X ⊤) →
          depth (act G p w e) ≡ depth (sub p (λ _ → w) e)
  count G p w (arg _) = refl
  count G p w (call A e z) rewrite count G p w e = refl

  shift : ∀ a b → a + suc b ≡ suc (a + b)
  shift zero _ = refl
  shift (suc a) b = cong suc (shift a b)

  cancel : ∀ a b → a + b ≡ b → a ≡ zero
  cancel zero _ _ = refl
  cancel (suc a) zero ()
  cancel (suc a) (suc b) h = cancel (suc a) b
    (trans (sym (shift a b)) (inject h))
    where
    inject : ∀ {a b} → suc a ≡ suc b → a ≡ b
    inject refl = refl

  -- Invert typing only when no call is left. Raw expression equality
  -- alone would not justify converting the type of the seed.
  at-point : ∀ {e : Expr X ⊤} {i} → Check (λ _ → pt) e i →
             depth e ≡ zero → i ≈ pt
  at-point (input _) _ = same
  at-point (conv a h) d = chain (flip h) (at-point a d)
  at-point (use A z a) d with nf z in eq
  ... | v _ with d
  ...   | ()
  at-point (use A z a) d | rec _ _ with d
  ...   | ()
  at-point (use A z a) d | pt = chain (U.respect step A) (at-point a d)
    where
    step : ∀ i → eval z i ≈ eval pt i
    step here = U.complete eq
    step (old _) = same

module Idle {X K : Set} (F : Motive X) (σ : X → Tm X) (e : Expr X ⊤)
            (typed : Check (λ _ → pt) e (F [ pt ])) (idem : act F σ e e ≃ e)
            (p : X → Tm K) (absorb : ∀ x → plug p (σ x) ≈ p x) where
  silent : depth (sub σ arg e) ≡ zero
  silent = cancel (depth (sub σ arg e)) (depth e)
    (trans (sym (additive σ (λ _ → e) e))
      (trans (sym (count F σ e e)) (invariant idem)))

  payload : sub p arg e ≃ arg tt
  payload = via (rev (twice σ arg p arg p arg absorb e rid))
    (Sub.equation p arg (erase (sub σ arg e) silent))

  index : plug p (F [ pt ]) ≈ pt
  index = at-point (Sub.typing p arg {δ′ = λ _ → pt} input typed) (invariant payload)

  any : (G : Motive K) (w : Expr K ⊤) → act G p w e ≃ w
  any G w = reuse G p w e payload
