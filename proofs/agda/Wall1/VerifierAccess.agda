{-# OPTIONS --safe --without-K #-}

-- Translate field questions into actual mixed Unit checks. Any
-- point-rejecting question must read some live field. The same
-- public record already permits external recovery of its argument.
module Wall1.VerifierAccess where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥-elim; _⊎_; inl; inr; cong; trans; sym)
open import Wall1.OpenNormalization hiding (point)
open import Wall1.TerminalRecovery using (U; _[_])
open import Wall1.UnitFactors
open import Wall1.PositiveFields
open import Wall1.AdaptiveChecks using (Hit)
open import Wall1.DirectedEvidence using (_↝_)
import Wall1.TerminalRecovery as R′
import Wall1.PositiveReplay as P
import Wall1.FixedIndices as F

private
  variable
    I : Set
    H : Live

module Fields {I : Set} (C : I → Form) where
  syntax′ : Side I → Body zero
  syntax′ point = second
  syntax′ answer = first
  syntax′ (get i) = embed (read (C i))
  syntax′ (node a b) = rec (syntax′ a) (syntax′ b)

  faithful′ : ∀ a r → form (apply (syntax′ a) r star) ≡ run C (form r) a
  faithful′ point r = refl
  faithful′ answer r = refl
  faithful′ (get i) r = trans (cong form (embedded (read (C i)) r star)) (quote-form (C i))
  faithful′ (node a b) r rewrite faithful′ a r | faithful′ b r = refl

  sound′ : ∀ a b r → Hit (syntax′ a) (syntax′ b) r → run C (form r) a ≡ run C (form r) b
  sound′ a b r e = trans (sym (faithful′ a r)) (trans (canonical e) (faithful′ b r))

  complete′ : ∀ a b r → run C (form r) a ≡ run C (form r) b → Hit (syntax′ a) (syntax′ b) r
  complete′ a b r e = reflect (trans (faithful′ a r) (trans e (sym (faithful′ b r))))

  Field : Set
  Field = Σ I λ i → ¬ (read (C i) ≈ star)

  private
    inspect : ∀ a → (run C pt a ≡ pt) ⊎ Field
    inspect point = inl refl
    inspect answer = inl refl
    inspect (get i) with C i in e
    ... | pt = inl refl
    ... | up v = inr (i , λ p → active v (join (back (identical (cong read e))) p))
    inspect (node a b) with inspect a | inspect b
    ... | inl l | inl r rewrite l | r = inl refl
    ... | inr h | _ = inr h
    ... | _ | inr h = inr h

  used : ∀ a b → ¬ (run C pt a ≡ run C pt b) → Field
  used a b no with inspect a | inspect b
  ... | inr h | _ = h
  ... | _ | inr h = h
  ... | inl l | inl r = ⊥-elim (no (trans l (sym r)))

  -- The receiver is allowed a syntax inspection algorithm here.
  -- No earlier program or answer appears as an argument to decode.
  reader : Menu.Strict C H → Σ I λ i → Σ (U → U) λ decode →
           ∀ v u → u ≈ read (C i) [ v ] → decode u ≈ v
  reader (Menu.check a b ok no) with used a b no
  ... | i , live = i , R′.decode (read (C i)) , R′.recover (read (C i)) live

  separates : Menu.Strict C H → ∀ v w →
    (∀ i → read (C i) [ v ] ≈ read (C i) [ w ]) → v ≈ w
  separates p v w e with reader p
  ... | i , decode , law = join (back (law v _ same)) (law w _ (e i))

  module Program {H : Live} (h : F.x ↝ F.y) (e : form (F.response h z) ≡ up H)
                 (s : Menu.Strict C H) where
    open Menu.Strict s

    private
      transport : ∀ x → x ≡ up H → run C x lhs ≡ run C x rhs
      transport .(up H) refl = holds

    accepted : Hit (syntax′ lhs) (syntax′ rhs) (F.response h z)
    accepted = complete′ lhs rhs _ (transport _ e)

    rejects : ¬ Hit (syntax′ lhs) (syntax′ rhs) star
    rejects p = fails (sound′ lhs rhs star p)

    -- Includes the diagonal positive obligation, its finite lower
    -- bound, and the exact reply at every live input.
    module Required = P.Law.Strict h (syntax′ lhs) (syntax′ rhs) accepted rejects
