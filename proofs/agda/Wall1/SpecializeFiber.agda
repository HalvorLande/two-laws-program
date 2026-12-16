{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeFiber where

-- Sharp count of the original normalized starts, given the method
-- and the length. Fix one opaque family variable P throughout.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List as L using (List)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality hiding (Fin; fzero; fsuc)
open import LawV2.SelfContainmentGenerativity using (Fin; _≤_; Injective)
open import Wall1.SpecializeDiamond hiding (move)
open import Wall1.SpecializeMaps
open import Wall1.SpecializeChain
open import Wall1.SpecializeReplay
open import Wall1.SpecializeCode hiding (decode; back)
import Wall1.SpecializeCode as B
import Wall1.SpecializeMotive as M
import Wall1.SpecializeInert as I
import Wall1.ConsumerSyntax as K

private variable
  V : Set
  r : Profile
  n k : Nat

-- The wrapped port requires a lambda head. No assumption on the body.
Allowed : Profile → KTm V → Set
Allowed direct _ = ⊤
Allowed wrapped t = I.Lambda t

spell : V → Digit r → KTm V
spell p i = M.spelling p (mode i)

admitted : (p : V) (i : Digit r) → Allowed r (spell p i)
admitted p raw = tt
admitted {r = direct} p move = tt
admitted {r = direct} p hold = tt
admitted {r = wrapped} p move = I.lam _ _
admitted {r = wrapped} p hold = I.lam _ _

choose : (r : Profile) (p : V) (i : M.Mode) → Allowed r (M.spelling p i) →
         Σ (Digit r) (λ d → i ≡ mode d)
choose direct p M.bare _ = raw , refl
choose wrapped p M.bare ()
choose r p M.moving _ = move , refl
choose r p M.frozen _ = hold , refl

module Fixed {V : Set} (p : V) (r : Profile) where
  private variable
    a b c : KTm V
    xs : List (Atom V)

  -- Structural profile, not a new source of grants. Check covers the
  -- lambda annotation and permitted outer presentation. The Run also
  -- requires clean parameters and stock agreement at fixed P(*).
  Check : Atom V → Set
  Check x = Σ (M.Domain (motive x)) (λ _ → Allowed r (motive x))

  module H = Policy (M.target p) Check

  recognize : (x : Atom V) → H.Ready x → Σ (Digit r) (λ i → motive x ≡ spell p i)
  recognize (atom q b) (H.ready (clean nq nb) eq (dom , adm)) with M.classify p q nq dom eq
  ... | j , refl with choose r p j adm
  ...   | d , e = d , cong (M.spelling p) e

  build : Word r n → KTm V → KTm V
  build [] b = b
  build (d ∷ w) b = redex (spell p d) (build w b)

  packets-of : Word r n → KTm V → List (Atom V)
  packets-of [] b = L.[]
  packets-of (d ∷ w) b = atom (spell p d) (build w b) L.∷ packets-of w b

  amount : (w : Word r n) (b : KTm V) → count (packets-of w b) ≡ n
  amount [] b = refl
  amount (d ∷ w) b = cong suc (amount w b)

  clean-start : (w : Word r n) → Normal b → Normal (build w b)
  clean-start [] h = h
  clean-start (d ∷ w) h = normal-call (M.normal p (mode d)) (clean-start w h)

  valid : (w : Word r n) → Normal b → Trace (build w b) (packets-of w b) b
  valid [] h = end same
  valid (d ∷ w) h = link same (valid w h)

  ready : (w : Word r n) → Normal b → Each H.Ready (packets-of w b)
  ready [] h = nil
  ready (d ∷ w) h = cons (H.ready
    (clean (M.normal p (mode d)) (clean-start w h)) (M.at-point p (mode d))
    (M.valid p (mode d) , admitted p d)) (ready w h)

  complete : (w : Word r n) → Normal b → H.Run (build w b) b
  complete w h = H.execute (H.program _ (valid w h) (ready w h))

  -- All raw paths of outer applications at the specified common type
  -- yield one of these starts, even with arbitrary conversion bridges.
  classify : Trace a xs b → Each H.Ready xs →
             Σ (Word r (count xs)) (λ w → a ≈ build w b)
  classify (end e) nil = [] , e
  classify (link {x = x} e t) (cons h k) with recognize x h | classify t k
  ... | d , f | w , q = (d ∷ w) , via e (apps (apps (apps same (by-eq f)) q) same)

  exact : Normal a → Normal b → Trace a xs b → Each H.Ready xs →
          Σ (Word r (count xs)) (λ w → a ≡ build w b)
  exact na nb t h with classify t h
  ... | w , eq = w , unique na (clean-start w nb) eq

  private
    split : ∀ {d e : Digit r} {a b} → redex (spell p d) a ≡ redex (spell p e) b →
      Σ (d ≡ e) (λ _ → a ≡ b)
    split {d} {e} q = inject (M.apart p (mode d) (mode e) (fst parts)) , snd parts
      where
      inv : ∀ {f g a b : KTm V} → redex f a ≡ redex g b → Σ (f ≡ g) (λ _ → a ≡ b)
      inv refl = refl , refl
      parts = inv q

  injective : (b : KTm V) → Injective (λ (w : Word r n) → build w b)
  injective b {[]} {[]} _ = refl
  injective b {d ∷ w} {e ∷ z} h with split {d} {e} h
  ... | refl , eq = cong (d ∷_) (injective b eq)

  -- Lower bound even when saved codes only have to reproduce the
  -- original start up to stock conversion. Any shared side input can be
  -- absorbed into the fixed reader.
  minimum : Normal b → (save : Word r n → Fin k) (reader : Fin k → KTm V) →
    (∀ w → reader (save w) ≈ build w b) → size r n ≤ k
  minimum {b = b} h save reader ok = lower save distinguish
    where
    distinguish : Injective save
    distinguish {w} {v} e = injective b (unique (clean-start w h) (clean-start v h)
      (via (back (ok w)) (via (by-eq (cong reader e)) (ok v))))

  enough : (b : KTm V) (w : Word r n) → build (B.decode r n (encode w)) b ≡ build w b
  enough b w = cong (λ z → build z b) (round w)
