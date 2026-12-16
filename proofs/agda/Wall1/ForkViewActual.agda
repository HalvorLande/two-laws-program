{-# OPTIONS --safe --without-K #-}

module Wall1.ForkViewActual where

-- Uniform plans are induced by actual substitutions of the shared
-- family. The decoder needs the profile and chain length, but not the
-- substitution or even the normal method. E stays neutral.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List as L using (List)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ForkView
open import Wall1.SpecializeDiamond using (Normal)
open import Wall1.SpecializeMaps using (Image; nf; normal)
open import Wall1.SpecializeChain using (Atom; motive; take; count; send; length; push)
open import Wall1.SpecializeInspect using (Decision; yes; no; check; frozen; depends; closed)
import Wall1.SpecializeChange as H
import Wall1.SpecializeInert as I
import Wall1.SpecializeMotive as M
import Wall1.SpecializeLoss as S
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

private variable
  V W : Set
  h : KTm W
  n : Nat
  r : Profile

private
  detect : (a : KTm W) → Decision (I.Lambda a)
  detect (k-lam A t) = yes (I.lam A t)
  detect (k-var _) = no (λ ())
  detect (k-sort _) = no (λ ())
  detect (k-global _) = no (λ ())
  detect (k-pi _ _) = no (λ ())
  detect (k-sigma _ _) = no (λ ())
  detect (k-app _ _) = no (λ ())
  detect (k-pair _ _ _) = no (λ ())
  detect (k-fst _) = no (λ ())
  detect (k-snd _) = no (λ ())
  detect k-unit = no (λ ())
  detect k-unit-ty = no (λ ())

data Shape {W : Set} : KTm W → Set where
  neutral : (a : KTm W) → Normal a → (I.Lambda a → K.Empty) → Shape a
  varying : (t : KTm (Lift W)) → Normal t → (t ≡ H.project t → K.Empty) → Shape (k-lam k-unit-ty t)
  constant : (t : KTm (Lift W)) → Normal t → t ≡ H.project t → Shape (k-lam k-unit-ty t)

classify : (a : KTm W) → Normal a → M.Domain a → Shape a
classify a e ok with detect a
... | no f = neutral a e f
classify .(k-lam A t) e ok | yes (I.lam A t) with ok refl
... | refl with check t
... | yes q = constant t (λ h → e (K.lam₂ h)) q
... | no f = varying t (λ h → e (K.lam₂ h)) f

level : Shape h → Level
level (neutral _ _ _) = full
level (varying _ _ _) = split
level (constant _ _ _) = blind

Code : Shape h → Set
Code (neutral _ _ _) = M.Mode
Code (varying _ _ _) = Bool
Code (constant _ _ _) = ⊤

view : (s : Shape h) → S.Reading h (Code s)
view (neutral a e f) = S.retain a e f
view (varying t e f) = S.partial t e f
view (constant t e q) = S.erase t e q

-- Total on arbitrary syntax. The fallback values for a missing packet
-- or an unwrapped name in the wrapped profile are never needed on images.
private
  bare : (r : Profile) → Digit r
  bare direct = raw
  bare wrapped = move

  tag : Bool → Digit r
  tag true = hold
  tag false = move

inspect : (r : Profile) → KTm W → Digit r
inspect r a with detect a
... | no _ = bare r
... | yes _ = tag (frozen a)

read : (r : Profile) (n : Nat) → List (Atom W) → Word r n
read r zero _ = []
read {W} r (suc n) L.[] = hold ∷ read {W} r n L.[]
read r (suc n) (a L.∷ xs) = inspect r (motive a) ∷ read r n xs

read-start : (r : Profile) (n : Nat) → KTm W → Word r n
read-start r n a = read r n (take n a)

private
  unwrapped : (a : KTm W) → (I.Lambda a → K.Empty) → inspect direct a ≡ raw
  unwrapped a f with detect a
  ... | no _ = refl
  ... | yes h with f h
  ... | ()

  pin : (t : KTm (Lift W)) → t ≡ H.project t → frozen (k-lam k-unit-ty t) ≡ true
  pin t q = trans (cong (λ u → frozen (k-lam k-unit-ty u)) q) (closed t)

  read-one : (s : Shape h) (d : Digit r) →
    inspect r (S.Reading.value (view s) (S.Reading.code (view s) (mode d))) ≡ mask (level s) d
  read-one (neutral a e f) raw = unwrapped a f
  read-one (neutral a e f) move = cong tag (depends {t = k-app (C.up a) (k-var bound)} (λ ()))
  read-one (neutral a e f) hold = cong tag (pin (k-app (C.up a) k-unit) (cong₂ k-app (H.unmoved a) refl))
  read-one (varying t e f) raw = cong tag (depends {t = t} f)
  read-one (varying t e f) move = cong tag (depends {t = t} f)
  read-one (varying t e f) hold = cong tag (closed t)
  read-one (constant t e q) d = cong tag (pin t q)

  stable : (s : Shape h) (d : Digit r) →
    S.Reading.code (view s) (mode (mask (level s) d)) ≡ S.Reading.code (view s) (mode d)
  stable (neutral _ _ _) d = refl
  stable (varying _ _ _) raw = refl
  stable (varying _ _ _) move = refl
  stable (varying _ _ _) hold = refl
  stable (constant _ _ _) d = refl

-- Normalization is supplied only at the family and method. A Unit
-- domain for a lambda image suffices to classify it constructively.
record Change {V : Set} (p : V) (b : KTm V) : Set₁ where
  constructor change
  field
    Target : Set
    σ : Sub V Target
    u : Image (σ p)
    m : Image (subst σ b)
    shape : Shape (nf u)

specialize : {p : V} {b : KTm V} (σ : Sub V W) (u : Image (σ p)) →
             Image (subst σ b) → M.Domain (nf u) → Change p b
specialize {W = W} σ u m ok = change W σ u m (classify (nf u) (normal u) ok)

module Observe {V : Set} {p : V} {b : KTm V} (r : Profile) (ok : Normal b) (c : Change p b) where
  open Change c
  module A = S.After p r b ok σ u m (view shape)

  plan : (n : Nat) → Plan n
  plan = uniform (level shape)

  result : Word r n → KTm Target
  result w = nf (A.start w)

  read-result : (w : Word r n) → read-start r n (result w) ≡ see (plan n) w
  read-result [] = refl
  read-result (d ∷ w) = cong₂ _∷_ (read-one shape d) (read-result w)

  private
    len : (w : Word r n) → count (map-list (send σ) (A.F.packets-of w b)) ≡ n
    len [] = refl
    len (d ∷ w) = cong suc (len w)

    prefix : (w : Word r n) → A.computed w ≡ take n (result w)
    prefix w = cong (λ j → take j (result w))
      (trans (length (A.start w) m (push σ (A.F.valid w ok))) (len w))

  read-list : (w : Word r n) → read r n (A.computed w) ≡ see (plan n) w
  read-list w = trans (cong (read r _) (prefix w)) (read-result w)

  key-law : (w : Word r n) → A.key (see (plan n) w) ≡ A.key w
  key-law [] = refl
  key-law (d ∷ w) = cong₂ L._∷_ (stable shape d) (key-law w)

  to-key : (x y : Word r n) → see (plan n) x ≡ see (plan n) y → A.key x ≡ A.key y
  to-key x y e = trans (sym (key-law x)) (trans (cong A.key e) (key-law y))

  forward : (x y : Word r n) → see (plan n) x ≡ see (plan n) y → result x ≡ result y
  forward x y e = A.forward-key x y (to-key x y e)

  backward : (x y : Word r n) → result x ≡ result y → see (plan n) x ≡ see (plan n) y
  backward x y e = trans (sym (read-result x)) (trans (cong (read-start r _) e) (read-result y))

  from-key : (x y : Word r n) → A.key x ≡ A.key y → see (plan n) x ≡ see (plan n) y
  from-key x y e = backward x y (A.forward-key x y e)

  to-list : (x y : Word r n) → see (plan n) x ≡ see (plan n) y → A.computed x ≡ A.computed y
  to-list x y e = A.same-list x y (to-key x y e)

  from-list : (x y : Word r n) → A.computed x ≡ A.computed y → see (plan n) x ≡ see (plan n) y
  from-list x y e = trans (sym (read-list x)) (trans (cong (read r _) e) (read-list y))

  render : (w : Word r n) → result (see (plan n) w) ≡ result w
  render w = A.forward-key _ _ (key-law w)

-- A range criterion on two arbitrary normal-start candidates, even
-- over different targets. The two individual round trips rule out
-- forged syntax. They are automatic for supplied actual images.
module Pair {V : Set} {p : V} {b : KTm V} (r : Profile) (ok : Normal b)
            (c d : Change p b) (n : Nat) where
  module A = Observe r ok c
  module B = Observe r ok d

  private
    X = KTm (Change.Target c)
    Y = KTm (Change.Target d)
    s = A.plan n
    t = B.plan n
    first : X → Word r n
    first = read-start r n
    second : Y → Word r n
    second = read-start r n

  Matches : X → Y → Word r n → Set
  Matches a b′ w = Σ (A.result w ≡ a) (λ _ → B.result w ≡ b′)

  Accept : X → Y → Set
  Accept a b′ = Σ (A.result (first a) ≡ a) λ _ →
                Σ (B.result (second b′) ≡ b′) λ _ →
                Compatible s t (first a) (second b′)

  rebuild : X → Y → Word r n
  rebuild a b′ = glue s t (first a) (second b′)

  private
    laws : (a : X) (b′ : Y) (w : Word r n) → Matches a b′ w →
           Σ (A.result (first a) ≡ a) (λ _ → B.result (second b′) ≡ b′)
    laws .(A.result w) .(B.result w) w (refl , refl) =
      trans (cong A.result (A.read-result w)) (A.render w) ,
      trans (cong B.result (B.read-result w)) (B.render w)

    realizes : (a : X) (b′ : Y) (w : Word r n) → Matches a b′ w →
               Realizes s t (first a) (second b′) w
    realizes a b′ w h =
      A.backward w (first a) (trans (fst h) (sym (fst e))) ,
      B.backward w (second b′) (trans (snd h) (sym (snd e)))
      where e = laws a b′ w h

  required : (a : X) (b′ : Y) (w : Word r n) → Matches a b′ w → Accept a b′
  required a b′ w h = fst e , snd e ,
    necessary s t (first a) (second b′) w (realizes a b′ w h)
    where e = laws a b′ w h

  enough : (a : X) (b′ : Y) → Accept a b′ → Matches a b′ (rebuild a b′)
  enough a b′ (h , k , e) =
    trans (A.forward (rebuild a b′) (first a) (fst f)) h ,
    trans (B.forward (rebuild a b′) (second b′) (snd f)) k
    where f = sufficient s t (first a) (second b′) e

  unique : (a : X) (b′ : Y) (w : Word r n) → Matches a b′ w →
           see (joint s t) w ≡ rebuild a b′
  unique a b′ w h = unique-joint s t (first a) (second b′) w (realizes a b′ w h)
