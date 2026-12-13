{-# OPTIONS --safe --without-K #-}

module Wall1.Reconciliation where

-- A comparison of two interfaces, before identifying anything by paths.
-- The pins are facts of their respective owners. A common slot can carry
-- both facts. There is no shared equation between their locations.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; sym; cong; trans; Iso; iso; iso-to-inj; Injective)
open Iso
open import Wall1.ComparisonData using (Data)
import Wall1.DependentReplay as Replay

private
  variable X Y Z : Set

identity : Iso X X
identity = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

reverse : Iso X Y → Iso Y X
reverse f = iso (from f) (to f) (from-to f) (to-from f)

infixr 20 _then_
_then_ : Iso X Y → Iso Y Z → Iso X Z
f then g = iso (λ x → to g (to f x)) (λ z → from f (from g z))
  (λ z → trans (cong (to g) (to-from f (from g z))) (to-from g z))
  (λ x → trans (cong (from f) (from-to g (to f x))) (from-to f x))

module Pair (X Y : Set) where
  Link = Iso X Y

  Hit : X → Y → Link → Set
  Hit x y f = to f x ≡ y

  -- This square allows independent changes of the two charts. The two
  -- trials may even have different spellings of their private pins.
  record Change (x : X) (y : Y) (f : Link) (u : X) (v : Y) (g : Link) : Set where
    constructor change
    field
      left : Iso X X
      right : Iso Y Y
      source : to left x ≡ u
      target : to right y ≡ v
      square : (z : X) → to right (to f z) ≡ to g (to left z)
  open Change

  carry : ∀ {x y f u v g} → Change x y f u v g → Hit x y f → Hit u v g
  carry {x} {y} {f} {u} {v} {g} c p =
    trans (sym (cong (to g) (source c)))
      (trans (sym (square c x)) (trans (cong (to (right c)) p) (target c)))

  reflect : ∀ {x y f u v g} → Change x y f u v g → Hit u v g → Hit x y f
  reflect {x} {y} {f} {u} {v} {g} c p =
    iso-to-inj (right c) (trans (square c x)
      (trans (cong (to g) (source c)) (trans p (sym (target c)))))

  Same : X → Y → Link → Link → Set
  Same x y f g = Change x y f x y g

  Pointwise : Link → Link → Set
  Pointwise f g = (x : X) → to f x ≡ to g x

  -- With one or both pins missing, every pair of links is related.
  -- Fix the source chart pointwise and move only the target, or vice versa.
  post : (f g : Link) → Iso Y Y
  post f g = reverse f then g

  post-square : (f g : Link) (x : X) → to (post f g) (to f x) ≡ to g x
  post-square f g x = cong (to g) (from-to f x)

  pre : (f g : Link) → Iso X X
  pre f g = f then reverse g

  pre-square : (f g : Link) (x : X) → to f x ≡ to g (to (pre f g) x)
  pre-square f g x = sym (to-from g (to f x))

  -- With a shared pin, requiring alignment also gives just one class.
  aligned : ∀ {x y f g} → Hit x y f → Hit x y g → Same x y f g
  aligned {x} {y} {f} {g} p q = change identity (post f g) refl
    (trans (cong (to (post f g)) (sym p)) (trans (post-square f g x) q))
    (post-square f g)

  -- Before either pin is known, identify only operations which remain
  -- interchangeable for EVERY independent pair of legal commitments.
  Stable : Link → Link → Set
  Stable f g = (x : X) (y : Y) → Same x y f g

  stable-reflects : ∀ {f g} → Stable f g → Pointwise f g
  stable-reflects {f} c x = sym (carry (c x (to f x)) refl)

  stable-suffices : ∀ {f g} → Pointwise f g → Stable f g
  stable-suffices p x y = change identity identity refl refl p

  -- A single identification that implements two links must erase some
  -- target distinction whenever they act differently. Each link alone
  -- embeds both sides, and all owner-indexed tests have exact extensions.
  module Glue (f : Link) where
    Joint = Y
    inL : X → Joint
    inL = to f

    inR : Y → Joint
    inR y = y

    keepsL : Injective inL
    keepsL = iso-to-inj f

    keepsR : Injective inR
    keepsR p = p

    readL : (P : X → Set) → Joint → Set
    readL P z = P (from f z)

    restoreL : (P : X → Set) (x : X) → readL P (inL x) ≡ P x
    restoreL P x = congType P (from-to f x)
      where
      congType : (Q : X → Set) {u v : X} → u ≡ v → Q u ≡ Q v
      congType Q refl = refl

    readR : (P : Y → Set) → Joint → Set
    readR P = P

    restoreR : (P : Y → Set) (y : Y) → readR P (inR y) ≡ P y
    restoreR P y = refl

    -- Universal among maps agreeing on this specified matching.
    module Out (T : Set) (l : X → T) (r : Y → T)
               (ok : (x : X) → l x ≡ r (to f x)) where
      extend : Joint → T
      extend = r

      onL : (x : X) → extend (inL x) ≡ l x
      onL x = sym (ok x)

      onR : (y : Y) → extend (inR y) ≡ r y
      onR y = refl

      unique : (h : Joint → T) → ((y : Y) → h (inR y) ≡ r y) →
               (z : Joint) → h z ≡ extend z
      unique h e z = e z

  joint-forces : (T : Set) (l : X → T) (r : Y → T) → Injective r →
                 (f g : Link) → ((x : X) → l x ≡ r (to f x)) →
                 ((x : X) → l x ≡ r (to g x)) → Pointwise f g
  joint-forces T l r inj f g p q x = inj (trans (sym (p x)) (q x))

  -- Hold the entire source fixed. The policy may read even its pin.
  -- The target pin is permitted to affect USE but here we test a
  -- restriction on what the admission check itself can read.
  module Policy (allow : Y → Link → Set) where
    Covariant : Set
    Covariant = (b : Iso Y Y) (y : Y) (f g : Link) →
                ((z : X) → to b (to f z) ≡ to g z) →
                allow y f → allow (to b y) g

    Blind : Set
    Blind = (y v : Y) (f : Link) → allow y f → allow v f

    Available : Set
    Available = Σ Y (λ y → Σ Link (allow y))

    full : Covariant → Blind → Available → (y : Y) (g : Link) → allow y g
    full cov blind (v , f , ok) y g =
      blind (to (post f g) v) y g (cov (post f g) v f g (post-square f g) ok)

    -- An alternative sufficient condition. Old permissions survive
    -- all target choices. No restriction on reading the pin for new ones.
    persistent : (old : Link → Set) →
      ((b : Iso Y Y) (f g : Link) → ((z : X) → to b (to f z) ≡ to g z) → old f → old g) →
      Σ Link old → ((y : Y) (f : Link) → old f → allow y f) →
      (y : Y) (g : Link) → allow y g
    persistent old cov (f , ok) keep y g =
      keep y g (cov (post f g) f g (post-square f g) ok)

    module At (x : X) (y : Y) where
      Op = Σ Link (allow y)

      Yes : Op → Set
      Yes m = Hit x y (fst m)

      record Split : Set where
        constructor split
        field
          meet apart : Op
          hits : Yes meet
          misses : ¬ Yes apart

        inequivalent : ¬ Same x y (fst meet) (fst apart)
        inequivalent c = misses (carry c hits)

        -- The weakest test here needs only a correct yes/no answer.
        -- Any operation-specific side information is part of the code.
        distinguish : (C : Set) (code : Op → C) (test : C → Set)
                    → ((m : Op) → Yes m → test (code m))
                    → ((m : Op) → test (code m) → Yes m)
                    → ¬ (code meet ≡ code apart)
        distinguish C code test encode decode p = misses
          (decode apart (move p (encode meet hits)))
          where
          move : {a b : C} → a ≡ b → test a → test b
          move refl h = h

        no-joint : (T : Set) (l : X → T) (r : Y → T) → Injective r →
                   ((z : X) → l z ≡ r (to (fst meet) z)) →
                   ((z : X) → l z ≡ r (to (fst apart) z)) → ⊥
        no-joint T l r inj p q = misses (trans
          (sym (joint-forces T l r inj (fst meet) (fst apart) p q x)) hits)

        -- Export all admitted comparisons, including proofs of admission.
        diagram : Data X Y Op x y
        diagram = record
          { send = λ m → to (fst m)
          ; back = λ m → from (fst m)
          ; right = λ m → to-from (fst m)
          ; left = λ m → from-to (fst m)
          ; meet = meet ; apart = apart ; hit = hits
          ; miss = λ p → impossible (misses p)
          }
          where
          impossible : {T : Set} → ⊥ → T
          impossible ()

        -- A conditional debt for paths. No path field is assumed. One
        -- client needs only one input, one test and the two answers.
        -- The remaining assumption is natural replay into open motives.
        paths : {B : Set} {a b : B}
                (run : Op → Replay.Run a b)
                (natural : (m : Op) → Replay.Natural (run m))
                (D : B → Set) (z : D a) (test : D b → Set)
                → test (run meet D z)
                → ¬ test (run apart D z)
                → ¬ (Replay.extract (run meet) ≡ Replay.extract (run apart))
        paths run natural D z test yes no eq = no (move equal yes)
          where
          move : ∀ {s t} → s ≡ t → test s → test t
          move refl h = h
          equal = trans (Replay.represented (run meet) (natural meet) D z)
                  (trans (cong (λ p → Replay.tr D p z) eq)
                    (sym (Replay.represented (run apart) (natural apart) D z)))

      -- Enough even if the target is not transitive. One allowed hit
      -- and one recoding moving the target pin supply the second link.
      by-motion : Covariant → Blind → (m : Op) → Yes m →
                  (b : Iso Y Y) → ¬ (to b y ≡ y) → Split
      by-motion cov blind (f , ok) p b moved =
        split (f , ok) ((f then b) , legal) p
              (λ q → moved (trans (sym (cong (to b) p)) q))
        where
        legal = blind (to b y) y (f then b)
                  (cov b y f (f then b) (λ _ → refl) ok)

      -- If one match is possible and the target has enough symmetry
      -- to send any point to any other, a hit needs no extra axiom.
      force : Covariant → Blind → Available →
              ((s t : Y) → Σ (Iso Y Y) (λ b → to b s ≡ t)) →
              (other : Y) → ¬ (other ≡ y) → Split
      force cov blind a reach other ne =
        split (f , all y f) (g , all y g) (snd u) (λ p → ne (trans (sym (snd v)) p))
        where
        all = full cov blind a
        m = fst (snd a)
        u = reach (to m x) y
        v = reach (to m x) other
        f = m then fst u
        g = m then fst v

  -- A pin-aware policy is covariant but can remove every miss.
  module Shared (x : X) where
    module P = Policy (Hit x)

    covariant : P.Covariant
    covariant b y f g square p = trans (sym (square x)) (cong (to b) p)

    single : (y : Y) → (m n : P.At.Op x y) → Same x y (fst m) (fst n)
    single y m n = aligned (snd m) (snd n)

    no-split : (y : Y) → ¬ P.At.Split x y
    no-split y s = P.At.Split.misses s (snd (P.At.Split.apart s))
