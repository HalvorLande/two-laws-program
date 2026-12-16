{-# OPTIONS --safe --without-K #-}

-- Independence of the two directions as *operations on values*.  This
-- complements the raw judgments that keep the same evidence expression.
-- Small predicates here range over all monotone maps on the indicated
-- graph.  A code supplies two possible values or has none.
module Wall1.ReturnEtaModel where

open import Wall1.ReturnSyntax using (Policy; toSeed; fromSeed)
open import Wall1.ReturnModel using
  (Bool; true; false; ⊥; ¬_; _≡_; refl; _≤_; low; high; top; self;
   step; grows; beta)
import Wall1.ReturnEta as R

D : Bool → Set
D false = ⊥
D true = Bool

bit : ∀ a → D a → Bool
bit true b = b

live : ∀ a → D a → true ≤ a
live true b = high

pack : ∀ {a} → true ≤ a → Bool → D a
pack high b = b

read : ∀ {a} (p : true ≤ a) b → bit a (pack p b) ≡ b
read high b = refl

forward : ∀ {a b} → true ≤ a → a ≤ b → true ≤ b
forward high high = high

send : ∀ {a b} → a ≤ b → D a → D b
send high m = m

unchanged : ∀ {a} (p : a ≤ a) (m : D a) → send p m ≡ m
unchanged high m = refl

preserves : ∀ {a b} (p : a ≤ b) (m : D a) → bit b (send p m) ≡ bit a m
preserves high m = refl

Admit : (Bool → Bool) → Set
Admit A = ∀ {x y} → x ≤ y → A x ≤ A y

Body : (A : Bool → Bool) → ((z : Bool) → D (A z)) → Set
Body A f = ∀ {x y} → x ≤ y → bit (A x) (f x) ≤ bit (A y) (f y)

Test : (A : Bool → Bool) → ((z : Bool) → D (A z) → Bool) → Set
Test A Q = ∀ {x y u v} → x ≤ y → bit (A x) u ≤ bit (A y) v → Q x u ≤ Q y v

module S = R.Scope Bool D true false Admit Body Test
module C = S.Clients

-- Both choices of step come from the corresponding raw model.  Only
-- the two separation policies are used with this empty/full decoding.
private
  E : ∀ p A → Admit A → D (A false) → (x : Bool) → D (A x)
  E p A h m x = pack (forward (live (A false) m) (h low)) (step p (bit (A false) m) x)

  eval : ∀ p A (h : Admit A) m x → bit (A x) (E p A h m x) ≡ step p (bit (A false) m) x
  eval p A h m x = read (forward (live (A false) m) (h low)) _

  at : ∀ p a (m : D a) (w : true ≤ a) → pack w (step p (bit a m) false) ≡ m
  at p true m high = beta p m

  legal : ∀ p A (h : Admit A) m → Body A (E p A h m)
  legal p A h m {x} {y} xy rewrite eval p A h m x | eval p A h m y =
    grows p (self _) xy

  rules : Policy → S.Rules
  S.Rules.base (rules p) xy = high
  S.Rules.var (rules p) xy = xy
  S.Rules.point (rules p) xy = low
  S.Rules.ignore (rules p) P k xy uv = k uv
  S.Rules.graph (rules p) A h f sf Q q xy = q xy (sf xy)
  S.Rules.E (rules p) = E p
  S.Rules.section (rules p) = legal p
  S.Rules.β (rules p) A h m = at p (A false) m _

  same : ∀ {X : Set} (Q : X → Bool) {x y} (e : x ≡ y)
         (h : Q x ≤ Q y) (m : D (Q x)) →
         send h m ≡ R.cast (λ z → D (Q z)) e m
  same Q refl h m = unchanged h m

  fail : ∀ p → ¬ (C.Return (rules p) true)
  fail p r = r (λ x → x) (λ xy → xy) false

module Lower where
  interpretation = rules fromSeed
  open C interpretation public
  below : ∀ A (h : Admit A) f → Body A f → ∀ x →
    bit (A x) (rebuild A h f x) ≤ bit (A x) (f x)
  below A h f sf x rewrite eval fromSeed A h (f false) x = sf low

  action : ∀ x → From x
  action x A h f sf Q q m = send (q (self x) (below A h f sf x)) m

  no-return : ¬ (Return true)
  no-return = fail fromSeed

  computes : Fromβ (action false)
  computes A h f sf Q q m = same (Q false) (S.Rules.β (rules fromSeed) A h (f false))
                                  (q low (below A h f sf false)) m

  no-entry : ¬ (In true)
  no-entry i = no-return (recover i (leave (action true)))

  no-to : ¬ (To true)
  no-to t = no-entry (enter t)

module Upper where
  interpretation = rules toSeed
  open C interpretation public
  above : ∀ A (h : Admit A) f → Body A f → ∀ x →
    bit (A x) (f x) ≤ bit (A x) (rebuild A h f x)
  above A h f sf false rewrite eval toSeed A h (f false) false = self _
  above A h f sf true rewrite eval toSeed A h (f false) true = top _

  action : ∀ x → To x
  action x A h f sf Q q m = send (q (self x) (above A h f sf x)) m

  no-return : ¬ (Return true)
  no-return = fail toSeed

  computes : Toβ (action false)
  computes A h f sf Q q m = same (Q false) (R.rev (S.Rules.β (rules toSeed) A h (f false)))
                                  (q low (above A h f sf false)) m

  no-exit : ¬ (Out true)
  no-exit o = no-return (recover (enter (action true)) o)

  no-from : ¬ (From true)
  no-from t = no-exit (leave t)
