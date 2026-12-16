{-# OPTIONS --safe --without-K #-}

module Wall1.GenericFixed where

-- When both branches require the same method type, the two orders
-- of substitution coincide on this tree family. Either the target
-- is unchanged, or every occurrence of the input is set to point.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.ForkTree
open import Wall1.ForkFactor as F using (Slot; P; family; Factor)
open import Wall1.ForkSyntax using (Live; root; left; right)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.GenericRight using (Right; unit; unique-filler)
open import Wall1.GenericCallPaths using (apply-family)
open import Wall1.SpecializeDiamond
import Wall1.SpecializeInert as I
import Wall1.ConsumerSyntax as K

private variable
  a b c s t : Tree
  n k : Nat

Same : Tree → Tree → Set
Same t s = (t [ point ]) ≡ (s [ point ])

data Trivial (t s : Tree) : Set where
  leave : t ≡ s → Trivial t s
  freeze : (t [ point ]) ≡ s → Trivial t s

-- Check the syntactic Same condition against actual method domains.
Domain : Tree → KTm Slot
Domain t = k-app (family P t) k-unit

private
  display : Tree → KTm (Lift Slot)
  display t = k-app (k-var (free P)) (pat (t [ point ]))

  raised : (t : Tree) → subst (k-var ∘ free) (Domain t) ≈ display t
  raised t = via (move (k-var ∘ free) (apply-family P t k-unit))
    (by-eq (cong (k-app (k-var (free P)))
      (trans (subst-eval (k-var ∘ free) t k-unit) (compose t point (k-var bound)))))

  clean : (t : Tree) → Normal (display t)
  clean t (K.ap₁ ())
  clean t (K.ap₂ h) = I.inert-normal (inert (t [ point ])) h

from-domains : Domain t ≈ Domain s → Same t s
from-domains {t} {s} e = faithful (t [ point ]) (s [ point ]) (arg
  (unique (clean t) (clean s) (via (back (raised t)) (via (move (k-var ∘ free) e) (raised s)))))
  where
  arg : ∀ {x y : KTm (Lift Slot)} →
        k-app (k-var (free P)) x ≡ k-app (k-var (free P)) y → x ≡ y
  arg refl = refl

domains : Same t s → Domain t ≈ Domain s
domains {t} {s} e = via (apply-family P t k-unit)
  (via (by-eq (cong (k-app (k-var P)) (trans (compose t point k-unit)
    (trans (cong (λ c → eval c k-unit) e) (sym (compose s point k-unit))))))
       (back (apply-family P s k-unit)))

private
  assoc : ∀ a b c → ((a [ b ]) [ c ]) ≡ (a [ b [ c ] ])
  assoc hole b c = refl
  assoc point b c = refl
  assoc (fork a d) b c = cong₂ fork (assoc a b c) (assoc d b c)

  pinned : Builds point t → (c : Tree) → (t [ c ]) ≡ t
  pinned copy c = refl
  pinned const c = refl
  pinned (node h k) c = cong₂ fork (pinned h c) (pinned k c)

  -- For a live outer tree, the filler has to fix the point.
  small : (c : Tree) → point ≡ (c [ point ]) → (t [ c ]) ≡ s → Trivial t s
  small {t} hole _ e = leave (trans (sym (unit t)) e)
  small point _ e = freeze e
  small (fork _ _) ()

from-right : Same t s → Right t s → Trivial t s
from-right {t} eq (c , e) with classify t
... | ground g = leave (trans (sym (pinned g c)) e)
... | open-path d = small c (unique-filler d (trans eq
  (trans (cong (λ x → x [ point ]) (sym e)) (assoc t c point)))) e

private
  -- A live proper context strictly increases the number of forks.
  rank : Tree → Nat
  rank hole = zero
  rank point = zero
  rank (fork a b) = suc (rank a + rank b)

  weaken : n ≤ k → n ≤ suc k
  weaken z≤n = z≤n
  weaken (s≤s h) = s≤s (weaken h)

  le-left : ∀ n k → n ≤ n + k
  le-left zero k = z≤n
  le-left (suc n) k = s≤s (le-left n k)

  le-right : ∀ n k → k ≤ n + k
  le-right zero k = ≤-refl
  le-right (suc n) k = weaken (le-right n k)

  smaller : suc n ≤ n → K.Empty
  smaller (s≤s h) = smaller h

  mutual
    grows : Live c → (x : Tree) → rank x ≤ rank (c [ x ])
    grows root x = ≤-refl
    grows (left d) x = weaken (less (left d) x)
    grows (right d) x = weaken (less (right d) x)

    less : Live (fork a b) → (x : Tree) → rank x ≤ rank (a [ x ]) + rank (b [ x ])
    less {a} {b} (left d) x = ≤-trans (grows d x) (le-left (rank (a [ x ])) (rank (b [ x ])))
    less {a} {b} (right d) x = ≤-trans (grows d x) (le-right (rank (a [ x ])) (rank (b [ x ])))

  impossible : ∀ {A : Set} → K.Empty → A
  impossible ()

  rigid : (c : Tree) → (c [ t [ point ] ]) ≡ (t [ point ]) → (c [ t ]) ≡ s → Trivial t s
  rigid hole _ e = leave e
  rigid point h e = freeze (trans (sym h) e)
  rigid {t} (fork a b) h e with classify (fork a b)
  ... | ground g = freeze (trans (sym h) (trans (pinned g (t [ point ])) (trans (sym (pinned g t)) e)))
  ... | open-path d = impossible (smaller (change (cong rank h) (s≤s (less d (t [ point ])))))
    where
    change : ∀ {i j} → i ≡ j → suc j ≤ i → suc j ≤ j
    change refl q = q

from-factor : Same t s → Factor t s → Trivial t s
from-factor {t} eq f with extract (F.invert f)
... | c , e = rigid c (trans (sym (assoc c t point))
  (trans (cong (λ x → x [ point ]) e) (sym eq))) e

to-right : Trivial t s → Right t s
to-right {t} (leave e) = hole , trans (unit t) e
to-right (freeze e) = point , e

to-factor : Trivial t s → Factor t s
to-factor (leave refl) = F.construct copy
to-factor {t} (freeze refl) = F.construct (at-point t)
  where
  at-point : (x : Tree) → Builds t (x [ point ])
  at-point hole = const
  at-point point = const
  at-point (fork a b) = node (at-point a) (at-point b)

private
  closed : (t : Tree) → Live (t [ point ]) → K.Empty
  closed hole ()
  closed point ()
  closed (fork a b) (left h) = closed a h
  closed (fork a b) (right h) = closed b h

live : Live s → Trivial t s → t ≡ s
live h (leave e) = e
live {s} {t} h (freeze refl) = impossible (closed t h)

live-right : Live s → Same t s → Right t s → t ≡ s
live-right d e h = live d (from-right e h)

live-factor : Live s → Same t s → Factor t s → t ≡ s
live-factor d e h = live d (from-factor e h)

unchanged : Trivial t s → Same t s
unchanged (leave refl) = refl
unchanged {t} (freeze refl) = sym (assoc t point point)

right-factor : Same t s → Right t s → Factor t s
right-factor eq h = to-factor (from-right eq h)

factor-right : Same t s → Factor t s → Right t s
factor-right eq h = to-right (from-factor eq h)
