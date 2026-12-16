{-# OPTIONS --safe --without-K #-}

module Wall1.TransportIndex where

-- The index quotient when the registered Unit equation is admitted
-- inside terms. No installation in the stock kernel is assumed.
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality using
  (KTm; Lift; k-unit; k-var; bound; cong; cong₂; trans; sym)
open import Wall1.ForkTree using
  (Tree; point; hole; fork; _[_]; eval; op; pat; faithful; equal; Builds; copy; const; node)
open import Wall1.ForkSyntax using (Live; root; left; right)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.SpecializeInspect using (Decision; yes; no)
import Wall1.ConsumerSyntax as K
import Wall1.ConsumerReplay as C
open import Wall1.TransportJoin using (_≈_; join; unique; append; inside; via; back; forward)

private variable
  V : Set
  a b t s : Tree
  x y z : KTm V

-- First compute both branches. If the second is the constructor,
-- one more step exposes the first. Otherwise the fork remains.
combine : Tree → Tree → Tree
combine a point = a
combine a hole = fork a hole
combine a (fork b c) = fork a (fork b c)

normalize : Tree → Tree
normalize point = point
normalize hole = hole
normalize (fork a b) = combine (normalize a) (normalize b)

private
  finish : (a b : Tree) (x : KTm V) →
           K.Steps K.plus-compute (op (eval a x) (eval b x)) (eval (combine a b) x)
  finish a point x = K.more (K.compute refl) K.done
  finish a hole x = K.done
  finish a (fork b c) x = K.done

-- This direction works even at arbitrary raw, possibly reducible x.
reaches : (t : Tree) (x : KTm V) →
          K.Steps K.plus-compute (eval t x) (eval (normalize t) x)
reaches hole x = K.done
reaches point x = K.done
reaches (fork a b) x = append (inside (λ h → K.ap₁ (K.ap₂ h)) (reaches a x))
  (append (inside K.ap₂ (reaches b x)) (finish (normalize a) (normalize b) x))

closed : (t : Tree) → K.Steps K.plus-compute (eval {V} t k-unit) k-unit
closed hole = K.done
closed point = K.done
closed (fork a b) = append (inside K.ap₂ (closed b)) (K.more (K.compute refl) (closed a))

private
  stuck : C.Normal K.plus-compute x → C.Normal K.plus-compute y →
          (y ≡ k-unit → K.Empty) → C.Normal K.plus-compute (op x y)
  stuck p q h (K.compute _) = h refl
  stuck p q h (K.ap₁ (K.ap₁ (K.ap₁ ())))
  stuck p q h (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ()))))
  stuck p q h (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ ()))))
  stuck p q h (K.ap₁ (K.ap₂ e)) = p e
  stuck p q h (K.ap₂ e) = q e

  canonical : (a b : Tree) →
              C.Normal K.plus-compute (pat {V} a) → C.Normal K.plus-compute (pat {V} b) →
              C.Normal K.plus-compute (pat {V} (combine a b))
  canonical a point p q = p
  canonical a hole p q = stuck p q (λ ())
  canonical a (fork b c) p q = stuck p q (λ ())

clean : (t : Tree) → C.Normal K.plus-compute (pat {V} (normalize t))
clean hole ()
clean point ()
clean (fork a b) = canonical (normalize a) (normalize b) (clean a) (clean b)

idempotent : (t : Tree) → normalize (normalize t) ≡ normalize t
idempotent t = sym (faithful {V = K.Empty} _ _
  (C.stays (clean t) (reaches (normalize t) (k-var bound))))

private
  retain : Live a → (b : Tree) → Live (combine a b)
  retain p point = p
  retain p hole = left p
  retain p (fork b c) = left p

  retain-right : (a : Tree) → Live b → Live (combine a b)
  retain-right a root = right root
  retain-right a (left h) = right (left h)
  retain-right a (right h) = right (right h)

live : Live t → Live (normalize t)
live root = root
live (left {s = s} h) = retain (live h) (normalize s)
live (right {t = t} h) = retain-right (normalize t) (live h)

collapse : Builds point t → normalize t ≡ point
collapse copy = refl
collapse const = refl
collapse (node p q) = cong₂ combine (collapse p) (collapse q)

live-head : Live t → normalize t ≡ point → K.Empty
live-head h p = impossible (live h) p
  where
  impossible : ∀ {a} → Live a → a ≡ point → K.Empty
  impossible () refl

only-ground : normalize t ≡ point → Builds point t
only-ground {t} h with classify t
... | ground p = p
... | open-path d with live-head d h
... | ()

closing : (t : Tree) → normalize (t [ point ]) ≡ point
closing point = refl
closing hole = refl
closing (fork a b) = cong₂ combine (closing a) (closing b)

private
  distribute : (a b : Tree) → Live t →
               (combine a b [ t ]) ≡ combine (a [ t ]) (b [ t ])
  distribute a point d = refl
  distribute a hole root = refl
  distribute a hole (left d) = refl
  distribute a hole (right d) = refl
  distribute a (fork b c) d = refl

-- A live replacement cannot turn a previously blocked right branch
-- into the constructor. It suffices to normalize the two trees once.
plug-live : (t : Tree) → Live s →
            normalize (t [ s ]) ≡ (normalize t [ normalize s ])
plug-live hole d = refl
plug-live point d = refl
plug-live (fork a b) d =
  trans (cong₂ combine (plug-live a d) (plug-live b d))
        (sym (distribute (normalize a) (normalize b) (live d)))

-- Ground replacements can create fresh redexes at the boundary.
plug-ground : (t : Tree) → Builds point s → normalize (t [ s ]) ≡ point
plug-ground hole h = collapse h
plug-ground point h = refl
plug-ground (fork a b) h = cong₂ combine (plug-ground a h) (plug-ground b h)

-- The classification holds for the full strengthened comparison,
-- even when an alleged conversion detours through arbitrary terms.
agrees : ∀ t s → pat {V} t ≈ pat s → normalize t ≡ normalize s
agrees t s h = faithful _ _ (unique (clean t) (clean s)
  (via (back (forward (reaches t (k-var bound)))) (via h (forward (reaches s (k-var bound))))))

-- One open comparison determines every instance at any raw argument.
instances : ∀ t s → normalize t ≡ normalize s → (x : KTm V) → eval t x ≈ eval s x
instances t s h x = via (forward (reaches t x)) (via (eq (cong (λ c → eval c x) h))
                                                    (back (forward (reaches s x))))
  where
  eq : ∀ {a b : KTm _} → a ≡ b → a ≈ b
  eq refl = join _ K.done K.done

realizes : ∀ t s → normalize t ≡ normalize s → pat {V} t ≈ pat s
realizes t s h = instances t s h (k-var bound)

decide : ∀ t s → Decision (pat {V} t ≈ pat s)
decide t s with equal (normalize t) (normalize s)
... | yes h = yes (realizes t s h)
... | no f = no (λ q → f (agrees t s q))

different : pat {V} (fork point hole) ≈ pat (fork hole hole) → K.Empty
different h with agrees (fork point hole) (fork hole hole) h
... | ()
