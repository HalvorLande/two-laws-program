{-# OPTIONS --safe --without-K #-}

module Wall1.ForkViewSeparation where

-- Equal information on a whole test family does not supply a raw
-- post-substitution. The obstruction is visible even at a single
-- nonfrozen occurrence, however deeply nested in this chain.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ForkView
open import Wall1.ForkViewActual using (Change; specialize; module Observe; read-start)
open import Wall1.ForkTree using (Tree; hole; point; fork; _[_]; Builds; node; copy; const)
open import Wall1.ForkFactor as F using (Slot; P; m; assign; family; Factor; construct)
open import Wall1.SpecializeMaps as M using (image; normal)
open import Wall1.SpecializeDiamond as D using (Normal; _≈_; same; forward; via; by-eq)
open import Wall1.SpecializeChain using (redex; expose; peel; normal-call)
open import Wall1.SpecializeFiber using (spell)
open import Wall1.SpecializeMaps using (apps)
open import Wall1.ConsumerSyntax using (Empty)

s t w : Tree
s = hole
t = fork point hole
w = fork t t

s-to-t : Factor s t
s-to-t = construct (node const copy)

t-to-w : Factor t w
t-to-w = construct (node copy copy)

private
  impossible : Builds t s → Empty
  impossible ()

no-factor : Factor t s → Empty
no-factor f = impossible (F.invert f)

probe : Tree → Change P (k-var m)
probe a = specialize (assign a) (image (family P a) (F.clean P a) same)
                     (image (k-var m) (λ ()) same) (λ { refl → refl })

private variable
  n : Nat

module Words (r : Profile) where
  module S = Observe r (λ ()) (probe s)
  module T = Observe r (λ ()) (probe t)
  module W = Observe r (λ ()) (probe w)

  same-plan : (n : Nat) → T.plan n ≡ S.plan n
  same-plan n = refl

  to-s : (x y : Word r n) → T.result x ≡ T.result y → S.result x ≡ S.result y
  to-s x y e = S.forward x y (T.backward x y e)

  to-t : (x y : Word r n) → S.result x ≡ S.result y → T.result x ≡ T.result y
  to-t x y e = T.forward x y (S.backward x y e)

  decoder : Nat → KTm Slot → KTm Slot
  decoder n a = S.result (read-start r n a)

  works : (x : Word r n) → decoder n (T.result x) ≡ S.result x
  works x = trans (cong S.result (T.read-result x)) (S.render x)

  -- Positive controls for actual starts, via the factors on P and m.
  send-s : (x : Word r n) → subst (fst s-to-t) (S.result x) ≈ T.result x
  send-s x = via (D.move (fst s-to-t) (D.back (M.correct (S.A.start x))))
    (via (F.carry s t _ (snd s-to-t) (S.A.F.build x (k-var m))) (M.correct (T.A.start x)))

  send-t : (x : Word r n) → subst (fst t-to-w) (T.result x) ≈ W.result x
  send-t x = via (D.move (fst t-to-w) (D.back (M.correct (T.A.start x))))
    (via (F.carry t w _ (snd t-to-w) (T.A.F.build x (k-var m))) (M.correct (W.A.start x)))

-- A frozen letter applies the tree to the point, a moving one
-- retains the argument. The bare direct spelling also retains it.
index : ∀ {r} → Tree → Digit r → Tree
index a hold = a [ point ]
index a move = a
index a raw = a

module At (a : Tree) (r : Profile) = Observe r (λ ()) (probe a)

result : (a : Tree) (r : Profile) → Word r n → KTm Slot
result a r = At.result a r

Spells : Tree → Set
Spells a = ∀ r {n} (d : Digit r) (x : Word r n) →
  result a r (d ∷ x) ≡ redex (family P (index a d)) (result a r x)

private
  unit : ∀ a → (a [ hole ]) ≡ a
  unit hole = refl
  unit point = refl
  unit (fork a b) = cong₂ fork (unit a) (unit b)

  letter : ∀ {r} (a : Tree) (d : Digit r) → subst (assign a) (spell P d) ≈ family P (index a d)
  letter a raw = same
  letter a move = via (F.substitute hole a P) (by-eq (cong (family P) (unit a)))
  letter a hold = F.substitute point a P

-- This includes the case in which a contains no hole.
spells : (a : Tree) → Spells a
spells a r d x = D.unique (normal (At.A.start a r (d ∷ x)))
  (normal-call (F.clean P (index a d)) (normal (At.A.start a r x)))
  (via (D.back (At.A.correct-image a r (d ∷ x)))
       (apps (apps (apps same (letter a d)) (At.A.correct-image a r x)) same))

s-spells : Spells s
s-spells = spells s

t-spells : Spells t
t-spells = spells t

data Frozen {r : Profile} : ∀ {n} → Word r n → Set where
  done : Frozen []
  next : ∀ {n} {x : Word r n} → Frozen x → Frozen (hold ∷ x)

private
  closed : ∀ a b → ((a [ point ]) [ b ]) ≡ (a [ point ])
  closed hole b = refl
  closed point b = refl
  closed (fork a c) b = cong₂ fork (closed a b) (closed c b)

  project : ∀ {p q x y : KTm Slot} → Normal (redex q y) → redex p x ≈ redex q y →
            Σ (p ≈ q) (λ _ → x ≈ y)
  project e h with peel e (D.back h)
  ... | expose a b = forward a , forward b

  cast : ∀ {a b : KTm Slot} → a ≡ b → Normal a → Normal b
  cast refl h = h

  head-held : ∀ {r} {a b : Tree} → (Factor a b → Empty) → (d : Digit r) →
              (σ : Sub Slot Slot) → subst σ (family P (index a d)) ≈ family P (index b d) →
              d ≡ hold
  head-held f hold σ e = refl
  head-held {a = a} {b} f move σ e with f (construct (F.necessary σ P P a b e))
  ... | ()
  head-held {a = a} {b} f raw σ e with f (construct (F.necessary σ P P a b e))
  ... | ()

module Separate (a b : Tree) (ka : Spells a) (kb : Spells b)
                (no : Factor a b → Empty) (r : Profile) where
  Sends : Sub Slot Slot → Word r n → Set
  Sends σ x = subst σ (result a r x) ≈ result b r x

  -- No normality or typing requirement on σ is needed.
  only-held : (σ : Sub Slot Slot) (x : Word r n) → Sends σ x → Frozen x
  only-held σ [] e = done
  only-held σ (d ∷ x) e = extend (head-held no d σ (fst both)) (only-held σ x (snd both))
    where
    both : Σ (subst σ (family P (index a d)) ≈ family P (index b d)) (λ _ → Sends σ x)
    both = project {p = subst σ (family P (index a d))} {q = family P (index b d)}
      {x = subst σ (result a r x)} {y = result b r x}
      (cast (kb r d x) (normal (At.A.start b r (d ∷ x))))
      (via (by-eq (cong (subst σ) (sym (ka r d x)))) (via e (by-eq (kb r d x))))

    extend : d ≡ hold → Frozen x → Frozen (d ∷ x)
    extend refl f = next f

  -- One map works simultaneously for every length of frozen chain.
  post : Sub Slot Slot
  post = assign (b [ point ])

  private
    pin : subst post (family P (a [ point ])) ≈ family P (b [ point ])
    pin = via (by-eq (F.change post P (a [ point ])))
      (via (F.substitute (a [ point ]) (b [ point ]) P)
           (by-eq (cong (family P) (closed b (a [ point ])))))

  all-held : (x : Word r n) → Frozen x → Sends post x
  all-held [] done = same
  all-held (hold ∷ x) (next h) =
    via (by-eq (cong (subst post) (ka r hold x)))
      (via (apps (apps (apps same pin) (all-held x h)) same) (by-eq (sym (kb r hold x))))

  no-move : (σ : Sub Slot Slot) (x : Word r n) → Sends σ (move ∷ x) → Empty
  no-move σ x e = abort (only-held σ (move ∷ x) e)
    where
    abort : Frozen (move ∷ x) → Empty
    abort ()

module Reverse = Separate t s t-spells s-spells no-factor

-- A single moving step already tests the factor on both entries,
-- preserving the witnessing substitution itself. Conversely that
-- factor sends every start at every length, even of the other profile.
module Single (a b : Tree) (r : Profile) where
  Sends : Sub Slot Slot → Word r n → Set
  Sends σ x = subst σ (result a r x) ≈ result b r x

  sends-all : (σ : Sub Slot Slot) → (σ ∘s assign a) M.≃ assign b →
              (x : Word r n) → Sends σ x
  sends-all σ e x = via (D.move σ (D.back (At.A.correct-image a r x)))
    (via (F.carry a b σ e (At.A.F.build a r x (k-var m))) (At.A.correct-image b r x))

  private
    parts : (σ : Sub Slot Slot) (d : Digit r) (x : Word r n) → Sends σ (d ∷ x) →
            Σ (subst σ (family P (index a d)) ≈ family P (index b d)) (λ _ → Sends σ x)
    parts σ d x e = project
      {p = subst σ (family P (index a d))} {q = family P (index b d)}
      {x = subst σ (result a r x)} {y = result b r x}
      (cast (spells b r d x) (normal (At.A.start b r (d ∷ x))))
      (via (by-eq (cong (subst σ) (sym (spells a r d x)))) (via e (by-eq (spells b r d x))))

    method : (σ : Sub Slot Slot) (x : Word r n) → Sends σ x → σ m ≈ k-var m
    method σ [] e = e
    method σ (d ∷ x) e = method σ x (snd (parts σ d x e))

    family-law : (σ : Sub Slot Slot) (x : Word r n) → Sends σ x → (Frozen x → Empty) →
                 subst σ (family P a) ≈ family P b
    family-law σ [] e f with f done
    ... | ()
    family-law σ (d ∷ x) e f = step d (fst pair) recurse
      where
      pair = parts σ d x e
      extend : d ≡ hold → Frozen x → Frozen (d ∷ x)
      extend refl k = next k
      recurse : d ≡ hold → subst σ (family P a) ≈ family P b
      recurse q = family-law σ x (snd pair) (λ k → f (extend q k))
      step : ∀ {ρ} (i : Digit ρ) → subst σ (family P (index a i)) ≈ family P (index b i) →
             (i ≡ hold → subst σ (family P a) ≈ family P b) → subst σ (family P a) ≈ family P b
      step move h _ = h
      step raw h _ = h
      step hold _ k = k refl

  reflects-any : (σ : Sub Slot Slot) (x : Word r n) → Sends σ x → (Frozen x → Empty) →
                 (σ ∘s assign a) M.≃ assign b
  reflects-any σ x e f = λ { P → family-law σ x e f ; m → method σ x e }

  reflects : (σ : Sub Slot Slot) → Sends σ (move ∷ []) → (σ ∘s assign a) M.≃ assign b
  reflects σ e = reflects-any σ (move ∷ []) e (λ ())

  Test : Set
  Test = Σ (Sub Slot Slot) λ σ → Sends σ (move ∷ [])

  to-factor : Test → Factor a b
  to-factor (σ , e) = σ , reflects σ e

  from-factor : Factor a b → Test
  from-factor (σ , e) = σ , sends-all σ e (move ∷ [])

module NoFactor (a b : Tree) = Separate a b (spells a) (spells b)
