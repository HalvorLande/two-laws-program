{-# OPTIONS --safe --without-K #-}

module Wall1.GenericHidden where

-- Both the future family Q(g(-)) and the open argument a may vary.
-- The input reveals only the index g[t[a]]. The required output is
-- g[s[a]]. No point observation g[t[*]] or method field is supplied.
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality using (cong; cong₂; trans; sym)
open import Wall1.ForkTree using (Tree; hole; point; fork; _[_]; Builds)
open import Wall1.ForkSyntax using (Live; root; left; right)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.GenericRight using (unit)
open import Wall1.GenericImage using (fixed)
open import Wall1.ConsumerSyntax using (Empty)

private variable
  t s a b c x y : Tree

input : Tree → Tree → Tree → Tree
input t g a = g [ t [ a ] ]

Agrees : Tree → Tree → Set
Agrees t s = ∀ g a h b → input t g a ≡ input t h b → input s g a ≡ input s h b

OnLive : Tree → Tree → Set
OnLive t s = ∀ g a h b → Live g → Live a → Live h → Live b →
              input t g a ≡ input t h b → input s g a ≡ input s h b

restrict : Agrees t s → OnLive t s
restrict k g a h b _ _ _ _ = k g a h b

same : Agrees t t
same _ _ _ _ p = p

private
  fst₁ : fork a b ≡ fork x y → a ≡ x
  fst₁ refl = refl

  snd₂ : fork a b ≡ fork x y → b ≡ y
  snd₂ refl = refl

  assoc : ∀ t a b → ((t [ a ]) [ b ]) ≡ (t [ a [ b ] ])
  assoc hole _ _ = refl
  assoc point _ _ = refl
  assoc (fork x y) a b = cong₂ fork (assoc x a b) (assoc y a b)

  chain : Live t → Live c → Live (t [ c ])
  chain root e = e
  chain (left d) e = left (chain d e)
  chain (right d) e = right (chain d e)

  -- If the pinned shapes agree, replacing the two sets of live
  -- leaves by any two forks detects every difference in their labels.
  shape : (t s : Tree) {a b x y : Tree} → (t [ point ]) ≡ (s [ point ]) →
          (t [ fork a b ]) ≡ (s [ fork x y ]) → t ≡ s
  shape hole hole _ _ = refl
  shape hole point _ ()
  shape hole (fork _ _) ()
  shape point hole _ ()
  shape point point _ _ = refl
  shape point (fork _ _) ()
  shape (fork _ _) hole ()
  shape (fork _ _) point ()
  shape (fork a b) (fork x y) p q = cong₂ fork
    (shape a x (fst₁ p) (fst₁ q)) (shape b y (snd₂ p) (snd₂ q))

-- A ground tree r gives two hidden choices yielding the same input.
-- The first uses the identity family at r, the second the constant
-- family t[r] at the point. The latter answer is still t[r].
ground-input : (t r : Tree) → (r [ t [ point ] ]) ≡ r →
               input t (t [ r ]) point ≡ input t hole r
ground-input t r k = trans (assoc t r (t [ point ])) (cong (λ z → t [ z ]) k)

ground-test : (t s r : Tree) → (∀ a → (r [ a ]) ≡ r) → Agrees t s →
              (t [ r ]) ≡ (s [ r ])
ground-test t s r k f = trans
  (sym (trans (assoc t r (s [ point ])) (cong (λ z → t [ z ]) (k _))))
  (f (t [ r ]) point hole r (ground-input t r (k _)))

double : Tree
double = fork point point

two-ground : Agrees t s → t ≡ s
two-ground {t} {s} f = shape t s
  (ground-test t s point (λ _ → refl) f)
  (ground-test t s double (λ _ → refl) f)

one-ground : (t [ point ]) ≡ (s [ point ]) → Agrees t s → t ≡ s
one-ground {t} {s} p f = shape t s p (ground-test t s double (λ _ → refl) f)

-- A sharper test uses no ground assignments for either hidden choice.
stem mirror : Tree
stem = fork point hole
mirror = fork hole point

-- The source inputs agree at (g,a)=(t[c],u) and (u,c[t]).
special : ∀ t s c → input s (t [ c ]) hole ≡ (t [ c [ s ] ])
special t s c = trans (cong (λ z → (t [ c ]) [ z ]) (unit s)) (assoc t c s)

collision : ∀ t c → input t (t [ c ]) hole ≡ input t hole (c [ t ])
collision t c = special t t c

-- Hence the outputs must be t[c[s]] and s[c[t]] and must agree.
cross : Live t → Live c → OnLive t s → (t [ c [ s ] ]) ≡ (s [ c [ t ] ])
cross {t} {c} {s} d e f = trans (sym (special t s c))
  (f (t [ c ]) hole hole (c [ t ]) (chain d e) root root (chain e d) (collision t c))

one-live : Live t → (t [ point ]) ≡ (s [ point ]) → OnLive t s → t ≡ s
one-live {t} {s} d p f = shape t s p (cross {c = stem} d (right root) f)

-- Without a prior shape equation, the two opposite live probes
-- suffice. At a disagreement between a leaf u and a fork, the stem
-- test fixes the fork's left branch at *. The mirror would require
-- that same branch to contain a non-point.
private
  apart : {A : Set} → Empty → A
  apart ()

  frozen : (a x : Tree) → (a [ stem [ x ] ]) ≡ point → (a [ mirror [ x ] ]) ≡ point
  frozen hole _ ()
  frozen point _ _ = refl
  frozen (fork _ _) _ ()

  detect : {x y : Tree} → (x ≡ point → Empty) → (y ≡ point → Empty) →
           (a b : Tree) → (a [ stem [ x ] ]) ≡ (b [ stem [ y ] ]) →
                          (a [ mirror [ x ] ]) ≡ (b [ mirror [ y ] ]) → a ≡ b
  detect _ _ hole hole _ _ = refl
  detect _ _ hole point ()
  detect {y = y} nx _ hole (fork b _) e f =
    apart (nx (trans (fst₁ f) (frozen b y (sym (fst₁ e)))))
  detect _ _ point hole ()
  detect _ _ point point _ _ = refl
  detect _ _ point (fork _ _) ()
  detect {x = x} _ ny (fork a _) hole e f =
    apart (ny (trans (sym (fst₁ f)) (frozen a x (fst₁ e))))
  detect _ _ (fork _ _) point ()
  detect nx ny (fork a b) (fork x y) e f = cong₂ fork
    (detect nx ny a x (fst₁ e) (fst₁ f)) (detect nx ny b y (snd₂ e) (snd₂ f))

  nonpoint : Live t → t ≡ point → Empty
  nonpoint () refl

  out : Live t → (t [ stem [ s ] ]) ≡ (s [ stem [ t ] ]) → s ≡ point → Empty
  out root () refl
  out (left _) () refl
  out (right _) () refl

two-live : Live t → OnLive t s → t ≡ s
two-live {t} {s} d f = detect {x = s} {y = t}
  (out d first) (nonpoint d) t s first (cross {c = mirror} d (left root) f)
  where
  first = cross {c = stem} d (right root) f

-- For ground t, switch which copy of t is supplied by the argument.
ground-live : Builds point t → OnLive t s → t ≡ s
ground-live {t} {s} h f = trans (sym (fixed h (s [ hole ]))) (trans (fst₁ e) (unit s))
  where
  e = f (fork t hole) hole (fork hole t) hole (right root) root (left root) root
    (cong₂ fork (trans (fixed h _) (sym (unit t))) (trans (unit t) (sym (fixed h _))))

only : OnLive t s → t ≡ s
only {t} f with classify t
... | open-path d = two-live d f
... | ground h = ground-live h f

-- Stock formulation. The family slot supplied to the staged query
-- is λx.P(g(x)), and its argument is a(u). An arbitrary reader of
-- the normal type may return any raw term convertible to the requested
-- query. No assumption is made on the shape or normality of its output.
module Stock where
  open import LawV2.GenericSubstitutionNaturality using (KTm; k-app; k-var)
  open import Wall1.ForkFactor using (action; family; substitute)
  open import Wall1.ForkTree using (pat; compose; inert)
  open import Wall1.SpecializeDiamond using (_≈_; Normal; via; back; by-eq) renaming (same to self)
  open import Wall1.SpecializeMaps using (apps)
  open import Wall1.GenericCall using (query)
  open import Wall1.GenericCallPaths using (Target; p₀; u; B; same-tree; same-type; apply-family)
  import Wall1.SpecializeInert as I
  import Wall1.ConsumerSyntax as K

  X = KTm Target

  request : Tree → Tree → Tree → X
  request t g a = k-app (action t (family p₀ g)) (pat a)

  show : Tree → X
  show x = query (B x)

  clean : ∀ x → Normal (show x)
  clean x (K.ap₁ ())
  clean x (K.ap₂ h) = I.inert-normal (inert x) h

  displays : ∀ t g a → request t g a ≈ show (input t g a)
  displays t g a = via (apps (substitute t g p₀) self)
    (via (apply-family p₀ (g [ t ]) (pat a))
      (by-eq (cong (k-app (k-var p₀)) (trans (compose (g [ t ]) a (k-var u))
           (cong pat (assoc g t a))))))

  Answers : Tree → Tree → (X → X) → Set
  Answers t s f = ∀ g a → Live g → Live a → f (show (input t g a)) ≈ request s g a

  forced : {f : X → X} → Answers t s f → t ≡ s
  forced {t} {s} {f} h = only {t} {s} check
    where
    answer : ∀ g a → Live g → Live a → f (show (input t g a)) ≈ show (input s g a)
    answer g a d e = via (h g a d e) (displays s g a)

    check : OnLive t s
    check g a i b d e j k eq = same-tree _ _
      (via (same-type _) (via (back (answer g a d e))
        (via (by-eq (cong (λ z → f (show z)) eq)) (answer i b j k))))

  unchanged : Answers t t (λ z → z)
  unchanged {t} g a _ _ = back (displays t g a)

-- Public form of the shape test for a fixed ground probe.
at-double : (t [ point ]) ≡ (s [ point ]) → (t [ double ]) ≡ (s [ double ]) → t ≡ s
at-double {t} {s} = shape t s
