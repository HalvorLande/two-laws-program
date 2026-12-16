{-# OPTIONS --safe --without-K #-}

module Wall1.GenericTemplate where

-- A normal observation at the point lifts to a normal open body.
-- Its other observations will be synchronized against that same body.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond as D hiding (first; second)
open import Wall1.SpecializeMaps as M using (Image; image; normal; correct; nf; apps)
open import Wall1.ForkTree using (Tree; hole; point; fork; eval; op)
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeInert as I
import Wall1.CompositionSyntax as C
import Wall1.ForkLift as L
import Wall1.GenericCall as GC

private variable
  V W : Set
  a b : KTm V

form : Tree → KTm V → KTm V → KTm V
form t g a = k-app g (eval t a)

record Shared {V : Set} (t : Tree) (g a z₀ z₁ : KTm V) : Set where
  constructor share
  field
    body : KTm (Lift V)
    arg : KTm V
    clean : Normal body
    first : C.cut (eval t k-unit) body ≡ z₀
    second : C.cut (eval t arg) body ≡ z₁
    replay : ∀ s → C.cut (eval s arg) body ≈ form s g a

-- Any stock redex in a term remains a redex under substitution.
reflect : (σ : Sub V W) (a : KTm V) → Normal (subst σ a) → Normal a
reflect σ _ n K.beta = n K.beta
reflect σ _ n K.fstβ = n K.fstβ
reflect σ _ n K.sndβ = n K.sndβ
reflect σ (k-app f x) n (K.ap₁ h) = reflect σ f (λ e → n (K.ap₁ e)) h
reflect σ (k-app f x) n (K.ap₂ h) = reflect σ x (λ e → n (K.ap₂ e)) h
reflect σ (k-lam A t) n (K.lam₁ h) = reflect σ A (λ e → n (K.lam₁ e)) h
reflect σ (k-lam A t) n (K.lam₂ h) = reflect (lift-sub σ) t (λ e → n (K.lam₂ e)) h
reflect σ (k-pi A t) n (K.pi₁ h) = reflect σ A (λ e → n (K.pi₁ e)) h
reflect σ (k-pi A t) n (K.pi₂ h) = reflect (lift-sub σ) t (λ e → n (K.pi₂ e)) h
reflect σ (k-sigma A t) n (K.sum₁ h) = reflect σ A (λ e → n (K.sum₁ e)) h
reflect σ (k-sigma A t) n (K.sum₂ h) = reflect (lift-sub σ) t (λ e → n (K.sum₂ e)) h
reflect σ (k-pair A x y) n (K.pair₀ h) = reflect σ A (λ e → n (K.pair₀ e)) h
reflect σ (k-pair A x y) n (K.pair₁ h) = reflect σ x (λ e → n (K.pair₁ e)) h
reflect σ (k-pair A x y) n (K.pair₂ h) = reflect σ y (λ e → n (K.pair₂ e)) h
reflect σ (k-fst x) n (K.pr₁ h) = reflect σ x (λ e → n (K.pr₁ e)) h
reflect σ (k-snd x) n (K.pr₂ h) = reflect σ x (λ e → n (K.pr₂ e)) h

native : (t : Tree) → I.Inert a → I.Inert (eval t a)
native hole h = h
native point h = I.pt
native (fork l r) h = I.node (native l h) (native r h)

respect-tree : (t : Tree) → a ≈ b → eval t a ≈ eval t b
respect-tree hole h = h
respect-tree point h = same
respect-tree (fork l r) h = apps (apps same (respect-tree l h)) (respect-tree r h)

private
  quiet : I.Inert a → I.Quiet (C.one a)
  quiet h bound = h
  quiet h (free i) = I.name i

  start : KTm V → KTm (Lift V)
  start g = k-app (C.up g) (k-var bound)

  apply : (g x : KTm V) → C.cut x (start g) ≡ k-app g x
  apply g x = cong (λ f → k-app f x) (C.drop x g)

record Anchor {V : Set} (t : Tree) (g z : KTm V) : Set where
  constructor anchor
  field
    template : KTm (Lift V)
    clean : Normal template
    exposed : C.cut (eval t k-unit) template ≡ z
    law : ∀ x → C.cut x template ≈ k-app g x

lift-point : (t : Tree) (g : KTm V) (i : Image (form t g k-unit)) → Anchor t g (nf i)
lift-point t g i with L.pull-many (quiet (native t I.pt)) (start g)
  (L.to-normal (normal i) (via (by-eq (apply g (eval t k-unit))) (correct i)))
... | b , h , e = anchor b (reflect (C.one (eval t k-unit)) b (cast e (normal i))) e
  (λ x → via (move (C.one x) (back (forward h))) (by-eq (apply g x)))
  where
  cast : ∀ {x y : KTm _} → x ≡ y → Normal y → Normal x
  cast refl n = n

inert : (t : Tree) (g a : KTm V) → I.Inert a →
        (i : Image (form t g k-unit)) (j : Image (form t g a)) → Shared t g a (nf i) (nf j)
inert t g a h i j with lift-point t g i
... | anchor b n e law = share b a n e
  (unique (I.preserve (quiet (native t h)) b n) (normal j)
    (via (law (eval t a)) (correct j))) (λ s → law (eval s a))

-- Under a fork, an arbitrary argument is protected by E. It cannot
-- turn a variable occurrence in the normal body into an exposed
-- beta or projection redex. If a visible argument normalizes at
-- several positions, uniqueness synchronizes every copy.
private
 module Sync {V : Set} (a : KTm V) where
  private variable
    X Y : Set
    x y z : KTm X

  data Hit {A : Set} (f : KTm V → A) (y : A) : Set where
    fixed : (∀ b → f b ≡ y) → Hit f y
    seen : (i : Image a) → f (nf i) ≡ y → Hit f y

  map : ∀ {A B : Set} {f : KTm V → A} {u} (g : A → B) →
        Hit f u → Hit (g ∘ f) (g u)
  map g (fixed h) = fixed (λ x → cong g (h x))
  map g (seen i h) = seen i (cong g h)

  zip : ∀ {A B E : Set} {f : KTm V → A} {g : KTm V → B} {u v} (h : A → B → E) →
        Hit f u → Hit g v → Hit (λ x → h (f x) (g x)) (h u v)
  zip h (fixed p) (fixed q) = fixed (λ x → cong₂ h (p x) (q x))
  zip h (fixed p) (seen i q) = seen i (cong₂ h (p (nf i)) q)
  zip h (seen i p) (fixed q) = seen i (cong₂ h p (q (nf i)))
  zip {g = g} h (seen i p) (seen j q) =
    seen i (cong₂ h p (trans (cong g (M.equal same i j)) q))

  -- A protected replacement stays outside both introduction forms
  -- throughout reduction, including underneath newly entered binders.
  record Safe (f : KTm V → KTm X) (z : KTm X) : Set where
    constructor safe
    field
      no-lam : ∀ {u} → z ↠ u → I.Lambda u → K.Empty
      no-pair : ∀ {u} → z ↠ u → I.Pair u → K.Empty
      read : ∀ {u} → z ↠ u → Normal u → Hit f u
  open Safe

  later : ∀ {f : KTm V → KTm X} {x y} → Safe f x → x ⇒ y → Safe f y
  later h e = safe (λ p → no-lam h (step e p)) (λ p → no-pair h (step e p)) (λ p → read h (step e p))

  var-λ : ∀ {i : X} → I.Lambda (k-var i) → K.Empty
  var-λ ()
  var-π : ∀ {i : X} → I.Pair (k-var i) → K.Empty
  var-π ()
  app-λ : ∀ {i j : KTm X} → I.Lambda (k-app i j) → K.Empty
  app-λ ()
  app-π : ∀ {i j : KTm X} → I.Pair (k-app i j) → K.Empty
  app-π ()

  name : (i : X) → Safe (λ _ → k-var i) (k-var i)
  name i = safe n p r
    where
    stays : ∀ {u} → k-var i ↠ u → k-var i ≡ u
    stays stop = refl
    stays (step var h) = stays h
    n : ∀ {u} → k-var i ↠ u → I.Lambda u → K.Empty
    n h l rewrite sym (stays h) = var-λ l
    p : ∀ {u} → k-var i ↠ u → I.Pair u → K.Empty
    p h l rewrite sym (stays h) = var-π l
    r : ∀ {u} → k-var i ↠ u → Normal u → Hit (λ _ → k-var i) u
    r h _ = fixed (λ _ → stays h)

  lift-safe : ∀ {f : KTm V → KTm X} {z} → Safe f z → Safe (C.up ∘ f) (C.up z)
  lift-safe {X} {f} {z} h = safe n p r
    where
    wk : Sub X (Lift X)
    wk = k-var ∘ free
    fresh : I.Quiet wk
    fresh i = I.name _
    up-law : ∀ x → C.up x ≡ subst wk x
    up-law x = trans (cong C.up (sym (subst-id x))) (rename-subst-fusion free id-sub x)
    pull : ∀ {u} → C.up z ↠ u → Σ _ λ y → Σ (z ↠ y) λ _ → subst wk y ≡ u
    pull e = L.pull-many fresh z (transport (up-law z) e)
      where
      transport : ∀ {i j k : KTm (Lift X)} → i ≡ j → i ↠ k → j ↠ k
      transport refl q = q
    n : ∀ {u} → C.up z ↠ u → I.Lambda u → K.Empty
    n e l with pull e
    ... | y , q , refl = no-lam h q (I.old-lambda fresh y l)
    p : ∀ {u} → C.up z ↠ u → I.Pair u → K.Empty
    p e l with pull e
    ... | y , q , refl = no-pair h q (I.old-pair fresh y l)
    r : ∀ {u} → C.up z ↠ u → Normal u → Hit (C.up ∘ f) u
    r e norm with pull e
    ... | y , q , refl rewrite sym (up-law y) =
      map C.up (read h q (reflect wk y (cast (up-law y) norm)))
      where
      cast : ∀ {i j : KTm (Lift X)} → i ≡ j → Normal i → Normal j
      cast refl a = a

  forest : (t : Tree) → eval t a ↠ z → Normal z → Hit (eval t) z
  forest hole h n = seen (image _ n (forward h)) refl
  forest point h n = fixed (λ _ → unique (λ ()) n (forward h))
  forest (fork l r) h n with GC.unpack h
  ... | GC.show stop p q = zip op (forest l p (λ e → n (K.ap₁ (K.ap₂ e)))) (forest r q (λ e → n (K.ap₂ e)))
  ... | GC.show (step (lam unitTy unitTy) k) p q =
    finish k p q n
    where
    finish : ∀ {u v w : KTm V} → k-lam k-unit-ty k-unit-ty ↠ u → eval l a ↠ v → eval r a ↠ w →
             Normal (K.use u v w) → Hit (eval (fork l r)) (K.use u v w)
    finish stop p q n = zip op (forest l p (λ e → n (K.ap₁ (K.ap₂ e)))) (forest r q (λ e → n (K.ap₂ e)))
    finish (step (lam unitTy unitTy) e) = finish e

  protected : (l r : Tree) → Safe (eval (fork l r)) (eval (fork l r) a)
  protected l r = safe n p (forest (fork l r))
    where
    n : ∀ {u} → eval (fork l r) a ↠ u → I.Lambda u → K.Empty
    n h j with GC.unpack h
    ... | GC.show _ _ _ = app-λ j
    p : ∀ {u} → eval (fork l r) a ↠ u → I.Pair u → K.Empty
    p h j with GC.unpack h
    ... | GC.show _ _ _ = app-π j

  raise : (KTm V → Sub X Y) → KTm V → Sub (Lift X) (Lift Y)
  raise σ b = lift-sub (σ b)

  -- Each variable occurrence reduces independently before readback.
  data Fits {X Y : Set} (σ : KTm V → Sub X Y) : KTm X → KTm Y → Set where
    leaf : ∀ {i z} → Safe (λ x → σ x i) z → Fits σ (k-var i) z
    sort′ : ∀ {i} → Fits σ (k-sort i) (k-sort i)
    glob′ : ∀ {i} → Fits σ (k-global i) (k-global i)
    unit′ : Fits σ k-unit-ty k-unit-ty
    star′ : Fits σ k-unit k-unit
    pi′ : ∀ {A B x y} → Fits σ A B → Fits (raise σ) x y → Fits σ (k-pi A x) (k-pi B y)
    sum′ : ∀ {A B x y} → Fits σ A B → Fits (raise σ) x y → Fits σ (k-sigma A x) (k-sigma B y)
    fn : ∀ {A B x y} → Fits σ A B → Fits (raise σ) x y → Fits σ (k-lam A x) (k-lam B y)
    ap : ∀ {A B x y} → Fits σ A B → Fits σ x y → Fits σ (k-app A x) (k-app B y)
    mk : ∀ {T U x y p q} → Fits σ T U → Fits σ x y → Fits σ p q → Fits σ (k-pair T x p) (k-pair U y q)
    lft : ∀ {x y} → Fits σ x y → Fits σ (k-fst x) (k-fst y)
    rgt : ∀ {x y} → Fits σ x y → Fits σ (k-snd x) (k-snd y)

  Good : (KTm V → Sub X Y) → Set
  Good σ = ∀ i → Safe (λ b → σ b i) (σ a i)

  raised : ∀ {σ : KTm V → Sub X Y} → Good σ → Good (raise σ)
  raised h bound = name bound
  raised h (free i) = lift-safe (h i)

  initial : (σ : KTm V → Sub X Y) → Good σ → (b : KTm X) → Fits σ b (subst (σ a) b)
  initial σ h (k-var i) = leaf (h i)
  initial σ h (k-sort _) = sort′
  initial σ h (k-global _) = glob′
  initial σ h k-unit-ty = unit′
  initial σ h k-unit = star′
  initial σ h (k-pi A b) = pi′ (initial σ h A) (initial (raise σ) (raised h) b)
  initial σ h (k-sigma A b) = sum′ (initial σ h A) (initial (raise σ) (raised h) b)
  initial σ h (k-lam A b) = fn (initial σ h A) (initial (raise σ) (raised h) b)
  initial σ h (k-app f b) = ap (initial σ h f) (initial σ h b)
  initial σ h (k-pair T x y) = mk (initial σ h T) (initial σ h x) (initial σ h y)
  initial σ h (k-fst b) = lft (initial σ h b)
  initial σ h (k-snd b) = rgt (initial σ h b)

  absurd : ∀ {A : Set} → K.Empty → A
  absurd ()

  advance : ∀ {σ : KTm V → Sub X Y} {b x y} →
            Normal b → Fits σ b x → x ⇒ y → Fits σ b y
  advance n (leaf h) e = leaf (later h e)
  advance n sort′ sort = sort′
  advance n glob′ glob = glob′
  advance n unit′ unitTy = unit′
  advance n star′ star = star′
  advance n (fn h k) (lam e f) = fn (advance (λ q → n (K.lam₁ q)) h e) (advance (λ q → n (K.lam₂ q)) k f)
  advance n (pi′ h k) (pi e f) = pi′ (advance (λ q → n (K.pi₁ q)) h e) (advance (λ q → n (K.pi₂ q)) k f)
  advance n (sum′ h k) (sig e f) = sum′ (advance (λ q → n (K.sum₁ q)) h e) (advance (λ q → n (K.sum₂ q)) k f)
  advance n (ap h k) (app e f) = ap (advance (λ q → n (K.ap₁ q)) h e) (advance (λ q → n (K.ap₂ q)) k f)
  advance n (mk j h k) (pair d e f) = mk (advance (λ q → n (K.pair₀ q)) j d)
    (advance (λ q → n (K.pair₁ q)) h e) (advance (λ q → n (K.pair₂ q)) k f)
  advance n (lft h) (D.first e) = lft (advance (λ q → n (K.pr₁ q)) h e)
  advance n (rgt h) (D.second e) = rgt (advance (λ q → n (K.pr₂ q)) h e)
  advance n (ap (leaf h) _) (beta _ _) = absurd (no-lam h stop (I.lam _ _))
  advance n (ap (fn _ _) _) (beta _ _) = absurd (n K.beta)
  advance n (lft (leaf h)) (fstβ _) = absurd (no-pair h stop (I.pair _ _ _))
  advance n (lft (mk _ _ _)) (fstβ _) = absurd (n K.fstβ)
  advance n (rgt (leaf h)) (sndβ _) = absurd (no-pair h stop (I.pair _ _ _))
  advance n (rgt (mk _ _ _)) (sndβ _) = absurd (n K.sndβ)

  follow : ∀ {σ : KTm V → Sub X Y} {b x y} →
           Normal b → Fits σ b x → x ↠ y → Fits σ b y
  follow n p stop = p
  follow n p (step q h) = follow n (advance n p q) h

  finish : ∀ {σ : KTm V → Sub X Y} {b y} → Fits σ b y → Normal y →
           Hit (λ x → subst (σ x) b) y
  finish (leaf h) n = read h stop n
  finish sort′ n = fixed (λ _ → refl)
  finish glob′ n = fixed (λ _ → refl)
  finish unit′ n = fixed (λ _ → refl)
  finish star′ n = fixed (λ _ → refl)
  finish (fn h k) n = zip k-lam (finish h (λ q → n (K.lam₁ q))) (finish k (λ q → n (K.lam₂ q)))
  finish (pi′ h k) n = zip k-pi (finish h (λ q → n (K.pi₁ q))) (finish k (λ q → n (K.pi₂ q)))
  finish (sum′ h k) n = zip k-sigma (finish h (λ q → n (K.sum₁ q))) (finish k (λ q → n (K.sum₂ q)))
  finish (ap h k) n = zip k-app (finish h (λ q → n (K.ap₁ q))) (finish k (λ q → n (K.ap₂ q)))
  finish (mk j h k) n = zip (λ f x → f x)
    (zip k-pair (finish j (λ q → n (K.pair₀ q))) (finish h (λ q → n (K.pair₁ q))))
    (finish k (λ q → n (K.pair₂ q)))
  finish (lft h) n = map k-fst (finish h (λ q → n (K.pr₁ q)))
  finish (rgt h) n = map k-snd (finish h (λ q → n (K.pr₂ q)))

  align : (l r : Tree) (b : KTm (Lift V)) → Normal b → ∀ {z} →
          C.cut (eval (fork l r) a) b ≈ z → Normal z →
          Hit (λ x → C.cut (eval (fork l r) x) b) z
  align l r b n e nz = finish (follow n (initial σ ready b) (L.to-normal nz e)) nz
    where
    σ : KTm V → Sub (Lift V) V
    σ x = C.one (eval (fork l r) x)
    ready : Good σ
    ready bound = protected l r
    ready (free i) = name i

-- No normalization assumption on a. If no copy is visible, leave
-- it untouched. Otherwise use the one normal value read from the
-- surviving copies. In either case the chosen argument converts to a.
argument : (l r : Tree) (a : KTm V) (b : KTm (Lift V)) → Normal b → ∀ {z} →
           C.cut (eval (fork l r) a) b ≈ z → Normal z →
           Σ (KTm V) (λ x → Σ (a ≈ x) (λ _ → C.cut (eval (fork l r) x) b ≡ z))
argument l r a b n h nz with Sync.align a l r b n h nz
... | Sync.fixed k = a , same , k a
... | Sync.seen i e = nf i , correct i , e

forked : (l r : Tree) (g a : KTm V) →
         (i : Image (form (fork l r) g k-unit)) (j : Image (form (fork l r) g a)) →
         Shared (fork l r) g a (nf i) (nf j)
forked l r g a i j with lift-point (fork l r) g i
... | anchor b n e law with argument l r a b n (via (law (eval (fork l r) a)) (correct j)) (normal j)
... | x , h , k = share b x n e k
  (λ s → via (law (eval s x)) (apps same (respect-tree s (back h))))
