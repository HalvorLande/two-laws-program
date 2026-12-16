{-# OPTIONS --safe --without-K #-}

module Wall1.ForkSyntax where

-- Substitution through a live tree reflects all equalities visible
-- through the one-hole wrapper. This is about raw stock conversion
-- with E opaque. No typing, normalization or permission to reissue
-- an authenticated receipt is inferred from a syntactic equality.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond hiding (single)
open import Wall1.ForkTree using (Tree; hole; fork; point; op; eval; pat; Builds; copy; const; node)
open import Wall1.ForkFactor using (Slot; P; m; assign; family; construct; carry)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeMaps as M
import Wall1.ForkLift as L

private variable
  V W : Set
  t s : Tree
  x y a b c : KTm V
  p q : V

-- Choose one occurrence of the hole. Other occurrences may reduce at
-- different speeds, so tracing an entire identical subtree would fail.
data Live : Tree → Set where
  root : Live hole
  left : Live t → Live (fork t s)
  right : Live s → Live (fork t s)

data Track {V : Set} : {t : Tree} → Live t → KTm V → KTm V → Set where
  here : ∀ {a} → Track root a a
  down₁ : ∀ {t s} {d : Live t} {a b c} → Track d a c → Track (left {s = s} d) (op a b) c
  down₂ : ∀ {t s} {d : Live s} {a b c} → Track d b c → Track (right {t = t} d) (op a b) c

private
  variable d : Live t

  path : (d : Live t) (x : KTm V) → Track d (eval t x) x
  path root x = here
  path (left d) x = down₁ (path d x)
  path (right d) x = down₂ (path d x)

  track-unique : Track d a x → Track d a y → x ≡ y
  track-unique here here = refl
  track-unique (down₁ h) (down₁ g) = track-unique h g
  track-unique (down₂ h) (down₂ g) = track-unique h g

  track-ren : (ρ : V → W) {a x : KTm V} → Track d a x → Track d (rename ρ a) (rename ρ x)
  track-ren ρ here = here
  track-ren ρ (down₁ h) = down₁ (track-ren ρ h)
  track-ren ρ (down₂ h) = down₂ (track-ren ρ h)

  track-sub : (σ : Sub V W) {a x : KTm V} → Track d a x → Track d (subst σ a) (subst σ x)
  track-sub σ here = here
  track-sub σ (down₁ h) = down₁ (track-sub σ h)
  track-sub σ (down₂ h) = down₂ (track-sub σ h)

  follow : Track d a x → a ⇒ b → Σ _ λ y → Σ (Track d b y) λ _ → x ⇒ y
  follow here step′ = _ , here , step′
  follow (down₁ h) (app (app (app glob (lam unitTy unitTy)) u) v) with follow h u
  ... | _ , q′ , r = _ , down₁ q′ , r
  follow (down₂ h) (app (app (app glob (lam unitTy unitTy)) u) v) with follow h v
  ... | _ , q′ , r = _ , down₂ q′ , r

  infix 4 _≠_
  _≠_ : V → V → Set
  i ≠ j = i ≡ j → K.Empty

  absurd : {A : Set} → K.Empty → A
  absurd ()

  inj-free : {i j : V} → free i ≡ free j → i ≡ j
  inj-free refl = refl

-- The distinguished P can occur only applied to an argument having
-- this path. A binder sends P to free P. Other variables, including
-- the method m, remain ordinary variables.
module Along {t : Tree} (d : Live t) where
  data Reads {V : Set} (p : V) : KTm V → KTm V → Set where
    v : ∀ {i} → i ≠ p → Reads p (k-var i) (k-var i)
    top : ∀ {i} → Reads p (k-sort i) (k-sort i)
    g : ∀ {i} → Reads p (k-global i) (k-global i)
    base : Reads p k-unit k-unit
    unit : Reads p k-unit-ty k-unit-ty
    use : ∀ {i a b c} → i ≡ p → Track d a b → Reads p b c →
          Reads p (k-app (k-var i) a) (k-app (k-var i) c)
    fun : ∀ {A B a b} → Reads p A B → Reads (free p) a b → Reads p (k-pi A a) (k-pi B b)
    sum : ∀ {A B a b} → Reads p A B → Reads (free p) a b → Reads p (k-sigma A a) (k-sigma B b)
    fn : ∀ {A B a b} → Reads p A B → Reads (free p) a b → Reads p (k-lam A a) (k-lam B b)
    ap : ∀ {f h a b} → Reads p f h → Reads p a b → Reads p (k-app f a) (k-app h b)
    mk : ∀ {A B a b x y} → Reads p A B → Reads p a b → Reads p x y →
         Reads p (k-pair A a x) (k-pair B b y)
    fst′ : ∀ {a b} → Reads p a b → Reads p (k-fst a) (k-fst b)
    snd′ : ∀ {a b} → Reads p a b → Reads p (k-snd a) (k-snd b)

  single : Reads p a x → Reads p a y → x ≡ y
  single (v _) (v _) = refl
  single top top = refl
  single g g = refl
  single base base = refl
  single unit unit = refl
  single (use _ h r) (use _ h′ r′) with track-unique h h′
  ... | refl = cong (k-app (k-var _)) (single r r′)
  single (use e _ _) (ap (v f) _) = absurd (f e)
  single (ap (v f) _) (use e _ _) = absurd (f e)
  single (fun h j) (fun l n) = cong₂ k-pi (single h l) (single j n)
  single (sum h j) (sum l n) = cong₂ k-sigma (single h l) (single j n)
  single (fn h j) (fn l n) = cong₂ k-lam (single h l) (single j n)
  single (ap h j) (ap l n) = cong₂ k-app (single h l) (single j n)
  single (mk h j k) (mk l n o) = cong₃ k-pair (single h l) (single j n) (single k o)
  single (fst′ h) (fst′ j) = cong k-fst (single h j)
  single (snd′ h) (snd′ j) = cong k-snd (single h j)

  -- Only p needs to stay separate. Other free variables may coalesce.
  Fresh : (V → W) → V → Set
  Fresh ρ p = ∀ {i} → ρ i ≡ ρ p → i ≡ p

  private
    raised : {ρ : V → W} {p : V} → Fresh ρ p → Fresh (lift-ren ρ) (free p)
    raised f {bound} ()
    raised f {free x} e = cong free (f (inj-free e))

  ren-read : (ρ : V → W) {p : V} {a b : KTm V} → Fresh ρ p →
             Reads p a b → Reads (ρ p) (rename ρ a) (rename ρ b)
  ren-read ρ f (v neq) = v (λ e → neq (f e))
  ren-read ρ f top = top
  ren-read ρ f g = g
  ren-read ρ f base = base
  ren-read ρ f unit = unit
  ren-read ρ f (use e h j) = use (cong ρ e) (track-ren ρ h) (ren-read ρ f j)
  ren-read ρ f (fun h j) = fun (ren-read ρ f h) (ren-read _ (raised {ρ = ρ} f) j)
  ren-read ρ f (sum h j) = sum (ren-read ρ f h) (ren-read _ (raised {ρ = ρ} f) j)
  ren-read ρ f (fn h j) = fn (ren-read ρ f h) (ren-read _ (raised {ρ = ρ} f) j)
  ren-read ρ f (ap h j) = ap (ren-read ρ f h) (ren-read ρ f j)
  ren-read ρ f (mk h j k) = mk (ren-read ρ f h) (ren-read ρ f j) (ren-read ρ f k)
  ren-read ρ f (fst′ h) = fst′ (ren-read ρ f h)
  ren-read ρ f (snd′ h) = snd′ (ren-read ρ f h)

  record Maps {V W : Set} (p : V) (q : W) (σ τ : Sub V W) : Set where
    constructor maps
    field
      src : σ p ≡ k-var q
      dst : τ p ≡ k-var q
      other : ∀ i → i ≠ p → Reads q (σ i) (τ i)

  open Maps

  lifted : ∀ {V W} {p : V} {q : W} {σ τ : Sub V W} →
           Maps p q σ τ → Maps (free p) (free q) (lift-sub σ) (lift-sub τ)
  lifted e = maps (cong (rename free) (src e)) (cong (rename free) (dst e))
    λ { bound _ → v (λ ())
      ; (free i) f → ren-read free inj-free (other e i (λ u → f (cong free u))) }

  mapped : ∀ {V W} {p : V} {q : W} {σ τ : Sub V W} {a b : KTm V} →
           Maps p q σ τ → Reads p a b → Reads q (subst σ a) (subst τ b)
  mapped e (v neq) = other e _ neq
  mapped e top = top
  mapped e g = g
  mapped e base = base
  mapped e unit = unit
  mapped {σ = σ} e (use refl h j) rewrite src e | dst e = use refl (track-sub σ h) (mapped e j)
  mapped e (fun h j) = fun (mapped e h) (mapped (lifted e) j)
  mapped e (sum h j) = sum (mapped e h) (mapped (lifted e) j)
  mapped e (fn h j) = fn (mapped e h) (mapped (lifted e) j)
  mapped e (ap h j) = ap (mapped e h) (mapped e j)
  mapped e (mk h j k) = mk (mapped e h) (mapped e j) (mapped e k)
  mapped e (fst′ h) = fst′ (mapped e h)
  mapped e (snd′ h) = snd′ (mapped e h)

  cut : {p : V} {a b : KTm V} {A B : KTm (Lift V)} →
        Reads p a b → Reads (free p) A B → Reads p (C.cut a A) (C.cut b B)
  cut {a = a} {b = b} e h = mapped {σ = C.one a} {τ = C.one b}
    (maps refl refl λ { bound _ → e ; (free i) f → v (λ eq → f (cong free eq)) }) h

  -- Arbitrary raw source variables, no distinguished-name assumption
  -- on the source. Only the images of the two lists must read across.
  under-binder : {σ τ : Sub V W} {p : W} →
                 (∀ i → Reads p (σ i) (τ i)) →
                 ∀ i → Reads (free p) (lift-sub σ i) (lift-sub τ i)
  under-binder e bound = v (λ ())
  under-binder e (free i) = ren-read free inj-free (e i)

  convert : (σ τ : Sub V W) {p : W} → (∀ i → Reads p (σ i) (τ i)) →
            (a : KTm V) → Reads p (subst σ a) (subst τ a)
  convert σ τ e (k-var i) = e i
  convert σ τ e (k-sort i) = top
  convert σ τ e (k-global i) = g
  convert σ τ e k-unit = base
  convert σ τ e k-unit-ty = unit
  convert σ τ e (k-pi A a) =
    fun (convert σ τ e A) (convert (lift-sub σ) (lift-sub τ) (under-binder e) a)
  convert σ τ e (k-sigma A a) =
    sum (convert σ τ e A) (convert (lift-sub σ) (lift-sub τ) (under-binder e) a)
  convert σ τ e (k-lam A a) =
    fn (convert σ τ e A) (convert (lift-sub σ) (lift-sub τ) (under-binder e) a)
  convert σ τ e (k-app a b) = ap (convert σ τ e a) (convert σ τ e b)
  convert σ τ e (k-pair A a b) = mk (convert σ τ e A) (convert σ τ e a) (convert σ τ e b)
  convert σ τ e (k-fst a) = fst′ (convert σ τ e a)
  convert σ τ e (k-snd a) = snd′ (convert σ τ e a)

  entry : ∀ i → Reads P (assign t i) (assign hole i)
  entry P = fn unit (use refl (path d (k-var bound)) (v (λ ())))
  entry m = v (λ ())

  initial : (a : KTm Slot) → Reads P (subst (assign t) a) (subst (assign hole) a)
  initial = convert (assign t) (assign hole) entry

  simulate : Reads p a x → a ⇒ b → Σ _ λ y → Σ (Reads p b y) λ _ → x ⇒ y
  simulate (v f) var = _ , v f , var
  simulate top sort = _ , top , sort
  simulate g glob = _ , g , glob
  simulate base star = _ , base , star
  simulate unit unitTy = _ , unit , unitTy
  simulate (use e h r) (app var k) with follow h k
  ... | _ , h′ , k′ with simulate r k′
  ...   | _ , r′ , s′ = _ , use e h′ r′ , app var s′
  simulate (fun h j) (pi u w) with simulate h u | simulate j w
  ... | _ , a′ , l | _ , b′ , n = _ , fun a′ b′ , pi l n
  simulate (sum h j) (sig u w) with simulate h u | simulate j w
  ... | _ , a′ , l | _ , b′ , n = _ , sum a′ b′ , sig l n
  simulate (fn h j) (lam u w) with simulate h u | simulate j w
  ... | _ , a′ , l | _ , b′ , n = _ , fn a′ b′ , lam l n
  simulate (ap h j) (app u w) with simulate h u | simulate j w
  ... | _ , a′ , l | _ , b′ , n = _ , ap a′ b′ , app l n
  simulate (mk h j k) (pair u w z) with simulate h u | simulate j w | simulate k z
  ... | _ , a′ , l | _ , b′ , n | _ , c′ , o = _ , mk a′ b′ c′ , pair l n o
  simulate (fst′ h) (first j) with simulate h j
  ... | _ , h′ , j′ = _ , fst′ h′ , first j′
  simulate (snd′ h) (second j) with simulate h j
  ... | _ , h′ , j′ = _ , snd′ h′ , second j′
  simulate (ap (fn _ r) h) (beta k j) with simulate r k | simulate h j
  ... | _ , u , u′ | _ , v′ , v″ = _ , cut v′ u , beta u′ v″
  simulate (fst′ (mk _ r _)) (fstβ k) with simulate r k
  ... | _ , u , k′ = _ , u , fstβ k′
  simulate (snd′ (mk _ _ r)) (sndβ k) with simulate r k
  ... | _ , u , k′ = _ , u , sndβ k′

  through : Reads p a x → a ↠ b → Σ _ λ y → Σ (Reads p b y) λ _ → x ↠ y
  through r stop = _ , r , stop
  through r (step h ss) with simulate r h
  ... | _ , r′ , s′ with through r′ ss
  ...   | _ , r″ , ss′ = _ , r″ , step s′ ss′

  reflect : Reads p a x → Reads p b y → a ≈ b → x ≈ y
  reflect h k (meet _ m₁ m₂) with through h m₁ | through k m₂
  ... | _ , u , l | _ , v′ , r with single u v′
  ...   | refl = meet _ l r

Kernel : Tree → KTm Slot → KTm Slot → Set
Kernel t x y = subst (assign t) x ≈ subst (assign t) y

to-hole : Live t → (x y : KTm Slot) → Kernel t x y → Kernel hole x y
to-hole d x y = Along.reflect d (Along.initial d x) (Along.initial d y)

build : ∀ s → Builds hole s
build hole = copy
build point = const
build (fork s t) = node (build s) (build t)

from-hole : (s : Tree) (x y : KTm Slot) → Kernel hole x y → Kernel s x y
from-hole s x y e with construct (build s)
... | σ , h = via (back (carry hole s σ h x)) (via (move σ e) (carry hole s σ h y))

-- Hence any two live assignments have the same kernel, even when
-- no raw substitution between them exists in either direction.
transfer : Live t → (s : Tree) (x y : KTm Slot) → Kernel t x y → Kernel s x y
transfer d s x y e = from-hole s x y (to-hole d x y e)

-- Total readback on syntax. No reduction search, source term,
-- reduction trace, or proof of well-formedness is supplied as data.
-- Off the image (and its forward reducts) the result is unspecified.
private
  pick : Live t → KTm V → KTm V
  pick root x = x
  pick (left d) (k-app (k-app _ a) _) = pick d a
  pick (right d) (k-app _ b) = pick d b
  pick _ _ = k-unit

  up-test : (V → Bool) → Lift V → Bool
  up-test f bound = false
  up-test f (free x) = f x

  bare : (V → Bool) → KTm V → Bool
  bare f (k-var i) = f i
  bare f _ = false

  Identifies : (V → Bool) → V → Set
  Identifies f p = Σ (f p ≡ true) λ _ → ∀ i → i ≠ p → f i ≡ false

  up-id : {f : V → Bool} {p : V} →
          Identifies f p → Identifies (up-test f) (free p)
  up-id e = fst e , λ { bound _ → refl ; (free i) n → snd e i (λ u → n (cong free u)) }

module Decode {t : Tree} (d : Live t) where
  open Along d

  private
    select : Bool → KTm V → KTm V
    select true x = pick d x
    select false x = x

  read : (V → Bool) → KTm V → KTm V
  read f (k-sort i) = k-sort i
  read f (k-var i) = k-var i
  read f (k-global i) = k-global i
  read f k-unit = k-unit
  read f k-unit-ty = k-unit-ty
  read f (k-pi A b) = k-pi (read f A) (read (up-test f) b)
  read f (k-sigma A b) = k-sigma (read f A) (read (up-test f) b)
  read f (k-lam A b) = k-lam (read f A) (read (up-test f) b)
  read f (k-app h a) = k-app (read f h) (select (bare f h) (read f a))
  read f (k-pair A a b) = k-pair (read f A) (read f a) (read f b)
  read f (k-fst a) = k-fst (read f a)
  read f (k-snd a) = k-snd (read f a)

  private
    seek : (f : V → Bool) {a b : KTm V} {s : Tree} {h : Live s} →
           Track h a b → pick h (read f a) ≡ read f b
    seek f here = refl
    seek f (down₁ h) = seek f h
    seek f (down₂ h) = seek f h

    ordinary : {f : V → Bool} {p : V} {a b : KTm V} →
               Identifies f p → Reads p a b → bare f a ≡ false
    ordinary e (v n) = snd e _ n
    ordinary e top = refl
    ordinary e g = refl
    ordinary e unit = refl
    ordinary e base = refl
    ordinary e (use _ _ _) = refl
    ordinary e (fun _ _) = refl
    ordinary e (sum _ _) = refl
    ordinary e (fn _ _) = refl
    ordinary e (ap _ _) = refl
    ordinary e (mk _ _ _) = refl
    ordinary e (fst′ _) = refl
    ordinary e (snd′ _) = refl

  correct : (f : V → Bool) {p : V} {a b : KTm V} →
            Identifies f p → Reads p a b → read f a ≡ b
  correct f e (v _) = refl
  correct f e top = refl
  correct f e g = refl
  correct f e base = refl
  correct f e unit = refl
  correct f e (use refl h j) rewrite fst e | seek f h = cong (k-app (k-var _)) (correct f e j)
  correct f e (fun h j) = cong₂ k-pi (correct f e h) (correct _ (up-id e) j)
  correct f e (sum h j) = cong₂ k-sigma (correct f e h) (correct _ (up-id e) j)
  correct f e (fn h j) = cong₂ k-lam (correct f e h) (correct _ (up-id e) j)
  correct f e (ap h j) rewrite ordinary {f = f} e h = cong₂ k-app (correct f e h) (correct f e j)
  correct f e (mk h j k) = cong₃ k-pair (correct f e h) (correct f e j) (correct f e k)
  correct f e (fst′ h) = cong k-fst (correct f e h)
  correct f e (snd′ h) = cong k-snd (correct f e h)

  reduct : (f : V → Bool) {p : V} {a b x : KTm V} →
           Identifies f p → Reads p a x → a ↠ b → x ↠ read f b
  reduct f e h k with through h k
  ... | _ , u , l with correct f e u
  ...   | refl = l

private
  is-P : Slot → Bool
  is-P P = true
  is-P m = false

  marks-P : Identifies is-P P
  marks-P = refl , λ { P n → absurd (n refl) ; m _ → refl }

  post : Tree → Sub Slot Slot
  post s = fst (construct (build s))

  post-correct : (s : Tree) → (post s ∘s assign hole) M.≃ assign s
  post-correct s = snd (construct (build s))

readback : Live t → KTm Slot → KTm Slot
readback d = Decode.read d is-P

readback-reduct : (d : Live t) (x z : KTm Slot) →
  subst (assign t) x ↠ z → subst (assign hole) x ↠ readback d z
readback-reduct d x z = Decode.reduct d is-P marks-P (Along.initial d x)

-- A term-level algorithm for the forward image. It need not respect
-- conversion on unrelated inputs, nor does it act by a substitution.
recover : Live t → Tree → KTm Slot → KTm Slot
recover d s z = subst (post s) (readback d z)

recover-reduct : (d : Live t) (s : Tree) (x z : KTm Slot) →
  subst (assign t) x ↠ z → recover d s z ≈ subst (assign s) x
recover-reduct d s x z h = via
  (move (post s) (back (forward (readback-reduct d x z h))))
  (carry hole s (post s) (post-correct s) x)

recover-normal : (d : Live t) (s : Tree) (x z : KTm Slot) →
  Normal z → subst (assign t) x ≈ z → recover d s z ≈ subst (assign s) x
recover-normal d s x z n e = recover-reduct d s x z (L.to-normal n e)

-- Even with a further fresh variable. This covers forward reducts of
-- assigned terms only. It promises no commuting square on all inputs.
recover-open : Live t → Tree → KTm (Lift Slot) → KTm (Lift Slot)
recover-open d s z = subst (lift-sub (post s)) (Decode.read d (up-test is-P) z)

recover-open-reduct : (d : Live t) (s : Tree) (x z : KTm (Lift Slot)) →
  subst (lift-sub (assign t)) x ↠ z → recover-open d s z ≈ subst (lift-sub (assign s)) x
recover-open-reduct {t} d s x z h = via
  (move (lift-sub (post s)) (back (forward (Decode.reduct d (up-test is-P)
    (up-id {f = is-P} marks-P) related h))))
  (via (by-eq (subst-comp (lift-sub (post s)) (lift-sub (assign hole)) x))
    (via (by-eq (subst-cong (lift-sub-comp (post s) (assign hole)) x))
         (M.replace (M.raised (post-correct s)) x)))
  where
  related : Along.Reads d (free P) (subst (lift-sub (assign t)) x)
                                 (subst (lift-sub (assign hole)) x)
  related = Along.convert d (lift-sub (assign t)) (lift-sub (assign hole))
    (Along.under-binder d {σ = assign t} {τ = assign hole} (Along.entry d)) x
