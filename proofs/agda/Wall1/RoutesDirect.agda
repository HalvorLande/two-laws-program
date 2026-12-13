{-# OPTIONS --safe --without-K #-}

module Wall1.RoutesDirect where

-- Directed dependent contractions at fixed Unit motives and scrutinees.
-- A step deletes just one call whose argument is literally the point.
-- There is no reduction inside a Unit expression in this graph.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using (⊥; sym; trans; cong)
open import Wall1.PointSyntax using (Tm; v; pt; rec; plug; same)
open import Wall1.SuffixSyntax
  using (Motive; More; here; old; lift; Expr; arg; call; Check; input; use; conv;
         _≃_; rid; via; inside; compute; sub; module Sub)

private
  variable X Y : Set
  void : {A : Set} → ⊥ → A
  void ()

infix 4 _⇒_ _⇒*_
infixr 5 _∷_
infixr 6 _++_

data _⇒_ {X Y : Set} : Expr X Y → Expr X Y → Set where
  hit : ∀ {A e} → call A e pt ⇒ e
  lift-step : ∀ {e f} (A : Motive X) (z : Tm X) → e ⇒ f → call A e z ⇒ call A f z

data _⇒*_ {X Y : Set} : Expr X Y → Expr X Y → Set where
  done : ∀ {e} → e ⇒* e
  _∷_ : ∀ {a b c} → a ⇒ b → b ⇒* c → a ⇒* c

_++_ : ∀ {a b c : Expr X Y} → a ⇒* b → b ⇒* c → a ⇒* c
done ++ q = q
(r ∷ p) ++ q = r ∷ (p ++ q)

subject : ∀ {δ : Y → Tm X} {a b i} → Check δ a i → a ⇒ b → Check δ b i
subject (input _) ()
subject (conv h k) r = conv (subject h r) k
subject (use A .pt h) hit = h
subject (use A z h) (lift-step .A .z r) = use A z (subject h r)

preserve : ∀ {δ : Y → Tm X} {a b i} → Check δ a i → a ⇒* b → Check δ b i
preserve h done = h
preserve h (r ∷ p) = preserve (subject h r) p

contract : ∀ {a b : Expr X Y} → a ⇒ b → a ≃ b
contract hit = compute
contract (lift-step A z r) = inside same (contract r) same

forget : ∀ {a b : Expr X Y} → a ⇒* b → a ≃ b
forget done = rid
forget (r ∷ p) = via (contract r) (forget p)

-- The only critical comparison is deleting a call and a redex in
-- its seed, in either order. Outer calls may surround the entire pair.
data Square {X Y : Set} : ∀ {a b c d : Expr X Y} →
                          a ⇒ b → a ⇒ c → b ⇒ d → c ⇒ d → Set where
  swap : ∀ (A : Motive X) {b d} (r : b ⇒ d) →
         Square hit (lift-step A pt r) r hit
  around : ∀ (A : Motive X) (z : Tm X) {a b c d}
           {r : a ⇒ b} {s : a ⇒ c} {m : b ⇒ d} {n : c ⇒ d} →
           Square r s m n →
           Square (lift-step A z r) (lift-step A z s) (lift-step A z m) (lift-step A z n)
  turn : ∀ {a b c d} {r : a ⇒ b} {s : a ⇒ c} {m : b ⇒ d} {n : c ⇒ d} →
         Square r s m n → Square s r n m

private
  data Fork {X Y : Set} {a : Expr X Y} : ∀ {b c} → a ⇒ b → a ⇒ c → Set where
    equal : ∀ {b} (r : a ⇒ b) → Fork r r
    crossed : ∀ {b c d} {r : a ⇒ b} {s : a ⇒ c} {m : b ⇒ d} {n : c ⇒ d} →
              Square r s m n → Fork r s

  split : ∀ {a b c : Expr X Y} (r : a ⇒ b) (s : a ⇒ c) → Fork r s
  split hit hit = equal hit
  split hit (lift-step A .pt s) = crossed (swap A s)
  split (lift-step A .pt r) hit = crossed (turn (swap A r))
  split (lift-step A z r) (lift-step .A .z s) with split r s
  ... | equal e = equal (lift-step A z e)
  ... | crossed h = crossed (around A z h)

-- Substitution preserves both routes and every residual square. It
-- may additionally turn a formerly neutral argument into the point.
module Reindex {X Y K L : Set} (σ : X → Tm K) (τ : Y → Expr K L) where
  a-step : ∀ {a b} → a ⇒ b → sub σ τ a ⇒ sub σ τ b
  a-step hit = hit
  a-step (lift-step A z r) = lift-step (plug (lift σ) A) (plug σ z) (a-step r)

  route : ∀ {a b} → a ⇒* b → sub σ τ a ⇒* sub σ τ b
  route done = done
  route (r ∷ p) = a-step r ∷ route p

  square : ∀ {a b c d} {r : a ⇒ b} {s : a ⇒ c} {m : b ⇒ d} {n : c ⇒ d} →
           Square r s m n → Square (a-step r) (a-step s) (a-step m) (a-step n)
  square (swap A r) = swap (plug (lift σ) A) (a-step r)
  square (around A z sq) = around (plug (lift σ) A) (plug σ z) (square sq)
  square (turn sq) = turn (square sq)

  typed : ∀ {δ : Y → Tm X} {δ′ : L → Tm K} {a b i} →
          (∀ y → Check δ′ (τ y) (plug σ (δ y))) → Check δ a i → a ⇒* b →
          Check δ′ (sub σ τ b) (plug σ i)
  typed ok h p = preserve (Sub.typing σ τ ok h) (route p)

Final : Expr X Y → Set
Final t = ∀ {b} → t ⇒ b → ⊥

normal : Expr X Y → Expr X Y
normal (arg y) = arg y
normal (call A e pt) = normal e
normal (call A e (v x)) = call A (normal e) (v x)
normal (call A e (rec s t)) = call A (normal e) (rec s t)

private
  prefix : (A : Motive X) (z : Tm X) {a b : Expr X Y} →
           a ⇒* b → call A a z ⇒* call A b z
  prefix A z done = done
  prefix A z (r ∷ p) = lift-step A z r ∷ prefix A z p

finish : (t : Expr X Y) → t ⇒* normal t
finish (arg y) = done
finish (call A e pt) = hit ∷ finish e
finish (call A e (v x)) = prefix A (v x) (finish e)
finish (call A e (rec s t)) = prefix A (rec s t) (finish e)

final : (t : Expr X Y) → Final (normal t)
final (arg _) ()
final (call A e pt) = final e
final (call A e (v x)) (lift-step _ _ r) = final e r
final (call A e (rec s t)) (lift-step _ _ r) = final e r

private
  consistent : ∀ {a b : Expr X Y} → a ⇒ b → normal a ≡ normal b
  consistent hit = refl
  consistent (lift-step A pt r) = consistent r
  consistent (lift-step A (v x) r) = cong (λ b → call A b (v x)) (consistent r)
  consistent (lift-step A (rec s t) r) = cong (λ b → call A b (rec s t)) (consistent r)

  fixed : (e : Expr X Y) → Final e → normal e ≡ e
  fixed (arg _) h = refl
  fixed (call A e pt) h = void (h hit)
  fixed (call A e (v x)) h = cong (λ b → call A b (v x))
    (fixed e (λ r → h (lift-step A (v x) r)))
  fixed (call A e (rec s t)) h = cong (λ b → call A b (rec s t))
    (fixed e (λ r → h (lift-step A (rec s t) r)))

complete : ∀ {a b : Expr X Y} → a ⇒* b → Final b → normal a ≡ b
complete {a = a} done z = fixed a z
complete (r ∷ p) z = trans (consistent r) (complete p z)

unique : ∀ {a b c : Expr X Y} → a ⇒* b → Final b → a ⇒* c → Final c → b ≡ c
unique p u q v′ = trans (sym (complete p u)) (complete q v′)

-- For induction on all possible initial steps, bound the seed length.
private
  data Bound {X Y : Set} : Expr X Y → Nat → Set where
    empty : ∀ {y n} → Bound (arg y) n
    more : ∀ {A e z n} → Bound e n → Bound (call A e z) (suc n)

  size : Expr X Y → Nat
  size (arg _) = zero
  size (call _ e _) = suc (size e)

  bound : (e : Expr X Y) → Bound e (size e)
  bound (arg _) = empty
  bound (call _ e _) = more (bound e)

  smaller : ∀ {a b : Expr X Y} {n} → Bound a (suc n) → a ⇒ b → Bound b n
  smaller (more h) hit = h
  smaller (more empty) (lift-step A z ())
  smaller (more (more h)) (lift-step A z r) = more (smaller (more h) r)

-- The carrier can depend on the current expression. All tests restrict
-- starting terms to one typed fiber. A carrier may be empty outside it.
-- No equality between two Check derivations is used.
module Transport {X Y : Set} (δ : Y → Tm X) (i : Tm X)
                 (E : Expr X Y → Set)
                 (act : ∀ {a b} → a ⇒ b → E a → E b) where
  run : ∀ {a b} → a ⇒* b → E a → E b
  run done x = x
  run (r ∷ p) x = run p (act r x)

  paste : ∀ {a b c} (p : a ⇒* b) (q : b ⇒* c) (x : E a) →
          run (p ++ q) x ≡ run q (run p x)
  paste done q x = refl
  paste (r ∷ p) q x = paste p q (act r x)

  -- Local compares the two readings immediately after the square.
  -- AtEnd only compares their images under one specified completion.
  Local : Set
  Local = ∀ {a b c d} {r : a ⇒ b} {s : a ⇒ c} {m : b ⇒ d} {n : c ⇒ d} →
          Check δ a i → Square r s m n → ∀ x → act m (act r x) ≡ act n (act s x)

  AtEnd : Set
  AtEnd = ∀ {a b c d} {r : a ⇒ b} {s : a ⇒ c} {m : b ⇒ d} {n : c ⇒ d} →
          Check δ a i → Square r s m n → ∀ x →
          run (finish d) (act m (act r x)) ≡ run (finish d) (act n (act s x))

  Complete : Set
  Complete = ∀ {a b} → Check δ a i → (p q : a ⇒* b) → Final b → ∀ x → run p x ≡ run q x

  Parallel : Set
  Parallel = ∀ {a b} → Check δ a i → (p q : a ⇒* b) → ∀ x → run p x ≡ run q x

  sufficient : Local → AtEnd
  sufficient h {d = d} t sq x = cong (run (finish d)) (h t sq x)

  necessary : Complete → AtEnd
  necessary h {d = d} {r} {s} {m} {n} t sq x =
    h t (r ∷ m ∷ finish d) (s ∷ n ∷ finish d) (final d) x

  -- With arbitrary name types, an indexed empty route at a fixed
  -- endpoint can hide transport around a loop of names. This condition
  -- is automatic for discrete syntax or a constant carrier (below).
  Returns : Set
  Returns = ∀ {a} → Check δ a i → Final a → (p : a ⇒* a) → ∀ x → run p x ≡ x

  returns : Complete → Returns
  returns h t z p = h t p done z

  module Join (h : AtEnd) (base : Returns) where
    private
      -- Align the canonical tail with the stated endpoint. Keeping the
      -- equality in one fiber avoids assuming uniqueness of identity proofs.
      align : ∀ {a b c d z} {r : a ⇒ b} {s : a ⇒ c} {m : b ⇒ d} {n : c ⇒ d} →
              Check δ a i → Square r s m n → (x : E a) → normal d ≡ z →
              Σ (d ⇒* z) (λ k → run k (act m (act r x)) ≡ run k (act n (act s x)))
      align {d = d} t sq x refl = finish d , h t sq x

      induction : ∀ fuel {a b} → Bound a fuel → Check δ a i →
                  (p q : a ⇒* b) → Final b → ∀ x → run p x ≡ run q x
      induction _ _ t done q z x = sym (base t z q x)
      induction _ _ t p done z x = base t z p x
      induction zero empty _ (() ∷ p) (s ∷ q) z x
      induction (suc fuel) limit t (r ∷ p) (s ∷ q) z x with split r s
      ... | equal e = induction fuel (smaller limit e) (subject t e) p q z (act e x)
      ... | crossed {m = m} {n} sq with align t sq x
        (trans (sym (consistent m)) (complete p z))
      ...   | k , eq =
        trans (induction fuel (smaller limit r) (subject t r) p (m ∷ k) z (act r x))
          (trans eq (sym (induction fuel (smaller limit s) (subject t s) q (n ∷ k) z (act s x))))

    -- AtEnd and Returns together characterize agreement of all complete routes.
    all : Complete
    all {a} = induction (size a) (bound a)

  Cancellable : Set
  Cancellable = ∀ {a b} → Check δ a i → (r : a ⇒ b) → ∀ {x y} → act r x ≡ act r y → x ≡ y

  module Cancel (inj : Cancellable) where
    path : ∀ {a b} → Check δ a i → (p : a ⇒* b) → ∀ {x y} → run p x ≡ run p y → x ≡ y
    path t done eq = eq
    path t (r ∷ p) eq = inj t r (path (subject t r) p eq)

    parallel : Complete → Parallel
    parallel h {b = b} t p q x = path (preserve t p) (finish b)
      (trans (sym (paste p (finish b) x))
        (trans (h t (p ++ finish b) (q ++ finish b) (final b) x) (paste q (finish b) x)))

  test : Parallel → Local
  test h {r = r} {s} {m} {n} t sq x = h t (r ∷ m ∷ done) (s ∷ n ∷ done) x

-- Decidable names suffice for Returns. Use a constant selector on
-- each path type of expressions, then exhibit the induced contraction
-- of loops. No elimination of a reflexive equation by pattern matching.
open import Wall1.ImageUnit using (Equality; yes; no)

module Discrete {X Y : Set} (dx : Equality X) (dy : Equality Y) where
  private
    extra : Equality (More X)
    extra here here = yes refl
    extra here (old _) = no (λ ())
    extra (old _) here = no (λ ())
    extra (old x) (old y) with dx x y
    ... | yes refl = yes refl
    ... | no h = no (λ { refl → h refl })

    unit : ∀ {Z} → Equality Z → Equality (Tm Z)
    unit dec (v x) (v y) with dec x y
    ... | yes refl = yes refl
    ... | no h = no (λ { refl → h refl })
    unit _ pt pt = yes refl
    unit dec (rec a b) (rec c d) with unit dec a c | unit dec b d
    ... | yes refl | yes refl = yes refl
    ... | no h | _ = no (λ { refl → h refl })
    ... | _ | no h = no (λ { refl → h refl })
    unit _ (v _) pt = no (λ ())
    unit _ (v _) (rec _ _) = no (λ ())
    unit _ pt (v _) = no (λ ())
    unit _ pt (rec _ _) = no (λ ())
    unit _ (rec _ _) (v _) = no (λ ())
    unit _ (rec _ _) pt = no (λ ())

  decide : Equality (Expr X Y)
  decide (arg x) (arg y) with dy x y
  ... | yes refl = yes refl
  ... | no h = no (λ { refl → h refl })
  decide (arg _) (call _ _ _) = no (λ ())
  decide (call _ _ _) (arg _) = no (λ ())
  decide (call A e z) (call B f w) with unit extra A B | decide e f | unit dx z w
  ... | yes refl | yes refl | yes refl = yes refl
  ... | no h | _ | _ = no (λ { refl → h refl })
  ... | _ | no h | _ = no (λ { refl → h refl })
  ... | _ | _ | no h = no (λ { refl → h refl })

  private
    choose : ∀ (a b : Expr X Y) → a ≡ b → a ≡ b
    choose a b p with decide a b
    ... | yes q = q
    ... | no h = void (h p)

    constant : ∀ a b p q → choose a b p ≡ choose a b q
    constant a b p q with decide a b
    ... | yes _ = refl
    ... | no h = void (h p)

    cancel : ∀ {a b : Expr X Y} (p : a ≡ b) → trans (sym p) p ≡ refl
    cancel refl = refl

    retraction : ∀ a b p → trans (sym (choose a a refl)) (choose a b p) ≡ p
    retraction a .a refl = cancel (choose a a refl)

    loop : ∀ a (p : a ≡ a) → p ≡ refl
    loop a p = trans (sym (retraction a a p)) (trans
      (cong (trans (sym (choose a a refl))) (constant a a p refl)) (retraction a a refl))

    subst : ∀ (E : Expr X Y → Set) {a b} → a ≡ b → E a → E b
    subst E refl x = x

  module With (δ : Y → Tm X) (i : Tm X) (E : Expr X Y → Set)
              (act : ∀ {a b} → a ⇒ b → E a → E b) where
    open Transport δ i E act

    private
      empty-route : ∀ {a b} → Final a → (p : a ⇒* b) → (x : E a) →
                    Σ (a ≡ b) (λ h → run p x ≡ subst E h x)
      empty-route z done x = refl , refl
      empty-route z (r ∷ p) x = void (z r)

    base : Returns
    base {a} t z p x with empty-route z p x
    ... | h , eq = trans eq (cong (λ k → subst E k x) (loop a h))

    sufficient-at-end : AtEnd → Complete
    sufficient-at-end h = Join.all h base

-- A constant carrier also discharges Returns for any name types.
module Constant {X Y : Set} (δ : Y → Tm X) (i : Tm X) (B : Set)
                (act : ∀ {a b : Expr X Y} → a ⇒ b → B → B) where
  open Transport δ i (λ _ → B) act

  empty-route : ∀ {a b} → Final a → (p : a ⇒* b) → (x : B) → run p x ≡ x
  empty-route z done x = refl
  empty-route z (r ∷ p) x = void (z r)

  base : Returns
  base _ z = empty-route z

-- Point example from Image.md. The seed b itself can be an arbitrary
-- typed expression, so the two routes need not yet be complete.
module Point {X Y : Set} (δ : Y → Tm X) (b : Expr X Y) (ok : Check δ b pt) where
  w : Expr X Y → Expr X Y
  w y = call (v here) y pt

  a = call pt b pt
  start = w a

  typed : Check δ start pt
  typed = use (v here) pt (use pt pt ok)

  outer inner : start ⇒* b
  outer = hit ∷ hit ∷ done
  inner = lift-step (v here) pt hit ∷ hit ∷ done

  residuals : Square {a = start} {b = a} {c = w b} {d = b}
                    hit (lift-step (v here) pt hit) hit hit
  residuals = swap (v here) hit

  private
    first : ∀ {s t : Expr X Y} → s ⇒* t → Bool
    first (hit ∷ _) = true
    first _ = false

  distinct : outer ≡ inner → ⊥
  distinct h with cong first h
  ... | ()

  module Read (E : Expr X Y → Set)
              (act : ∀ {s t} → s ⇒ t → E s → E t) where
    open Transport δ pt E act
    agree : Local → ∀ x → run outer x ≡ run inner x
    agree h = h typed residuals

    final-agree : AtEnd → ∀ x → run (outer ++ finish b) x ≡ run (inner ++ finish b) x
    final-agree h = h typed residuals

  module Along {K L : Set} (σ : X → Tm K) (τ : Y → Expr K L)
               (ε : L → Tm K) (ok′ : ∀ y → Check ε (τ y) (plug σ (δ y))) where
    module M = Reindex σ τ
    new = sub σ τ start

    remains-typed : Check ε new pt
    remains-typed = Sub.typing σ τ ok′ typed

    still-outer : M.route outer ≡ hit ∷ hit ∷ done
    still-outer = refl

    still-inner : M.route inner ≡ lift-step (v here) pt hit ∷ hit ∷ done
    still-inner = refl

open import Wall1.ImageFamily using (ins)
open import Wall1.ImageLinked using (module Literal)

module Specialize (X : Set) where
  module P = Point {More X} (λ _ → pt) (arg tt) (input tt)

  actual : sub (ins pt) arg (Literal.other {X}) ≡ P.start
  actual = refl

  fully-reduced : Final (arg {More X} tt)
  fully-reduced ()

  -- General reindexing preserves the old routes, but it need not
  -- preserve completeness of their source or target.
  open-argument : Final (Literal.registered {X})
  open-argument (lift-step _ _ ())

  now-active : sub (ins pt) arg (Literal.registered {X}) ⇒ arg tt
  now-active = hit

-- Erasure at the last step can mask unequal actions at a proper prefix.
-- With repeated identical wrappers two different deletions already
-- reach the very same syntactic term after one step.
module Erase where
  δ : ⊤ → Tm ⊤
  δ _ = pt

  E : Expr ⊤ ⊤ → Set
  E _ = Bool

  act : ∀ {s t} → s ⇒ t → E s → E t
  act {t = call _ _ pt} hit x = true
  act _ _ = false

  open Transport δ pt E act

  private
    last : ∀ {s t} → (r : s ⇒ t) → Final t → ∀ x → act r x ≡ false
    last {t = arg _} r h x = refl
    last {t = call _ _ (v _)} r h x = refl
    last {t = call _ _ (rec _ _)} r h x = refl
    last {t = call _ _ pt} r h x = void (h hit)

    erased : ∀ {s t u} → (r : s ⇒ t) → (p : t ⇒* u) → Final u → ∀ x → run (r ∷ p) x ≡ false
    erased r done h x = last r h x
    erased r (m ∷ p) h x = erased m p h (act r x)

  full : Complete
  full t done q z x = sym (Constant.empty-route δ pt Bool act z q x)
  full t (r ∷ p) done z x = void (z r)
  full t (r ∷ p) (s ∷ q) z x = trans (erased r p z x) (sym (erased s q z x))

  w : Expr ⊤ ⊤ → Expr ⊤ ⊤
  w y = call pt y pt

  b = arg {⊤} tt

  twice : Check δ (w (w b)) pt
  twice = use pt pt (use pt pt (input tt))

  fails-parallel : Parallel → ⊥
  fails-parallel h with h twice (hit ∷ done) (lift-step pt pt hit ∷ done) false
  ... | ()

  fails-local : Local → ⊥
  fails-local h with h (use pt pt twice) (swap pt (lift-step pt pt hit)) false
  ... | ()

-- An even stronger caution for *partial* runs. Every immediate square
-- agrees here. The actions depend only on the position of the step,
-- so even reindexing by arbitrary new inputs preserves them literally.
-- But deleting either copy of a repeated call can give different
-- evidence on the same intermediate term. Further steps forget it.
module TwoSteps where
  data State : Set where
    fresh marked cleared : State

  E : Expr X Y → Set
  E _ = State

  shift : State → State
  shift fresh = marked
  shift marked = cleared
  shift cleared = cleared

  act : ∀ {s t : Expr X Y} → s ⇒ t → State → State
  act hit x = shift x
  act (lift-step _ _ _) x = cleared

  private
    two : ∀ {s t u : Expr X Y} → (r : s ⇒ t) (m : t ⇒ u) →
          ∀ x → act m (act r x) ≡ cleared
    two hit hit fresh = refl
    two hit hit marked = refl
    two hit hit cleared = refl
    two (lift-step _ _ _) hit _ = refl
    two _ (lift-step _ _ _) _ = refl

  module Fiber {X Y : Set} (δ : Y → Tm X) (i : Tm X) where
    open Transport δ i E act

    commute : Local
    commute {r = r} {s} {m} {n} t sq x = trans (two r m x) (sym (two s n x))

    full : Complete
    full = Join.all (sufficient commute) (Constant.base δ i State act)

  module Along {X Y K L : Set} (σ : X → Tm K) (τ : Y → Expr K L) where
    open Reindex σ τ

    stable : ∀ {s t} (r : s ⇒ t) x → act (a-step r) x ≡ act r x
    stable hit x = refl
    stable (lift-step _ _ _) x = refl

  open Transport Erase.δ pt E act

  unequal : Parallel → ⊥
  unequal h with h Erase.twice (hit ∷ done) (lift-step pt pt hit ∷ done) fresh
  ... | ()

  loses : Cancellable → ⊥
  loses inj with inj Erase.twice hit {marked} {cleared} refl
  ... | ()

-- Ordinary substitution alone does not force the mixed square. At a
-- top contraction flip one bit. At a contraction below a call leave
-- it unchanged. Both actions are reversible. Replacing any variables
-- in an existing step preserves which action was used.
module Toggle where
  E : Expr X Y → Set
  E _ = Bool

  reverse-bit : Bool → Bool
  reverse-bit false = true
  reverse-bit true = false

  act : ∀ {s t : Expr X Y} → s ⇒ t → Bool → Bool
  act hit x = reverse-bit x
  act (lift-step _ _ _) x = x

  inverse : ∀ {s t : Expr X Y} (r : s ⇒ t) x → act r (act r x) ≡ x
  inverse hit false = refl
  inverse hit true = refl
  inverse (lift-step _ _ _) x = refl

  module Along {X Y K L : Set} (σ : X → Tm K) (τ : Y → Expr K L) where
    open Reindex σ τ

    stable : ∀ {s t} (r : s ⇒ t) x → act (a-step r) x ≡ act r x
    stable hit x = refl
    stable (lift-step _ _ _) x = refl

    -- These are the same constant-carrier actions over the two
    -- grammars. The choice of fiber is immaterial for run.
    module Before = Transport {X} {Y} (λ _ → pt) pt E act
    module After = Transport {K} {L} (λ _ → pt) pt E act

    stable-run : ∀ {s t} (p : s ⇒* t) x → After.run (route p) x ≡ Before.run p x
    stable-run done x = refl
    stable-run (r ∷ p) x rewrite stable r x = stable-run p (act r x)

  -- Also stable under reindexing the opaque family P by a direct
  -- Unit expression. This changes the motives but no positions.
  module Change {X Y : Set} (F : Motive X) where
    open import Wall1.SuffixSyntax using (module Family)
    open Family F using (change; insert)
    reindex : ∀ {s t : Expr X Y} → s ⇒ t → change s ⇒ change t
    reindex hit = hit
    reindex (lift-step A z r) = lift-step (plug (insert A) F) z (reindex r)

    stable : ∀ {s t} (r : s ⇒ t) x → act (reindex r) x ≡ act r x
    stable hit x = refl
    stable (lift-step _ _ _) x = refl

  module T = Specialize ⊤
  open T.P
  open Transport {More ⊤} {⊤} (λ _ → pt) pt E act

  outer-result : run outer false ≡ false
  outer-result = refl

  inner-result : run inner false ≡ true
  inner-result = refl

  differs : Complete → ⊥
  differs h with h typed outer inner T.fully-reduced false
  ... | ()

  -- This is exactly the additional mixed square it fails. A root
  -- acting on an earlier replacement a → b and the lifted replacement
  -- under w need not give a commuting diagram. With a constant Bool
  -- predicate, precomposing that predicate by w leaves it constant, so
  -- this example would be excluded by requiring the lifted action to
  -- be the original action for the precomposed predicate.
  mixed : Local → ⊥
  mixed h with h typed residuals false
  ... | ()

  fails-precomposition : ∀ {s t : Expr X Y} {A} → (r : s ⇒ t) →
                          act r false ≡ true →
                          act (lift-step A pt r) false ≡ act r false → ⊥
  fails-precomposition r is-flip eq with trans eq is-flip
  ... | ()

-- A reversible action extends the criterion to typed zigzags. Going
-- backwards requires the typing derivation for the expanded term,
-- since a raw expansion need not be legal in the current fiber.
module Reversible {X Y : Set} (δ : Y → Tm X) (i : Tm X)
                  (E : Expr X Y → Set)
                  (act : ∀ {a b} → a ⇒ b → E a → E b)
                  (back : ∀ {a b} → a ⇒ b → E b → E a)
                  (left : ∀ {a b} → Check δ a i → (r : a ⇒ b) → ∀ x → back r (act r x) ≡ x)
                  (right : ∀ {a b} → Check δ a i → (r : a ⇒ b) → ∀ y → act r (back r y) ≡ y)
                  where
  open Transport δ i E act

  data Zig : Expr X Y → Expr X Y → Set where
    stop : ∀ {a} → Zig a a
    forward : ∀ {a b c} → a ⇒ b → Zig b c → Zig a c
    backward : ∀ {a b c} → Check δ b i → b ⇒ a → Zig b c → Zig a c

  read : ∀ {a b} → Zig a b → E a → E b
  read stop x = x
  read (forward r p) x = read p (act r x)
  read (backward h r p) x = read p (back r x)

  subject-zig : ∀ {a b} → Check δ a i → Zig a b → Check δ b i
  subject-zig h stop = h
  subject-zig h (forward r p) = subject-zig (subject h r) p
  subject-zig h (backward t r p) = subject-zig t p

  same-normal : ∀ {a b} → Zig a b → normal a ≡ normal b
  same-normal stop = refl
  same-normal (forward r p) = trans (consistent r) (same-normal p)
  same-normal (backward h r p) = trans (sym (consistent r)) (same-normal p)

  private
    cancel : Cancellable
    cancel h r {x} {y} eq = trans (sym (left h r x)) (trans (cong (back r) eq) (left h r y))

    end : ∀ {s t : Expr X Y} → normal s ≡ t → s ⇒* t
    end {s} refl = finish s

  module Coherent (all : Complete) where
    -- Appending the same complete observation at the end accounts
    -- for each contraction or expansion without inspecting proof fields.
    compare : ∀ {a b c} → Check δ a i → (p : Zig a b) →
              (l : a ⇒* c) (r : b ⇒* c) → Final c → ∀ x →
              run l x ≡ run r (read p x)
    compare h stop l r z x = all h l r z x
    compare h (forward s p) l r z x = trans (all h l (s ∷ middle) z x)
      (compare (subject h s) p middle r z (act s x))
      where
      middle = end (trans (sym (consistent s)) (complete l z))
    compare h (backward t s p) l r z x = trans (cong (run l) (sym (right t s x)))
      (compare t p (s ∷ l) r z (back s x))

    unique-action : ∀ {a b} → Check δ a i → (p q : Zig a b) → ∀ x → read p x ≡ read q x
    unique-action {a} {b} h p q x =
      Cancel.path cancel (subject-zig h p) (finish b)
        (trans (sym (compare h p begin (finish b) (final b) x))
          (compare h q begin (finish b) (final b) x))
      where
      begin = end (same-normal p)

  from-squares : Returns → Local →
                 ∀ {a b} → Check δ a i → (p q : Zig a b) → ∀ x → read p x ≡ read q x
  from-squares base sq = Coherent.unique-action (Join.all (sufficient sq) base)

  as-zig : ∀ {a b} → a ⇒* b → Zig a b
  as-zig done = stop
  as-zig (r ∷ p) = forward r (as-zig p)

  as-read : ∀ {a b} (p : a ⇒* b) x → read (as-zig p) x ≡ run p x
  as-read done x = refl
  as-read (r ∷ p) x = as-read p (act r x)

  to-directed : (∀ {a b} → Check δ a i → (p q : Zig a b) → ∀ x → read p x ≡ read q x) →
                Parallel
  to-directed h t p q x = trans (sym (as-read p x))
    (trans (h t (as-zig p) (as-zig q) x) (as-read q x))

-- The preceding toy action detects a loop at the original seed. This
-- witnesses the need for an additional condition in the reversible
-- model. Neither inverse transport nor this observer is a public grant.
module ToggleLoop where
  open Toggle.T.P
  module R = Reversible {More ⊤} {⊤} (λ _ → pt) pt Toggle.E Toggle.act Toggle.act
    (λ _ → Toggle.inverse) (λ _ → Toggle.inverse)

  loop : R.Zig (arg tt) (arg tt)
  loop = R.backward (use pt pt (input tt)) hit (R.backward typed hit (R.as-zig inner))

  moved : R.read loop false ≡ true
  moved = refl
