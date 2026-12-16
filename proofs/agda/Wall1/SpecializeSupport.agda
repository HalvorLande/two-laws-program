{-# OPTIONS --safe --without-K #-}

-- The public grant component of replay. This follows CRP-1's source
-- grammar in experiments/pen-contextual-rules/src/syntax.rs (154–180,
-- 285–298). Public imports come from main.rs (81–169, 322–359).
-- Membership of a map, premise or step in a replay is a policy input.
-- This checker certifies the grant condition and does not authenticate
-- a substitution, issue an equation or extend the dispatcher.
module Wall1.SpecializeSupport where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (tt; ⊤)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; ¬_; ⊥; sym; trans; cong; _≤_; fin-inj-le)
open import Wall1.SpecializeGrants hiding (elim)
import Wall1.SpecializeGrants as G
import Wall1.TransportAnchor as A
import LawV2.GenericSubstitutionNaturality as K
import Wall1.SpecializeDiamond as D

-- Each leaf pays its coherent import closure. Meta instantiation and
-- contextual abstraction are structural. Do not charge a backend lambda
-- inserted by the compiler as a public Functions constructor.
mutual
  expr : A.Expr → World
  expr (A.sort _) = universe
  expr (A.local _) = none
  expr (A.meta _ xs) = args xs
  expr A.unit-type = formation
  expr A.point = introduction
  expr (A.pi a b) = functions ∪ expr a ∪ expr b
  expr (A.lam a b) = functions ∪ expr a ∪ expr b
  expr (A.app a b) = functions ∪ expr a ∪ expr b
  expr (A.sigma a b) = sums ∪ expr a ∪ expr b
  expr (A.pair a b c) = sums ∪ expr a ∪ expr b ∪ expr c
  expr (A.fst t) = sums ∪ expr t
  expr (A.snd t) = sums ∪ expr t
  expr (A.elim a b c) = elimination ∪ expr a ∪ expr b ∪ expr c

  args : List A.Expr → World
  args [] = none
  args (t ∷ []) = expr t
  args (t ∷ u ∷ ts) = expr t ∪ args (u ∷ ts)

context : A.Context → World
context A.empty = none
context (Γ A.▻ A.decl params ty) = expr ty ∪ (args params ∪ context Γ)

equation : A.Equation → World
equation (A.equation Γ l r t) = expr r ∪ (expr l ∪ (expr t ∪ context Γ))

goal : A.Goal → World
goal (A.typed Γ a t) = expr a ∪ (expr t ∪ context Γ)

-- A generated transport exposes both sides and their entire context.
-- Its fresh predicate declaration adds exactly the Universe requirement.
private
  pull : ∀ a b c d → (a and b and c and d) ≡ (c and a and b and d)
  pull a b false d with a | b
  ... | false | _ = refl
  ... | true | false = refl
  ... | true | true = refl
  pull a b true d = refl

transport : ∀ e g → gate (goal (A.transport e)) g ≡
                   (gate universe g and gate (equation e) g)
transport (A.equation Γ l r t) g
  rewrite union (expr r) (expr l ∪ (universe ∪ (expr t ∪ context Γ))) g
        | union (expr l) (universe ∪ (expr t ∪ context Γ)) g
        | union universe (expr t ∪ context Γ) g
        | union (expr r) (expr l ∪ (expr t ∪ context Γ)) g
        | union (expr l) (expr t ∪ context Γ) g =
    pull (gate (expr r) g) (gate (expr l) g) (gate universe g) (gate (expr t ∪ context Γ) g)

data Check : Set where
  typing : A.Goal → Check
  law : A.Equation → Check
  images : A.Context → A.Context → List A.Expr → Check

need : Check → World
need (typing j) = goal j
need (law e) = equation e
need (images Γ Δ xs) = context Γ ∪ context Δ ∪ args xs

History = List Check

-- Keep the precise source or instance alongside its generated transport.
issue : A.Equation → History → History
issue e h = law e ∷ typing (A.transport e) ∷ h

infixr 5 _++_
_++_ : History → History → History
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

allowed : History → World → Bool
allowed [] g = true
allowed (x ∷ xs) g = gate (need x) g and allowed xs g

cost : History → World
cost [] = none
cost (x ∷ xs) = need x ∪ cost xs

exact : ∀ h g → gate (cost h) g ≡ allowed h g
exact [] g = refl
exact (x ∷ xs) g rewrite union (need x) (cost xs) g | exact xs g = refl

least : ∀ h → allowed h (cost h) ≡ true
least h = trans (sym (exact h (cost h))) (covers (cost h))

necessary : ∀ h g → allowed h g ≡ true → gate (cost h) g ≡ true
necessary h g ok = trans (exact h g) ok

private
  assoc : ∀ a b c → (a and b and c) ≡ ((a and b) and c)
  assoc true b c = refl
  assoc false b c = refl

append : ∀ h k g → allowed (h ++ k) g ≡ (allowed h g and allowed k g)
append [] k g = refl
append (x ∷ h) k g rewrite append h k g = assoc (gate (need x) g) (allowed h g) (allowed k g)

-- Sequential checks compose by union. This uses the checks in both
-- stages even when the composed term has discarded one of their images.
merge : ∀ h k → cost (h ++ k) ≡ cost h ∪ cost k
merge h k = unique _ _ λ g →
  trans (exact (h ++ k) g) (trans (append h k g)
    (trans (cong (λ b → b and allowed k g) (sym (exact h g)))
      (trans (cong (λ b → gate (cost h) g and b) (sym (exact k g)))
        (sym (union (cost h) (cost k) g)))))

Same : History → History → Set
Same h k = ∀ tail g → allowed (h ++ tail) g ≡ allowed (k ++ tail) g

enough : ∀ h k → cost h ≡ cost k → Same h k
enough h k p tail g =
  trans (sym (exact (h ++ tail) g)) (trans
    (cong (λ x → gate x g) (trans (merge h tail)
      (trans (cong (_∪ cost tail) p) (sym (merge k tail)))))
    (exact (k ++ tail) g))

forced : ∀ h k → Same h k → cost h ≡ cost k
forced h k law′ = unique _ _ λ g →
  trans (exact h g) (trans (cong (λ x → allowed x g) (sym (empty h))) (trans (law′ [] g)
    (trans (cong (λ x → allowed x g) (empty k)) (sym (exact k g)))))
  where
  empty : ∀ h → h ++ [] ≡ h
  empty [] = refl
  empty (x ∷ xs) = cong (x ∷_) (empty xs)

-- Future queries may only extend a common baseline. Grants already
-- available there can no longer be detected by such queries.
Future : World → History → History → Set
Future b h k = ∀ tail g → gate b g ≡ true →
               allowed (h ++ tail) g ≡ allowed (k ++ tail) g

private
  empty-tail : ∀ h g → allowed (h ++ []) g ≡ allowed h g
  empty-tail [] g = refl
  empty-tail (x ∷ xs) g rewrite empty-tail xs g = refl

  visible : ∀ b h g → gate (b ∪ cost h) g ≡ (gate b g and allowed h g)
  visible b h g rewrite union b (cost h) g | exact h g = refl

future-forced : ∀ b h k → Future b h k → b ∪ cost h ≡ b ∪ cost k
future-forced b h k eq = unique _ _ go
  where
  go : ∀ g → gate (b ∪ cost h) g ≡ gate (b ∪ cost k) g
  go g rewrite visible b h g | visible b k g with gate b g in yes
  ... | false = refl
  ... | true = trans (sym (empty-tail h g)) (trans (eq [] g yes) (empty-tail k g))

future-enough : ∀ b h k → b ∪ cost h ≡ b ∪ cost k → Future b h k
future-enough b h k p tail g yes rewrite append h tail g | append k tail g =
  cong (_and allowed tail g) equality
  where
  equality : allowed h g ≡ allowed k g
  equality with trans (sym (visible b h g))
    (trans (cong (λ w → gate w g) p) (visible b k g))
  ... | e rewrite yes = e

already-paid : ∀ b h k → allowed h b ≡ true → allowed k b ≡ true → Future b h k
already-paid b h k a c tail g yes
  rewrite append h tail g | append k tail g
        | sym (exact h g) | sym (exact k g)
        | weaken (cost h) b g (necessary h b a) yes
        | weaken (cost k) b g (necessary k b c) yes = refl

-- Every world occurs as a support demand. For the nonempty worlds
-- retain a fixed reflexive equation and its predicate transport.
module Samples where
  open A using (meta; unit-type; point; empty; decl; _▻_; typed)
  v = meta 0 []
  x = meta 1 []
  Γ = empty ▻ decl [] (A.sort 0) ▻ decl [] v
  root = A.equation Γ x x v

  unit : Stage → History
  unit base = []
  unit form = typing (typed empty unit-type (A.sort 0)) ∷ []
  unit intro = typing (typed empty point unit-type) ∷ []
  unit G.elim = typing (typed empty (A.elim unit-type point point) unit-type) ∷ []

  fn sum : Bool → History
  fn false = []
  fn true = typing (typed Γ (A.app (A.lam v (A.local 0)) x) v) ∷ []
  sum false = []
  sum true = typing (typed Γ (A.fst (A.pair (A.sigma v v) x x)) v) ∷ []

  history : World → History
  history none = []
  history (grants d f s) = issue root (unit d ++ fn f ++ sum s)

  realizes : ∀ w → cost (history w) ≡ w
  realizes none = refl
  realizes (grants base false false) = refl
  realizes (grants base false true) = refl
  realizes (grants base true false) = refl
  realizes (grants base true true) = refl
  realizes (grants form false false) = refl
  realizes (grants form false true) = refl
  realizes (grants form true false) = refl
  realizes (grants form true true) = refl
  realizes (grants intro false false) = refl
  realizes (grants intro false true) = refl
  realizes (grants intro true false) = refl
  realizes (grants intro true true) = refl
  realizes (grants G.elim false false) = refl
  realizes (grants G.elim false true) = refl
  realizes (grants G.elim true false) = refl
  realizes (grants G.elim true true) = refl

-- Exactly four costs even when the issued equation, its final
-- specialization and the normalized intermediate map are fixed.
module Erasure where
  open A using (empty; _▻_; decl; unit-type; point; meta)
  open K using (KTm; k-unit; k-unit-ty; k-lam; k-var; k-app; k-fst; k-pair; k-sigma; bound)
  open D using (_⇒_)

  -- Intrinsic fragment of closed Unit expressions. The pair has both
  -- components at Unit and the function is the identity on Unit.
  data Argument : Set where
    star : Argument
    identity projection : Argument → Argument

  public-term : Argument → A.Expr
  public-term star = point
  public-term (identity a) = A.app (A.lam unit-type (A.local 0)) (public-term a)
  public-term (projection a) =
    A.fst (A.pair (A.sigma unit-type unit-type) (public-term a) point)

  backend : ∀ {V} → Argument → KTm V
  backend star = k-unit
  backend (identity a) = k-app (k-lam k-unit-ty (k-var bound)) (backend a)
  backend (projection a) =
    k-fst (k-pair (k-sigma k-unit-ty k-unit-ty) (backend a) k-unit)

  normalize : ∀ {V} (a : Argument) → backend {V} a ⇒ k-unit
  normalize star = D.star
  normalize (identity a) = D.beta D.var (normalize a)
  normalize (projection a) = D.fstβ (normalize a)

  -- First assign x := K(d), where K is a contextual premise with
  -- one Unit parameter. Next assign K(u) := *. Both entries are used.
  -- At the source level replacing K by its body immediately returns *.
  Γ = empty ▻ decl [] unit-type
  Δ = empty ▻ decl (unit-type ∷ []) unit-type
  x = meta 0 []
  mid : Argument → A.Expr
  mid a = meta 0 (public-term a ∷ [])

  law-at : A.Context → A.Expr → A.Equation
  law-at c d = A.equation c (A.elim unit-type d point) d unit-type

  source = law-at Γ x
  target = law-at empty point

  staged : Argument → History
  staged a = issue source (images Γ Δ (mid a ∷ []) ∷
    issue (law-at Δ (mid a)) (images Δ empty (point ∷ []) ∷ issue target []))

  direct : History
  direct = issue source (images Γ empty (point ∷ []) ∷ issue target [])

  -- Backend composition retains a redex. Its stock normal image is
  -- the point, with no use of the authenticated constructor equation.
  σ : Argument → K.Sub ⊤ ⊤
  σ a tt = k-app (k-var tt) (backend a)

  τ : K.Sub ⊤ ⊥
  τ tt = k-lam k-unit-ty k-unit

  middle : ∀ a → σ a tt ⇒ σ star tt
  middle a = D.app D.var (normalize a)

  composed : ∀ a → (τ K.∘s σ a) tt ⇒ k-unit
  composed a = D.beta D.star (D.stay (K.subst τ (backend a)))

  -- A separate test even for literal backend composition. The first
  -- map projects the first of two Unit entries. The second supplies
  -- both images. The second image is absent from the composite.
  Δ′ = Γ ▻ decl [] unit-type
  dropped : Argument → History
  dropped a = issue source (images Γ Δ′ (x ∷ []) ∷
    issue (law-at Δ′ x) (images Δ′ empty (point ∷ public-term a ∷ []) ∷ issue target []))

  keep : K.Sub ⊤ Bool
  keep tt = k-var false
  supply : Argument → K.Sub Bool ⊥
  supply a false = k-unit
  supply a true = backend a

  literal : ∀ a → (supply a K.∘s keep) tt ≡ k-unit
  literal a = refl

  choose : Bool → Bool → Argument
  choose false false = star
  choose true false = identity star
  choose false true = projection star
  choose true true = projection (identity star)

  cost-direct : cost direct ≡ elimination
  cost-direct = refl

  cost-staged : ∀ f s → cost (staged (choose f s)) ≡ grants G.elim f s
  cost-staged false false = refl
  cost-staged false true = refl
  cost-staged true false = refl
  cost-staged true true = refl

  cost-dropped : ∀ f s → cost (dropped (choose f s)) ≡ grants G.elim f s
  cost-dropped false false = refl
  cost-dropped false true = refl
  cost-dropped true false = refl
  cost-dropped true true = refl

  passes : allowed direct elimination ≡ true
  passes = refl

  lost-both : allowed (staged (choose true true)) elimination ≡ false
  lost-both = refl

  lost-literal : allowed (dropped (choose true true)) elimination ≡ false
  lost-literal = refl

  -- Even the actual pair of remaining omission tests can be used
  -- on this fixed endpoint, one recovering each optional import.
  readings : ∀ f s i →
    allowed (staged (choose f s)) (remaining i) ≡ gate (grants G.elim f s) (remaining i)
  readings f s i = trans (sym (exact (staged (choose f s)) (remaining i)))
    (cong (λ x → gate x (remaining i)) (cost-staged f s))

  -- Even with the source, final target and their generated transports
  -- supplied, a retained code answering these two legally independent
  -- queries must distinguish four cases. This concerns grant replay
  -- alone. A code for the grant test is not a derivation certificate.
  pick : Fin 4 → Argument
  pick fzero = star
  pick (fsuc fzero) = identity star
  pick (fsuc (fsuc fzero)) = projection star
  pick (fsuc (fsuc (fsuc fzero))) = projection (identity star)

  decode : Bool → Bool → Fin 4
  decode true true = fzero
  decode false true = fsuc fzero
  decode true false = fsuc (fsuc fzero)
  decode false false = fsuc (fsuc (fsuc fzero))

  read-code : (World → Bool) → Fin 4
  read-code f = decode (f (omit F)) (f (omit S))

  recovers : ∀ i → read-code (allowed (staged (pick i))) ≡ i
  recovers fzero = refl
  recovers (fsuc fzero) = refl
  recovers (fsuc (fsuc fzero)) = refl
  recovers (fsuc (fsuc (fsuc fzero))) = refl

  record Replay (Code : Set) : Set where
    field
      save : Fin 4 → Code
      replay : Code → World → Bool
      correct : ∀ i g → gate elimination g ≡ true →
                replay (save i) g ≡ allowed (staged (pick i)) g

  enough-four : Replay (Fin 4)
  enough-four = record
    { save = λ i → i ; replay = λ i → gate (cost (staged (pick i)))
    ; correct = λ i g _ → exact (staged (pick i)) g }

  lower-four : ∀ {n} → Replay (Fin n) → 4 ≤ n
  lower-four r = fin-inj-le save (λ {i} {j} e →
    trans (sym (law′ i)) (trans (cong (λ c → read-code (replay c)) e) (law′ j)))
    where
    open Replay r
    law′ : ∀ i → read-code (replay (save i)) ≡ i
    law′ i rewrite correct i (omit F) refl | correct i (omit S) refl = recovers i

  -- At a common fully paid baseline all later grant checks coincide.
  paid : ∀ a → Future full direct (staged (pick a))
  paid i = already-paid full direct (staged (pick i)) refl (ok i)
    where
    ok : ∀ j → allowed (staged (pick j)) full ≡ true
    ok fzero = refl
    ok (fsuc fzero) = refl
    ok (fsuc (fsuc fzero)) = refl
    ok (fsuc (fsuc (fsuc fzero))) = refl
