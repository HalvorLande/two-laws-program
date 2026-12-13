{-# OPTIONS --safe --without-K #-}

module Wall1.ImageLinked where

-- Grant a hypothetical f(z) : P(z) with f(*) = b as a LAW. Keep P,
-- b and all earlier Unit parameters fixed. No proof field is compared.
-- Write b as f(*). No extra elimination, eta, or object arrows.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (⊥; sym; trans; cong)
open import Wall1.PointSyntax
open import Wall1.SuffixSyntax
  using (Expr; arg; call; Check; input; use; conv; _≃_; rid; rev; via; inside;
         compute; sub; source; module Sub; Motive; More; here; old; _[_]; eval)
open import Wall1.ImageUnit using (unit-law; at-point; yes; no)
open import Wall1.ImagePayload using (additive; depth; invariant)
open import Wall1.ImageFamily using (C; I; ins; module Live; shift-id)

private
  variable X Y : Set

Body : Set → Set
Body X = Expr (More X) (Motive X)

Typed : Body X → Motive X → Set
Typed = Check (λ t → t)

-- arg q means f(q). Computing the argument of the single occurrence
-- before comparing enforces f-equation congruence, including f(*) = b.
canon : Body X → Body X
canon (arg q) = arg (nf q)
canon (call A e z) = call A (canon e) z

infix 4 _≋_
_≋_ : Body X → Body X → Set
e ≋ g = canon e ≃ canon g

feed : Body X → Motive X → Body X
feed g t = sub (ins t) (λ q → arg (C q t)) g

feed-typed : {g : Body X} → Typed g I → ∀ t → Typed (feed g t) t
feed-typed {g = g} h t = Sub.typing (ins t) (λ q → arg (C q t))
  {δ′ = λ q → q} (λ _ → input _) h

-- Substitution for f alone. We use it on linked inputs, so the
-- position b = f(*) is sent to a term equal to b.
redo : Body X → Body X → Body X
redo g e = sub v (feed g) e

redo-typed : ∀ {g e : Body X} {i} → Typed g I → Typed e i → Typed (redo g e) i
redo-typed {g = g} {i = i} h a = conv (Sub.typing v (feed g)
  {δ′ = λ q → q} (λ t → conv (feed-typed h t) (flip (unit-law t))) a) (unit-law i)

private
  length : (g : Body X) → depth (canon g) ≡ depth g
  length (arg _) = refl
  length (call A e z) rewrite length e = refl

  rename : (e : Expr X Y) → sub v arg e ≃ e
  rename (arg _) = rid
  rename (call A e z) = inside (shift-id A) (rename e) (unit-law z)

  cancel : ∀ a b → a + b ≡ a → b ≡ zero
  cancel zero b eq = eq
  cancel (suc a) b eq = cancel a b (inj eq)
    where
    inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
    inj refl = refl

-- A second pass inserts a full copy of g at the old source. Its
-- remaining depth is exactly the excess over the original depth.
silent : (g : Body X) → redo g g ≋ g → depth (feed g (source g)) ≡ zero
silent g eq = cancel (depth g) (depth (feed g (source g)))
  (trans (cong (_+ depth (feed g (source g))) (sym (invariant (rename g))))
    (trans (sym (additive v (feed g) g))
      (trans (sym (length (redo g g))) (trans (invariant eq) (length g)))))

private
  arg-eq : {a b : Motive X} → a ≈ b → arg a ≋ arg b
  arg-eq h rewrite sound h = rid

  -- Recover the index by typing, not by inspecting raw term equality.
  module Open {X : Set} (q : Motive X) (live : q ≈ pt → ⊥) where
    strip : ∀ {e i} → Typed e i → depth (feed e q) ≡ zero →
            Σ (e ≋ arg (source e)) (λ _ → source e ≈ i)
    strip (input _) _ = rid , same
    strip (conv h eq) z with strip h z
    ... | p , r = p , chain r eq
    strip (use {b} A t h) z with nf (C t q) in eq
    ... | pt with strip h z
    ...   | p , r = via (inside same p (flip moves)) compute , chain r (respect choose A)
      where
      moves = flip (Live.reflect q live t (complete eq))
      choose : ∀ a → eval pt a ≈ eval t a
      choose here = moves
      choose (old _) = same
    strip (use {b} A t h) z | v _ with z
    ...   | ()
    strip (use {b} A t h) z | rec _ _ with z
    ...   | ()

-- Factor through the earlier prefix. The factor is a genuine typed
-- section built from b alone, with no occurrence of the supplied f.
Pure : Set → Set
Pure X = Expr (More X) ⊤

forget : Body X → Pure X
forget (arg _) = arg tt
forget (call A e z) = call A (forget e) z

extend : Pure X → Body X
extend (arg _) = arg pt
extend (call A e z) = call A (extend e) z

forget-typed : ∀ {e : Body X} {i} → Typed e i → source e ≈ pt →
               Check (λ _ → pt) (forget e) i
forget-typed (input _) eq = conv (input tt) (flip eq)
forget-typed (use A z h) eq = use A z (forget-typed h eq)
forget-typed (conv h k) eq = conv (forget-typed h eq) k

restore : (e : Body X) → source e ≈ pt → extend (forget e) ≋ e
restore (arg _) eq = arg-eq (flip eq)
restore (call A e z) eq = inside same (restore e eq) same

data Image {X : Set} (g : Body X) : Set where
  identity : g ≋ arg I → Image g
  rebuilt : (e : Pure X) → Check (λ _ → pt) e I → extend e ≋ g → Image g

classify : ∀ (g : Body X) → Typed g I → redo g g ≋ g → Image g
classify g h k with at-point (source g)
... | yes eq = rebuilt (forget g) (forget-typed h eq) (restore g eq)
... | no live with Open.strip (source g) live h (silent g k)
...   | p , r = identity (via p (arg-eq r))

-- The link itself also descends. With no earlier variables, closing
-- the argument computes the link for every body in this grammar.
Linked : Body X → Set
Linked g = feed g pt ≋ arg pt

AtPoint : Pure X → Set
AtPoint e = sub (ins pt) arg e ≃ arg tt

private
  congr : {e g : Body X} → e ≃ g → forget e ≃ forget g
  congr rid = rid
  congr (rev e) = rev (congr e)
  congr (via e h) = via (congr e) (congr h)
  congr (inside p e q) = inside p (congr e) q
  congr compute = compute

  commute : (g : Body X) → sub (ins pt) arg (forget g) ≃ forget (canon (feed g pt))
  commute (arg _) = rid
  commute (call A e z) = inside same (commute e) same

  close : (t : Motive ⊥) → C t pt ≈ pt
  close (v here) = same
  close (v (old ()))
  close pt = same
  close (rec a z) = chain (both (close a) (close z)) (beta pt)

descent : (g : Body X) → Linked g → AtPoint (forget g)
descent g law = via (commute g) (congr law)

closed : (g : Body ⊥) → Linked g
closed (arg q) = arg-eq (close q)
closed (call A e z) = via (inside same (closed e) (close z)) compute

-- Conversely every typed choice of a section over the prefix that
-- satisfies the point law yields an idempotent replacement for f.
extend-typed : ∀ {e : Pure X} {i} → Check (λ _ → pt) e i → Typed (extend e) i
extend-typed (input tt) = input pt
extend-typed (use A z e) = use A z (extend-typed e)
extend-typed (conv e k) = conv (extend-typed e) k

private
  expand : {e g : Pure X} → e ≃ g → extend e ≃ extend g
  expand rid = rid
  expand (rev a) = rev (expand a)
  expand (via a b) = via (expand a) (expand b)
  expand (inside p a q) = inside p (expand a) q
  expand compute = compute

  under : (e : Pure X) → canon (feed (extend e) pt) ≃ extend (sub (ins pt) arg e)
  under (arg tt) = rid
  under (call A e z) = inside same (under e) same

law : (e : Pure X) → AtPoint e → Linked (extend e)
law e h = via (under e) (expand h)

fixed : (g : Body X) → Linked g → (e : Pure X) → redo g (extend e) ≋ extend e
fixed g h (arg tt) = h
fixed g h (call A e z) = inside (shift-id A) (fixed g h e) (unit-law z)

idempotent : (e : Pure X) → AtPoint e → redo (extend e) (extend e) ≋ extend e
idempotent e h = fixed (extend e) (law e h) e

-- An arbitrary f is still distinct from every such rebuilt section.
open import Wall1.SuffixSyntax using (source-eq)
distinct : (e : Pure X) → extend e ≋ arg I → ⊥
distinct e h = clash (trans (sym (src e)) (source-eq h))
  where
  src : ∀ {X} (e : Pure X) → source (canon (extend e)) ≡ pt
  src (arg tt) = refl
  src (call A e z) = src e
  clash : ∀ {X} → pt ≡ I {X} → ⊥
  clash ()

-- Distinguish a point *law* from replay of a specified raw redex.
-- We inspect a body over the prefix (no f). Set the argument to the
-- point, keeping earlier names fixed, BEFORE performing any beta.
module Literal where
  registered : Pure X
  registered = call I (arg tt) I

  Trace : Pure X → Set
  Trace e = sub (ins pt) arg e ≡ call I (arg tt) pt

  private
    forced : ∀ {t : Motive X} {i} → Check (λ _ → pt) (call I (arg tt) t) i → t ≈ i
    forced (use _ _ _) = same
    forced (conv p h) = chain (forced p) h

    shape : (e : Pure X) → Trace e → Σ (Motive X)
            (λ t → Σ (e ≡ call I (arg tt) t) (λ _ → C t pt ≡ pt))
    shape (arg tt) ()
    shape (call (v here) (arg tt) t) h = t , refl , last h
      where
      last : ∀ {X} {s t : Motive X} {A B} {a b : Pure X} →
             call A a s ≡ call B b t → s ≡ t
      last refl = refl
    shape (call (v here) (call _ _ _) _) ()
    shape (call (v (old here)) _ _) ()
    shape (call (v (old (old _))) _ _) ()
    shape (call pt _ _) ()
    shape (call (rec _ _) _ _) ()

    fresh : (t : Motive X) → t ≈ I → C t pt ≡ pt → t ≡ I
    fresh (v here) _ _ = refl
    fresh (v (old _)) _ ()
    fresh pt e _ with sound e
    ... | ()
    fresh (rec _ _) _ ()

  unique : (e : Pure X) → Check (λ _ → pt) e I → Trace e → e ≡ registered
  unique e h claim with shape e claim
  ... | t , refl , z rewrite fresh t (forced h) z = refl

  -- A different open section proves exactly the same point law.
  other : Pure X
  other = call I (call pt (arg tt) I) I

  typed : Check (λ _ → pt) (other {X}) I
  typed = use I I (use pt I (input tt))

  agrees : AtPoint (other {X})
  agrees = via compute compute

  changed : Trace (other {X}) → ⊥
  changed ()

  different : other {X} ≃ registered → ⊥
  different h with invariant h
  ... | ()

-- A weaker, motive-independent test. After substituting the point,
-- require just one constructor contraction with right side b. The
-- point claim need not name the registered motive. Work modulo beta
-- in the conclusion. No assumption about the kernel's rule profiler.
module Single where
  open import Wall1.ImageUnit using (vanish)
  private
    void : {T : Set} → ⊥ → T
    void ()

    seed : ∀ {i : Motive X} → Check (λ _ → pt) (arg tt) i → i ≈ pt
    seed (input tt) = same
    seed (conv p q) = chain (flip q) (seed p)

    invert : ∀ {A : Motive (More X)} {z i} →
             Check (λ _ → pt) (call A (arg tt) z) i →
             Σ (A [ pt ] ≈ pt) (λ _ → A [ z ] ≈ i)
    invert (use _ _ h) = seed h , same
    invert (conv h k) with invert h
    ... | p , q = p , chain q k

    variable-result : (s t : Tm X) (x : X) → rec s t ≈ v x →
                      Σ (s ≈ v x) (λ _ → t ≈ pt)
    variable-result s t x h with nf t in eq | sound h
    ... | pt | p = complete p , complete eq
    ... | v _ | ()
    ... | rec _ _ | ()

    reflect : (A : Motive X) (q : Tm X) → (q ≈ pt → ⊥) → A [ q ] ≈ pt → A ≈ pt
    reflect (v here) q live h = void (live h)
    reflect (v (old x)) q live h = void (Probe.distinct x h)
    reflect pt q live h = same
    reflect (rec a b) q live h with vanish (a [ q ]) (b [ q ]) h
    ... | p , r = chain (both (reflect a q live p) (reflect b q live r)) (beta pt)

    -- A motive taking the point to the point and returning a fresh
    -- variable at q can only be the argument itself. This forces q too.
    identify : (A : Motive (More X)) (q : Motive X) → (q ≈ pt → ⊥) →
               A [ pt ] ≈ pt → A [ q ] ≈ I → Σ (A ≈ I) (λ _ → q ≈ I)
    identify (v here) q l p r = same , r
    identify (v (old x)) q l p r = void (Probe.distinct x p)
    identify pt q l p r = void (Probe.distinct here (flip r))
    identify (rec a b) q l p r with vanish (a [ pt ]) (b [ pt ]) p |
                                     variable-result (a [ q ]) (b [ q ]) here r
    ... | (pa , _) | (ra , rb) with identify a q l pa ra
    ...   | u , v′ = chain (both u (reflect b q l rb)) (beta I) , v′

  one-call : (A : Motive (More X)) (q : Motive X) →
             Check (λ _ → pt) (call A (arg tt) q) I →
             call A (arg tt) q ≃ Literal.registered
  one-call A q h with invert h
  ... | p , r with identify A q live p r
    where
    live : q ≈ pt → ⊥
    live k = Probe.distinct here (chain (flip r) (chain (respect
      (λ { here → k ; (old _) → same }) A) p))
  ...   | u , v′ = inside u rid v′

  One : Pure X → Set
  One {X} e = Σ (Motive (More X)) (λ A → sub (ins pt) arg e ≡ call A (arg tt) pt)

  unique : (e : Pure X) → Check (λ _ → pt) e I → One e → e ≃ Literal.registered
  unique (arg _) h (_ , ())
  unique (call A (call _ _ _) q) h (_ , ())
  unique (call A (arg tt) q) h _ = one-call A q h

  two : One (Literal.other {X}) → ⊥
  two (_ , ())

  -- Raw traces may change under inserting an already reducible call.
  -- Count only calls still live in the OPEN body. The following test
  -- is invariant under the full direct beta congruence.
  open import Wall1.ImagePayload using (erase)

  zero-index : ∀ {e : Pure X} {i} → Check (λ _ → pt) e i → depth e ≡ zero → i ≈ pt
  zero-index (input tt) _ = same
  zero-index (conv h eq) p = chain (flip eq) (zero-index h p)
  zero-index (use A z h) p with nf z in eq
  ... | pt = chain (respect (λ { here → complete eq ; (old _) → same }) A) (zero-index h p)
  ... | v _ with p
  ...   | ()
  zero-index (use A z h) p | rec _ _ with p
  ...   | ()

  lower : ∀ {e : Pure X} → Check (λ _ → pt) e I → depth e ≡ zero → ⊥
  lower h p = Probe.distinct here (zero-index h p)

  private
    last : ∀ {e : Pure X} (A : Motive (More X)) (z : Motive X) →
           Check (λ _ → pt) e (A [ pt ]) → A [ z ] ≈ I →
           suc (depth e) ≡ suc zero → call A e z ≃ Literal.registered
    last {e = e} A z h k p = via (inside same (erase e d) same)
      (one-call A z (conv (use A z (conv (input tt) (flip (zero-index h d)))) k))
      where
      inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
      inj refl = refl
      d = inj p

    minimal : ∀ {e : Pure X} {i} → Check (λ _ → pt) e i → i ≈ I →
              depth e ≡ suc zero → e ≃ Literal.registered
    minimal (input tt) k ()
    minimal (conv h eq) k p = minimal h (chain eq k) p
    minimal (use A z h) k p with nf z in eq
    ... | pt = via (inside same rid (complete eq)) (via compute
      (minimal h (chain (respect (λ { here → flip (complete eq) ; (old _) → same }) A) k) p))
    ... | v _ = last A z h k p
    ... | rec _ _ = last A z h k p

  characterize : ∀ {e : Pure X} → Check (λ _ → pt) e I → depth e ≡ suc zero →
                 e ≃ Literal.registered
  characterize h = minimal h same

  converse : ∀ {e : Pure X} → e ≃ Literal.registered → depth e ≡ suc zero
  converse = invariant
