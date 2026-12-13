{-# OPTIONS --safe --without-K #-}

module Wall1.ImageSection where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Wall1.HandoffRepresentation
  using (Scope; Responses; sym; cong; _∙_; module Test)

-- Equality of maps is the comparison supplied by the scope. A context
-- can be a hypothetical telescope. No eligibility as a small type follows.
module Split (C : Scope) where
  open Scope C
  module At {H A : Obj} (p : Hom A H) (i : Hom H A) (back : p ∘ i ≡ id) where
    private variable X Y : Obj

    reset : Hom A A
    reset = i ∘ p

    recover : (a : Hom X H) → p ∘ (i ∘ a) ≡ a
    recover a = sym (assoc p i a) ∙ cong (_∘ a) back ∙ left a

    stable : (x : Hom X A) (s : Hom Y X) → (reset ∘ x) ∘ s ≡ reset ∘ (x ∘ s)
    stable = assoc reset

    idempotent : reset ∘ reset ≡ reset
    idempotent = assoc i p reset ∙ cong (i ∘_) (recover p)

    same-input : (x y : Hom X A) → p ∘ x ≡ p ∘ y → reset ∘ x ≡ reset ∘ y
    same-input x y e = assoc i p x ∙ cong (i ∘_) e ∙ sym (assoc i p y)

    same-output : (x y : Hom X A) → reset ∘ x ≡ reset ∘ y → p ∘ x ≡ p ∘ y
    same-output x y e = sym (recover (p ∘ x)) ∙
      cong (p ∘_) (sym (assoc i p x) ∙ e ∙ assoc i p y) ∙ recover (p ∘ y)

    -- A response may itself be an arbitrary linked collection of
    -- observations. This tests the entire generic response in one go.
    module Client (W : Responses C) (u : Responses.R W A) where
      open Responses W
      module T = Test C W
      open T.From u using (Normalize; Compression)

      Factors : Set
      Factors = Σ (R H) (λ v → v [ p ] ≡ u)

      descend : u [ reset ] ≡ u → Factors
      descend e = u [ i ] , (sym (action u i p) ∙ e)

      unique : (v : R H) → v [ p ] ≡ u → v ≡ u [ i ]
      unique v e = sym (unit v) ∙ cong (v [_]) (sym back) ∙
                   action v p i ∙ cong (_[ i ]) e

      invariant : Factors → u [ reset ] ≡ u
      invariant (v , e) = action u i p ∙ cong (_[ p ]) (sym (unique v e)) ∙ e

      -- Even if there is no factorization on A, it holds on every
      -- input already in the graph. This needs no cancellation for u.
      on-graph : (x : Hom X A) → reset ∘ x ≡ x → u [ i ] [ p ∘ x ] ≡ u [ x ]
      on-graph x e = sym (action u i (p ∘ x)) ∙
                     cong (u [_]) (sym (assoc i p x) ∙ e)

      Reads : Set
      Reads = ∀ {Y} (x y : Hom Y A) → u [ x ] ≡ u [ y ] → p ∘ x ≡ p ∘ y

      -- A proposed endomap preserving such readings must keep p.
      -- Requiring controlled output then forces the reset, even without
      -- asking for idempotence or identifying equivalent presentations.
      module Proposal (reads : Reads) {n : Hom A A} (ok : u [ n ] ≡ u) where
        prefix : p ∘ n ≡ p
        prefix = reads n id (ok ∙ sym (unit u)) ∙ right p

        controlled : reset ∘ n ≡ n → n ≡ reset
        controlled graph = sym graph ∙ assoc i p n ∙ cong (i ∘_) prefix

        necessary : reset ∘ n ≡ n → u [ reset ] ≡ u
        necessary graph = cong (u [_]) (sym (controlled graph)) ∙ ok

      -- If the readings also recover the prefix, this particular split
      -- satisfies both normalization tests from HandoffRepresentation.
      module Exact (keeps : u [ reset ] ≡ u) (reads : Reads) where
        canonical : Normalize reset
        canonical = record
          { keeps = keeps
          ; merges = λ x y e → same-input x y (reads x y e) }

        -- In fact *any* successful normalizer already splits through H.
        -- It can select a different representative above each old input.
        module Any {n : Hom A A} (ok : Normalize n) where
          section : Hom H A
          section = n ∘ i

          open Proposal reads (Normalize.keeps ok) using (prefix)

          round : p ∘ section ≡ id
          round = sym (assoc p n i) ∙ cong (_∘ i) prefix ∙ back

          split : section ∘ p ≡ n
          split = assoc n i p ∙ Normalize.merges ok reset id
                  (keeps ∙ sym (unit u)) ∙ right n

          -- Only a separate eligibility grant yields a code here.
          compression : Eligible H → Compression H
          compression license = T.From.split u ok license p section split round

-- H = (P,b), F = (P,f). E evaluates at the point and R builds the
-- registered section. D displays both, with prefix B and section S.
-- K appends the registered section to the prefix. D may contain extra
-- evidence. We never infer equality of evidence from its endpoints.
module Linked (C : Scope) where
  open Scope C
  module Ports {H F D : Obj}
               (E : Hom F H) (R : Hom H F) (compute : E ∘ R ≡ id)
               (B : Hom D H) (S : Hom D F) (K : Hom H D)
               (forget : B ∘ K ≡ id) (build : S ∘ K ≡ R) where
    module A = Split C
    module Evaluate = A.At E R compute
    module Graph = A.At B K forget
    private variable X Y : Obj

    LinkedAt : Hom X D → Set
    LinkedAt x = E ∘ (S ∘ x) ≡ B ∘ x

    Controlled : Hom X D → Set
    Controlled x = S ∘ x ≡ R ∘ (B ∘ x)

    linked : (x : Hom X D) → Controlled x → LinkedAt x
    linked x e = cong (E ∘_) e ∙ Evaluate.recover (B ∘ x)

    stable-link : (x : Hom X D) (s : Hom Y X) → LinkedAt x → LinkedAt (x ∘ s)
    stable-link x s e = cong (E ∘_) (sym (assoc S x s)) ∙
                        sym (assoc E (S ∘ x) s) ∙ cong (_∘ s) e ∙ assoc B x s

    stable : (x : Hom X D) (s : Hom Y X) → Controlled x → Controlled (x ∘ s)
    stable x s e = sym (assoc S x s) ∙ cong (_∘ s) e ∙
                   assoc R (B ∘ x) s ∙ cong (R ∘_) (assoc B x s)

    prefix : (x : Hom X D) → B ∘ (Graph.reset ∘ x) ≡ B ∘ x
    prefix x = cong (B ∘_) (assoc K B x) ∙ Graph.recover (B ∘ x)

    section : (x : Hom X D) → S ∘ (Graph.reset ∘ x) ≡ R ∘ (B ∘ x)
    section x = cong (S ∘_) (assoc K B x) ∙ sym (assoc S K (B ∘ x)) ∙
                cong (_∘ (B ∘ x)) build

    produces : (x : Hom X D) → Controlled (Graph.reset ∘ x)
    produces x = section x ∙ cong (R ∘_) (sym (prefix x))

    -- On linked records, retaining the seed and evaluating the filler
    -- give the same rebuilt section. Neither says f itself is recovered.
    agree : (x : Hom X D) → LinkedAt x →
            Evaluate.reset ∘ (S ∘ x) ≡ S ∘ (Graph.reset ∘ x)
    agree x e = assoc R E (S ∘ x) ∙ cong (R ∘_) e ∙ sym (section x)

    replay : (x : Hom X D) → Controlled x → S ∘ (Graph.reset ∘ x) ≡ S ∘ x
    replay x e = section x ∙ sym e

    requires : (x : Hom X D) → S ∘ (Graph.reset ∘ x) ≡ S ∘ x → Controlled x
    requires x e = sym e ∙ section x

    -- A client reading only these two displays therefore descends on
    -- the controlled graph, even when the rest of D has hidden fields.
    module Display (W : Responses C) (u : Responses.R W D)
                   (only : ∀ {Y} (x y : Hom Y D) → B ∘ x ≡ B ∘ y →
                           S ∘ x ≡ S ∘ y → Responses._[_] W u x ≡ Responses._[_] W u y) where
      open Responses W using (_[_]; action)
      factor : (x : Hom X D) → Controlled x → u [ K ] [ B ∘ x ] ≡ u [ x ]
      factor x e = sym (action u K (B ∘ x)) ∙ cong (u [_]) (sym (assoc K B x)) ∙
                   only _ x (prefix x) (replay x e)

    fixed : (x : Hom X D) → Graph.reset ∘ x ≡ x → Controlled x
    fixed x e = requires x (cong (S ∘_) e)

    -- Joint separation is an additional test for the *whole* record.
    complete : (∀ {Y} (x y : Hom Y D) → B ∘ x ≡ B ∘ y → S ∘ x ≡ S ∘ y → x ≡ y) →
               (x : Hom X D) → Controlled x → Graph.reset ∘ x ≡ x
    complete joint x e = joint _ x (prefix x) (replay x e)

    -- A client retaining the arbitrary filler as well as the seed can
    -- forbid every nonidentity endomap, without selecting a new image.
    rigid : (∀ {Y} (x y : Hom Y D) → B ∘ x ≡ B ∘ y → S ∘ x ≡ S ∘ y → x ≡ y) →
            (n : Hom D D) → B ∘ n ≡ B → S ∘ n ≡ S → n ≡ id
    rigid joint n b s = joint n id (b ∙ sym (right B)) (s ∙ sym (right S))

-- A direct open control at P = constant Unit. The parameter X names
-- earlier Unit inputs. An arbitrary filler is a term with one fresh
-- argument, not a first-class function or a new public declaration.
module Direct where
  open import LawV2.SelfContainmentGenerativity using (⊥)
  open import Wall1.PointSyntax
    using (Tm; pt; v; rec; plug; compose; _≈_; same; beta; both; along; chain; flip)
  open import Wall1.SuffixSyntax using (More; here; old; wk; drop; lift; eval; image; _[_])
  open import Wall1.ChoiceSyntax using (invariant)
  private variable X Y : Set

  E : Tm (More X) → Tm X
  E f = f [ pt ]

  R : Tm X → Tm (More X)
  R b = rec (wk b) (v here)

  N : Tm (More X) → Tm (More X)
  N f = R (E f)

  compute : (b : Tm X) → E (R b) ≈ b
  compute b rewrite drop b pt = beta b

  E-stable : (σ : X → Tm Y) (f : Tm (More X)) → E (plug (lift σ) f) ≡ plug σ (E f)
  E-stable σ f = image σ f pt

  R-stable : (σ : X → Tm Y) (b : Tm X) → plug (lift σ) (R b) ≡ R (plug σ b)
  R-stable σ b = cong (λ t → rec t (v here))
    (compose (λ x → v (old x)) (lift σ) b ∙ sym (compose σ (λ y → v (old y)) b))

  N-stable : (σ : X → Tm Y) (f : Tm (More X)) → plug (lift σ) (N f) ≡ N (plug (lift σ) f)
  N-stable σ f = R-stable σ (E f) ∙ cong R (sym (E-stable σ f))

  merges : {f g : Tm (More X)} → E f ≈ E g → N f ≈ N g
  merges e = both (along (λ x → v (old x)) e) same

  reflects : {f g : Tm (More X)} → N f ≈ N g → E f ≈ E g
  reflects {f = f} {g} e =
    chain (flip (compute (E f))) (chain (along (eval pt) e) (compute (E g)))

  idempotent : (f : Tm (More X)) → N (N f) ≈ N f
  idempotent f = merges {f = N f} {f} (compute (E f))

  -- f(z) = z has the required value b = * but rebuilding it changes
  -- its open answer. This failure persists with any earlier parameters.
  linked : E {X} (v here) ≈ pt
  linked = same

  lost : N {X} (v here) ≈ v here → ⊥
  lost e with invariant e
  ... | ()

  no-recovery : (∀ f g → E {X} f ≈ E g → f ≈ g) → ⊥
  no-recovery all = lost (all (R pt) (v here) (compute pt))
