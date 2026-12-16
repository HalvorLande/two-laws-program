{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutPanel where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutTrace hiding (_,_)
open import Agda.Builtin.Sigma using (_,_)
open import Wall1.ReadoutLiteral
open import Wall1.ReadoutCompile using (Image; emit; selector; readout; predicate; shape; amount)
open import Wall1.ReadoutReceiptFlow using (Flow; erase; place-map; unique; settle)
open import Wall1.ReadoutReceiptPrefix using (independent)
open import Wall1.CoverPrefixPanel using (place; public-body; template; one-erases)
open import Wall1.CoverForward using (Presented)
open import Wall1.ReflectFixed using (Public)
import Wall1.ReadoutFresh as Fresh
import Wall1.CoverPrefix as N
import Wall1.CoverErase as E
import Wall1.ReflectSelector as R
import Wall1.SpecializeDiamond as S
import Wall1.ReflectReduction as D
import Wall1.ConsumerSyntax as K
import Wall1.CoverConversion as Conv
import LawV2.GenericSubstitutionNaturality as G
open G using (KTm; Sub; _∘_)
open S using (via; respect; stay)

-- Target judgments may use authorized changes of type. Raw programs
-- may insert any number of *fully applied* identity-body transports.
-- No assumption of stock checking at the changed type is required.
private variable
  V : Set
  p : Policy
  a b t : KTm N.Name
  e : Expr

unchanged : ∀ {σ τ : Sub N.Name V} → Public N.ar 0 b → N.count N.weight b ≡ 0 →
            Flow t b → σ N.P ≡ τ N.P → G.subst σ t S.≈ G.subst τ t
unchanged {σ = σ} {τ} h n f q = via (S.move σ (erase f))
  (via (S.by-eq (independent {ω = N.weight} {σ = σ} {τ} h n
    (λ { N.P _ → q ; N.x () ; N.y () ; N.v () ; N.w () }))) (S.back (S.move τ (erase f))))

silent : ∀ {σ τ : Sub N.Name V} → Der p Γ (inputs 2) e unit-type →
         Flow t (emit e) → σ N.P ≡ τ N.P → G.subst σ t S.≈ G.subst τ t
silent {σ = σ} {τ} d = unchanged {σ = σ} {τ} (shape (readout d)) (amount (readout d))

silent-type : ∀ {i} {σ τ : Sub N.Name V} → Der p Γ (inputs 2) e (sort i) →
              Flow t (emit e) → σ N.P ≡ τ N.P → G.subst σ t S.≈ G.subst τ t
silent-type {σ = σ} {τ} d = unchanged {σ = σ} {τ} (shape (predicate d)) (amount (predicate d))

private
  pointwise : Flow t b → Conv.Agree (place-map t) (place-map b)
  pointwise h R.P = S.same
  pointwise h R.v = S.same
  pointwise h R.w = S.same
  pointwise h R.S = respect (S.lam (stay _) ∘ S.lam (stay _)) (respect (S.ren place) (erase h))
  pointwise h R.z = S.same
  pointwise h R.b = S.same

module Counted {e t} (c : Image N.ar N.weight 0 (emit e) 1) (f : Flow t (emit e)) where
  visible = shape c

  reaches : t S.↠ emit e
  reaches = settle f visible

  count : ∀ {u} → Public N.ar 0 u → t S.≈ u → N.count N.weight u ≡ 1
  count h q with unique f visible h q
  ... | refl = amount c

  erasing : E.Erases (template (emit e))
  erasing = one-erases visible (amount c)

  collapse : G.subst (place-map t) R.long S.≈ G.subst (place-map t) E.mask
  collapse = via (Conv.sub (pointwise f) R.long)
    (via (E.concealed (public-body visible) erasing)
      (S.back (Conv.sub (pointwise f) E.mask)))

  admitted : Presented R.ar (G.subst (place-map t) R.long)
  admitted with E.delivered (public-body visible) erasing
  ... | u , h , q = u , h , via (Conv.sub (pointwise f) R.long) q

module Body {p e t} (d : Der p Γ (inputs 2) e A) (f : Flow t (emit e)) where
  open Counted {e = e} (selector d) f public

module Extended {Ξ p e t} (h : Fresh.Prefix Ξ) (d : Der p Ξ (inputs 2) e A)
                (f : Flow t (emit e)) where
  open Counted {e = e} (Fresh.data-count h d) f public

silent-extended : ∀ {Ξ} {σ τ : Sub N.Name V} → Fresh.Prefix Ξ → Der p Ξ (inputs 2) e unit-type →
                  Flow t (emit e) → σ N.P ≡ τ N.P → G.subst σ t S.≈ G.subst τ t
silent-extended {σ = σ} {τ} h d = unchanged {σ = σ} {τ = τ}
  (shape (Fresh.unit-count h d)) (amount (Fresh.unit-count h d))

-- Quantify over the whole class, even allowing the optional policies.
-- The same checked pair works for every row, hence for any subfamily.
fails : (∀ {t T} → D.Strict E.L t T →
        (∀ {p e u} → Der p Γ (inputs 2) e A → Flow u (emit e) →
         Presented R.ar (G.subst (place-map u) t)) → Presented R.ar t) → K.Empty
fails h with h E.long-checks Body.admitted
... | u , p , q = R.invisible p q

fails-extended : (∀ {t T} → D.Strict E.L t T →
        (∀ {Ξ p e u} → Fresh.Prefix Ξ → Der p Ξ (inputs 2) e A → Flow u (emit e) →
         Presented R.ar (G.subst (place-map u) t)) → Presented R.ar t) → K.Empty
fails-extended h with h E.long-checks Extended.admitted
... | u , p , q = R.invisible p q
