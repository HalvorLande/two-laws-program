{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.FirstMotion where

-- Locate a first moving return in the *post*-commitment diagram.
-- V and E may include new charts and new comparisons. X indexes the
-- inherited payloads at the reference chart. No injectivity of inherit,
-- no finite carrier and no path constructor in the object language are
-- required. Only the extraction algorithm needs decisions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; retEq; secEq)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (Bool; true; false; not; false≢true; true≢false; notEquiv)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import Wall1.FreeComparison as Free
import Wall1.PublicTransport as Public

module Audit {V E : Type₀} (s t : E → V) (P : V → Type₀)
             (a : (e : E) → P (s e) ≃ P (t e)) (r : V)
             (route : (v : V) → Free.Graph.Walk s t r v)
             {X : Type₀} (inherit : X → P r) where
  module M = Public.Snapshot s t P a r
  open M using (Fixed; Moving; send)
  open M.G using (Walk; start; forward; backward)
  open M.L.Trace r using (action)

  Old : P r → Type₀
  Old y = Σ[ x ∈ X ] (inherit x ≡ y)

  Fresh : P r → Type₀
  Fresh y = Old y → ⊥

  -- A chosen standard of comparison, normalized even when the
  -- reference route at r is not empty.
  seed : X → P r
  seed x = invEq (action (route r)) (inherit x)

  at : (v : V) → X → P v
  at v x = send (route v) (seed x)

  origin : (x : X) → at r x ≡ inherit x
  origin x = secEq (action (route r)) (inherit x)

  Good : E → X → Type₀
  Good e x = fst (a e) (at (s e) x) ≡ at (t e) x

  Discrepancy : Type₀
  Discrepancy = Σ[ e ∈ E ] Σ[ x ∈ X ] (Good e x → ⊥)

  -- At least TWO fresh values in a single orbit, with a witness of
  -- the return relating them. Size of the complement alone never
  -- suffices to exhibit motion.
  Pair : Type₀
  Pair = Σ[ y ∈ P r ] Σ[ w ∈ Walk r r ]
    (Fresh y × Fresh (send w y) × (send w y ≡ y → ⊥))

  -- In the absence of a discrepancy, all old values are fixed.
  kept : ((e : E) (x : X) → Good e x) → (x : X) → Fixed (inherit x)
  kept ok x = subst Fixed (origin x)
    (M.Connected.R.propagate route (λ v → at v x) (λ e → ok e x))

  seed-id : (x : X) → Fixed (inherit x) → seed x ≡ inherit x
  seed-id x h = sym (cong (invEq (action (route r))) (h (route r)))
                ∙ retEq (action (route r)) (inherit x)

  same : (v : V) (x : X) → Fixed (inherit x) → at v x ≡ send (route v) (inherit x)
  same v x h = cong (send (route v)) (seed-id x h)

  all-good : ((x : X) → Fixed (inherit x)) → (e : E) (x : X) → Good e x
  all-good h e x =
    cong (fst (a e)) (same (s e) x (h x))
    ∙ M.steady (forward e (route (s e))) (route (t e)) _ (h x)
    ∙ sym (same (t e) x (h x))

  -- Conversely a failed comparison really does yield motion, since
  -- both sides of the test were obtained along specified routes.
  from-discrepancy : Discrepancy → Moving
  from-discrepancy (e , x , ne) =
    M.Connected.failed-moves route (e , seed x , ne)

  from-pair : Pair → Moving
  from-pair (y , w , _ , _ , moved) = y , w , moved

  -- A reversible comparison also moves the image of a moved value.
  again : (w : Walk r r) (y : P r) →
          (send w y ≡ y → ⊥) → send w (send w y) ≡ send w y → ⊥
  again w y ne eq = ne (sym (retEq (action w) (send w y))
    ∙ cong (invEq (action w)) eq ∙ retEq (action w) y)

  outside : ((x : X) → Fixed (inherit x)) → (w : Walk r r) (y : P r) →
            (send w y ≡ y → ⊥) → Fresh y
  outside all w y ne (x , eq) = ne (subst Fixed eq (all x) w)

  two-fresh : ((x : X) → Fixed (inherit x)) → Moving → Pair
  two-fresh all (y , w , ne) = y , w , outside all w y ne ,
                                      outside all w _ (again w y ne) , ne

  one-insufficient : ((x : X) → Fixed (inherit x)) →
    ((y z : P r) → Fresh y → Fresh z → y ≡ z) → Moving → ⊥
  one-insufficient all one m with two-fresh all m
  ... | y , w , hy , hz , ne = ne (one _ _ hz hy)

  -- A certificate of agreement may cover just part of the graph.
  -- Every reported discrepancy lies outside that part.
  new-edge : (Covered : E → Type₀) →
    ((e : E) → Covered e → (x : X) → Good e x) →
    (d : Discrepancy) → Covered (fst d) → ⊥
  new-edge covered ok (e , x , ne) h = ne (ok e h x)

  -- Scan an actual trace backwards for a divergence from the reference
  -- assignments. No census of paths, values, or legal futures occurs.
  module Decide (equal : (v : V) (x y : P v) → Dec (x ≡ y)) where
    blame : (x : X) {v : V} (w : Walk r v) →
            (send w (at r x) ≡ at v x → ⊥) → Discrepancy
    blame x start ne = rec (ne refl)
    blame x (forward e w) ne with equal (s e) (send w (at r x)) (at (s e) x)
    ... | no bad = blame x w bad
    ... | yes h = e , x , λ g → ne (cong (fst (a e)) h ∙ g)
    blame x (backward e w) ne with equal (t e) (send w (at r x)) (at (t e) x)
    ... | no bad = blame x w bad
    ... | yes h = e , x , λ g → ne
      (cong (invEq (a e)) (h ∙ sym g) ∙ retEq (a e) (at (s e) x))

    caught : (y : P r) (w : Walk r r) → (send w y ≡ y → ⊥) → Old y → Discrepancy
    caught y w ne (x , h) = blame x w (λ eq →
      ne (cong (send w) (sym (origin x ∙ h)) ∙ eq ∙ origin x ∙ h))

    classify : ((y : P r) → Dec (Old y)) → Moving → Discrepancy ⊎ Pair
    classify member (y , w , ne) with member y
    ... | yes h = inl (caught y w ne h)
    ... | no hy with member (send w y)
    ...   | yes k = inl (caught (send w y) w (again w y ne) k)
    ...   | no hz = inr (y , w , hy , hz , ne)

-- Existing arrows stay covered under the commitment square. This
-- special case fixes the graph. Added links will be treated separately.
module Unchanged {V E : Type₀} (s t : E → V) {P D : V → Type₀}
    (a : (e : E) → P (s e) ≃ P (t e))
    (b : (e : E) → D (s e) ≃ D (t e))
    (push : (v : V) → P v → D v)
    (square : (e : E) (x : P (s e)) →
              fst (b e) (push (s e) x) ≡ push (t e) (fst (a e) x))
    (r : V) (route : (v : V) → Free.Graph.Walk s t r v) where
  module S = Public.Step s t a b push square r
  module A = Audit s t D b r route (push r)
  module Prior = S.Old.Connected route

  necessary : Prior.R.Flat → S.New.Moving → A.Pair
  necessary flat = A.two-fresh (λ x → S.fixed x (Prior.flat-fixes flat x))

  impossible : Prior.R.Flat →
    ((y z : D r) → A.Fresh y → A.Fresh z → y ≡ z) → S.New.Moving → ⊥
  impossible flat = A.one-insufficient (λ x → S.fixed x (Prior.flat-fixes flat x))

-- Add arbitrary new edges on existing vertices. Compare them to
-- lifted OLD routes, so a failure on an inherited value cannot be
-- blamed on an old edge simply by changing reference paths.
module Growth {V E J : Type₀} (s t : E → V) (u v : J → V)
    {P D : V → Type₀}
    (a : (e : E) → P (s e) ≃ P (t e))
    (b : (e : E) → D (s e) ≃ D (t e))
    (extra : (j : J) → D (u j) ≃ D (v j))
    (push : (i : V) → P i → D i)
    (square : (e : E) (x : P (s e)) →
              fst (b e) (push (s e) x) ≡ push (t e) (fst (a e) x))
    (r : V) (route : (i : V) → Free.Graph.Walk s t r i) where
  module U = Unchanged s t a b push square r route
  module Old = U.S.New.G

  src dst : E ⊎ J → V
  src (inl e) = s e
  src (inr j) = u j
  dst (inl e) = t e
  dst (inr j) = v j

  label : (e : E ⊎ J) → D (src e) ≃ D (dst e)
  label (inl e) = b e
  label (inr j) = extra j

  module G = Free.Graph src dst
  include : {i : V} → Old.Walk r i → G.Walk r i
  include Old.start = G.start
  include (Old.forward e w) = G.forward (inl e) (include w)
  include (Old.backward e w) = G.backward (inl e) (include w)

  module A = Audit src dst D label r (λ i → include (route i)) (push r)
  module Big = A.M

  agrees : {i : V} (w : Old.Walk r i) (y : D r) →
           Big.send (include w) y ≡ U.S.New.send w y
  agrees Old.start y = refl
  agrees (Old.forward e w) y = cong (fst (b e)) (agrees w y)
  agrees (Old.backward e w) y = cong (invEq (b e)) (agrees w y)

  Broken : Type₀
  Broken = Σ[ j ∈ J ] Σ[ x ∈ P r ] (A.Good (inr j) x → ⊥)

  force : Broken → Big.Moving
  force (j , x , ne) = A.from-discrepancy (inr j , x , ne)

  module Flat (flat : U.Prior.R.Flat) where
    fixed : (z : P r) → U.S.New.Fixed (push r z)
    fixed z = U.S.fixed z (U.Prior.flat-fixes flat z)

    at-old : (i : V) (z : P r) → A.at i z ≡ U.S.New.send (route i) (push r z)
    at-old i z = cong (Big.send (include (route i)))
       (sym (cong (invEq root) (agrees (route r) (push r z) ∙ fixed z (route r)))
        ∙ retEq root (push r z)) ∙ agrees (route i) (push r z)
      where root = Big.L.Trace.action r (include (route r))

    old : (e : E) (x : P r) → A.Good (inl e) x
    old e x =
      cong (fst (b e)) (at-old (s e) x)
      ∙ U.S.New.steady (Old.forward e (route (s e))) (route (t e)) (push r x) (fixed x)
      ∙ sym (at-old (t e) x)

    classify : ((i : V) (x y : D i) → Dec (x ≡ y)) →
               ((y : D r) → Dec (A.Old y)) → Big.Moving → Broken ⊎ A.Pair
    classify equal member m with A.Decide.classify equal member m
    ... | inl (inl e , x , ne) = rec (ne (old e x))
    ... | inl (inr j , x , ne) = inl (j , x , ne)
    ... | inr pair = inr pair

    safe : ((j : J) (x : P r) → A.Good (inr j) x) →
      ((y z : D r) → A.Fresh y → A.Fresh z → y ≡ z) → Big.Moving → ⊥
    safe h = A.one-insufficient (A.kept (λ { (inl e) → old e ; (inr j) → h j }))

-- Sharpness controls. First add a second, disagreeing route with
-- unchanged bits. Then change only the fiber, keeping both old routes.
module AddedLink where
  left right : Unit → Bool
  left _ = false
  right _ = true
  module G = Free.Graph left right
  route : (i : Bool) → G.Walk false i
  route false = G.start
  route true = G.forward tt G.start
  module C = Growth left right left right {λ _ → Bool} {λ _ → Bool}
      (λ _ → idEquiv Bool) (λ _ → idEquiv Bool) (λ _ → notEquiv)
      (λ _ x → x) (λ _ _ → refl) false route

  before : C.U.Prior.R.Flat
  before _ _ = refl

  broken : C.Broken
  broken = tt , false , true≢false

  moving : C.Big.Moving
  moving = C.force broken

  no-fresh : C.A.Pair → ⊥
  no-fresh (y , w , fresh , _) = fresh (y , refl)

module AddedValues where
  open Public.Extension
  module C = Unchanged {Bool} {Bool} (λ _ → false) (λ _ → true)
    {λ _ → Bool} {λ _ → Payload} (λ _ → idEquiv Bool) label
    (λ _ → saved) square false Free.Parallel.route

  pair : C.A.Pair
  pair = C.necessary Free.Parallel.flat moving
