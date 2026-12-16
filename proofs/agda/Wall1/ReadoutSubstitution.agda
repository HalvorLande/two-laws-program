{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutSubstitution where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutTrace
open import Wall1.TransportAnchor using (pi; lam; app; sigma; pair; fst; snd)

lift-name : ∀ ρ r i → push star ρ (lift r i) ≡ push star (λ j → ρ (r j)) i
lift-name ρ r zero = refl
lift-name ρ r (suc i) = refl

-- The trace reads under motive binders, so every change of
-- environment must commute with the extra Unit entry.
mutual
  same-env : ∀ μ {ρ τ} → (∀ i → ρ i ≡ τ i) → ∀ t → val μ ρ t ≡ val μ τ t
  same-env μ h (local i) = h i
  same-env μ h (meta i as) = cong (run (μ i)) (same-list μ h as)
  same-env μ {ρ} {τ} h (elim A b t) rewrite same-env μ {push star ρ} {push star τ}
      (λ { zero → refl ; (suc i) → h i }) A
    | same-env μ h b | same-env μ h t = refl
  same-env μ h (sort _) = refl
  same-env μ h (unit-type) = refl
  same-env μ h (point) = refl
  same-env μ h (pi _ _) = refl
  same-env μ h (lam _ _) = refl
  same-env μ h (app _ _) = refl
  same-env μ h (sigma _ _) = refl
  same-env μ h (pair _ _ _) = refl
  same-env μ h (fst _) = refl
  same-env μ h (snd _) = refl

  same-list : ∀ μ {ρ τ} → (∀ i → ρ i ≡ τ i) → ∀ ts → vals μ ρ ts ≡ vals μ τ ts
  same-list μ h [] = refl
  same-list μ h (t ∷ ts) rewrite same-env μ h t | same-list μ h ts = refl

mutual
  rename-law : ∀ μ ρ r e → val μ ρ (rename r e) ≡ val μ (λ i → ρ (r i)) e
  rename-law μ ρ r (local i) = refl
  rename-law μ ρ r (meta i as) = cong (run (μ i)) (renames-law μ ρ r as)
  rename-law μ ρ r (elim A b t) rewrite rename-law μ ρ r b | rename-law μ ρ r t
    | rename-law μ (push star ρ) (lift r) A =
      cong (λ u → branch u (val μ (λ i → ρ (r i)) b) (val μ (λ i → ρ (r i)) t))
        (same-env μ {λ i → push star ρ (lift r i)} {push star (λ i → ρ (r i))}
          (lift-name ρ r) A)
  rename-law μ ρ r (sort _) = refl
  rename-law μ ρ r unit-type = refl
  rename-law μ ρ r point = refl
  rename-law μ ρ r (pi _ _) = refl
  rename-law μ ρ r (lam _ _) = refl
  rename-law μ ρ r (app _ _) = refl
  rename-law μ ρ r (sigma _ _) = refl
  rename-law μ ρ r (pair _ _ _) = refl
  rename-law μ ρ r (fst _) = refl
  rename-law μ ρ r (snd _) = refl

  renames-law : ∀ μ ρ r es → vals μ ρ (renames r es) ≡ vals μ (λ i → ρ (r i)) es
  renames-law μ ρ r [] = refl
  renames-law μ ρ r (a ∷ as) rewrite rename-law μ ρ r a | renames-law μ ρ r as = refl

above : ∀ μ ρ δ {τ} → (∀ i → val μ ρ (δ i) ≡ τ i) →
        ∀ i → val μ (push star ρ) (under δ i) ≡ push star τ i
above μ ρ δ h zero = refl
above μ ρ δ h (suc i) = trans (rename-law μ (push star ρ) suc (δ i)) (h i)

mutual
  local-law : ∀ μ ρ δ {τ} → (∀ i → val μ ρ (δ i) ≡ τ i) →
              ∀ e → val μ ρ (plug δ e) ≡ val μ τ e
  local-law μ ρ δ h (local i) = h i
  local-law μ ρ δ h (meta i as) = cong (run (μ i)) (locals-law μ ρ δ h as)
  local-law μ ρ δ {τ} h (elim A b t)
    rewrite local-law μ ρ δ h b | local-law μ ρ δ h t
          | local-law μ (push star ρ) (under δ) {push star τ} (above μ ρ δ h) A = refl
  local-law μ ρ δ h (sort _) = refl
  local-law μ ρ δ h unit-type = refl
  local-law μ ρ δ h point = refl
  local-law μ ρ δ h (pi _ _) = refl
  local-law μ ρ δ h (lam _ _) = refl
  local-law μ ρ δ h (app _ _) = refl
  local-law μ ρ δ h (sigma _ _) = refl
  local-law μ ρ δ h (pair _ _ _) = refl
  local-law μ ρ δ h (fst _) = refl
  local-law μ ρ δ h (snd _) = refl

  locals-law : ∀ μ ρ δ {τ} → (∀ i → val μ ρ (δ i) ≡ τ i) →
               ∀ es → vals μ ρ (plugs δ es) ≡ vals μ τ es
  locals-law μ ρ δ h [] = refl
  locals-law μ ρ δ h (a ∷ as)
    rewrite local-law μ ρ δ h a | locals-law μ ρ δ h as = refl

at : ∀ μ ρ D t → val μ ρ (inst D t) ≡ val μ (push (val μ ρ t) ρ) D
at μ ρ D t = local-law μ ρ (push t local)
  {push (val μ ρ t) ρ} (λ { zero → refl ; (suc i) → refl }) D

push-law : ∀ μ ρ δ {τ} → (∀ i → val μ ρ (δ i) ≡ τ i) →
           ∀ a i → val μ ρ (push a δ i) ≡ push (val μ ρ a) τ i
push-law μ ρ δ h a zero = refl
push-law μ ρ δ h a (suc i) = h i

load-law : ∀ μ ρ δ {τ} → (∀ i → val μ ρ (δ i) ≡ τ i) →
           ∀ as i → val μ ρ (load δ as i) ≡ load τ (vals μ ρ as) i
load-law μ ρ δ h [] = h
load-law μ ρ δ h (a ∷ as) = load-law μ ρ (push a δ) (push-law μ ρ δ h a) as

application : ∀ μ ρ e as →
  val μ ρ (apply e as) ≡ val μ (load base (vals μ ρ as)) e
application μ ρ e as = local-law μ ρ (load pad as)
  (load-law μ ρ pad {base} (λ i → refl) as) e

mutual
  slot-law : ∀ μ σ ρ e → val μ ρ (act σ e) ≡ val (pull μ σ) ρ e
  slot-law μ σ ρ (local i) = refl
  slot-law μ σ ρ (meta i as) rewrite application μ ρ (σ i) (acts σ as)
                                     | slots-law μ σ ρ as = refl
  slot-law μ σ ρ (elim A b t) rewrite slot-law μ σ ρ b | slot-law μ σ ρ t
    | slot-law μ σ (push star ρ) A = refl
  slot-law μ σ ρ (sort _) = refl
  slot-law μ σ ρ unit-type = refl
  slot-law μ σ ρ point = refl
  slot-law μ σ ρ (pi _ _) = refl
  slot-law μ σ ρ (lam _ _) = refl
  slot-law μ σ ρ (app _ _) = refl
  slot-law μ σ ρ (sigma _ _) = refl
  slot-law μ σ ρ (pair _ _ _) = refl
  slot-law μ σ ρ (fst _) = refl
  slot-law μ σ ρ (snd _) = refl

  slots-law : ∀ μ σ ρ es → vals μ ρ (acts σ es) ≡ vals (pull μ σ) ρ es
  slots-law μ σ ρ [] = refl
  slots-law μ σ ρ (a ∷ as) rewrite slot-law μ σ ρ a | slots-law μ σ ρ as = refl

-- Pointwise equality on every raw argument list, not equality of
-- Agda functions. Another substitution may follow without any bound.
compose : ∀ μ σ δ i vs → run (pull (pull μ σ) δ i) vs ≡
                            run (pull μ (λ j → act σ (δ j)) i) vs
compose μ σ δ i vs = sym (slot-law μ σ (load base vs) (δ i))


-- Congruence respects the class, including plugging an arbitrary
-- predicate. Counting raw occurrences in the two types would be
-- unsound, because computing an eliminator drops its motive.
through-class : ∀ μ ρ D {a b} → kind (val μ ρ a) ≡ kind (val μ ρ b) →
                kind (val μ ρ (inst D a)) ≡ kind (val μ ρ (inst D b))
through-class μ ρ D {a} {b} h rewrite at μ ρ D a | at μ ρ D b =
  vary μ {push (val μ ρ a) ρ} {push (val μ ρ b) ρ}
    (λ { zero → h ; (suc _) → refl }) D

equal : ∀ μ ρ {a b} → a ≈ b → kind (val μ ρ a) ≡ kind (val μ ρ b)
equal μ ρ same = refl
equal μ ρ (motive-step _) = refl
equal μ ρ (argument _) = refl
equal μ ρ compute = refl
equal μ ρ (back h) = sym (equal μ ρ h)
equal μ ρ (chain h k) = trans (equal μ ρ h) (equal μ ρ k)
equal μ ρ (through D {a} {b} h) = through-class μ ρ D {a} {b} (equal μ ρ h)

-- In particular constructor transport into any predicate leaves the
-- evidence trace intact. This does not grant the converse retyping.
transport : ∀ μ ρ D {A b t} →
  Good (kind (val μ ρ (inst D (elim A b point)))) t →
  Good (kind (val μ ρ (inst D b))) t
transport μ ρ D {A} {b} {t} = subst (λ k → Good k t)
  (equal μ ρ (through D (compute {A} {b})))
