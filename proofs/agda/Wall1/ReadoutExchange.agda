{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutExchange where

open import Agda.Builtin.Equality
open import Wall1.ReturnSyntax
open import Wall1.ReadoutLiteral
open import Wall1.ReadoutFresh
open import Wall1.ReadoutIndependence using (send)
open import Wall1.ReturnBoundary using (P)
open import Wall1.ConsumerSyntax using (Empty)

-- A genuine new predicate may record both the computation and
-- the evidence. The theorem applies with both names still free.
l = elim A w point
F : Expr → Expr
F a = meta 3 (a ∷ [])
q = meta 4 []
Ξ = Γ ▻ decl (A ∷ []) (sort 0) ▻ decl [] (F l)
extra : Prefix Ξ
extra = extend-receipt start A l

left-ok : Der basic Γ nil l A
left-ok = use (call (old (old last)) (more intro done)) (call last done) intro

before : Der basic Ξ nil q (F l)
before = call last done

after : Der basic Ξ nil q (F w)
after = send {a = A} {b = w} (F (local 0)) before

different : F l ≡ F w → Empty
different ()

-- No occurrence of the fresh heads can reach a payload result,
-- even after changing the evidence type as above.
independent : ∀ {p n e} → Der p Ξ (inputs n) e A → ∀ σ τ →
              σ 0 ≡ τ 0 → σ 1 ≡ τ 1 → σ 2 ≡ τ 2 → act σ e ≡ act τ e
independent = unaffected extra

-- For stacks of actual predicate/evidence pairs the old judgments
-- are conservative in both directions, with the very same expression.
open import Wall1.ReadoutTrace using (val; star; pred; _×_; _,_; cong; trans; subst; sym)
open import Wall1.ReadoutCompile using (ready; Valid; simple; branches)
open import Wall1.TransportAnchor using (pi; lam; app; sigma; pair; fst; snd)

data Stack : Context → Set where
  empty-stack : Stack Γ
  append-pair : ∀ {Ω} → Stack Ω → ∀ T a →
           Stack (Ω ▻ decl (T ∷ []) (sort 0) ▻ decl [] (meta (length Ω) (a ∷ [])))

prefix : ∀ {Ω} → Stack Ω → Prefix Ω
prefix empty-stack = start
prefix (append-pair s T a) = extend-receipt (prefix s) T a

embed : ∀ {Ω i d} → Stack Ω → Slot Γ i d → Slot Ω i d
embed empty-stack v = v
embed (append-pair s _ _) v = old (old (embed s v))

lift-old : ∀ {Ω p n e B} → Stack Ω → Der p Γ (inputs n) e B → Der p Ω (inputs n) e B
lift-old s = include (embed s)

private
  -- Send every new predicate to the constant Unit family and
  -- every corresponding witness to the point. This one assignment
  -- works for all finite stacks, without inspecting endpoints.
  pairwise : Images
  pairwise zero = unit-type
  pairwise 1 = point
  pairwise (suc (suc i)) = pairwise i

  reset : Images
  reset zero = P (local 0)
  reset 1 = v
  reset 2 = w
  reset (suc (suc (suc i))) = pairwise i

  open import Agda.Builtin.Sigma using (Σ) renaming (_,_ to pack)

  size : ∀ {Ω} → Stack Ω → Σ Nat (λ i → length Ω ≡ suc (suc (suc i)))
  size empty-stack = pack 0 refl
  size (append-pair s _ _) with size s
  ... | pack i e = pack (suc (suc i)) (cong suc (cong suc e))

  tag : ∀ {Ω} → Stack Ω → (reset (length Ω) ≡ unit-type) × (reset (suc (length Ω)) ≡ point)
  tag empty-stack = refl , refl
  tag (append-pair s _ _) with tag s | size s
  ... | a , b | pack i e rewrite e = a , b

  slot : ∀ {Ω p i As B} → Stack Ω → Slot Ω i (decl As B) →
         Der p Γ (image reset (params As)) (reset i) (act reset B)
  slot empty-stack last = call last done
  slot empty-stack (old last) = call (old last) done
  slot empty-stack (old (old last)) = call (old (old last)) (more (var here) done)
  slot empty-stack (old (old (old ())))
  slot (append-pair s T a) (old (old x)) = slot s x
  slot (append-pair s T a) (old last) with tag s
  ... | a′ , b rewrite a′ = unit
  slot (append-pair s T a) last with tag s
  ... | a′ , b rewrite a′ | b = intro

  same-inputs : ∀ n → inputs n ≡ image reset (inputs n)
  same-inputs zero = refl
  same-inputs (suc n) rewrite sym (same-inputs n) = refl

  fixes : ∀ {ρ} e → Valid (val world ρ e) → act reset e ≡ e
  fixes (local _) _ = refl
  fixes (meta 0 []) (simple ())
  fixes {ρ} (meta 0 (t ∷ [])) (simple (pred h)) rewrite fixes {ρ} t (simple h) = refl
  fixes (meta 0 (_ ∷ _ ∷ _)) (simple ())
  fixes (meta 1 []) _ = refl
  fixes (meta 1 (_ ∷ _)) (simple ())
  fixes (meta 2 []) _ = refl
  fixes (meta 2 (_ ∷ _)) (simple ())
  fixes (meta (suc (suc (suc _))) _) (simple ())
  fixes {ρ} (elim B m t) r with branches r
  ... | u , (a , b) rewrite fixes {push star ρ} B u | fixes {ρ} m a | fixes {ρ} t b = refl
  fixes (sort _) _ = refl
  fixes unit-type _ = refl
  fixes point _ = refl
  fixes (pi _ _) (simple ())
  fixes (lam _ _) (simple ())
  fixes (app _ _) (simple ())
  fixes (sigma _ _) (simple ())
  fixes (pair _ _ _) (simple ())
  fixes (fst _) (simple ())
  fixes (snd _) (simple ())

drop-unit : ∀ {Ω p n e} → Stack Ω → Der p Ω (inputs n) e unit-type → Der p Γ (inputs n) e unit-type
drop-unit {p = p} {n} {e} s d = subst (λ t → Der p Γ (inputs n) t unit-type)
  (fixes {names n} e (ready (check (prefix s) d))) (cut {σ = reset} d (bodies (slot s)) (same-inputs n))

drop-data : ∀ {Ω p n e} → Stack Ω → Der p Ω (inputs n) e A → Der p Γ (inputs n) e A
drop-data {p = p} {n} {e} s d = subst (λ t → Der p Γ (inputs n) t A)
  (fixes {names n} e (ready (check (prefix s) d))) (cut {σ = reset} d (bodies (slot s)) (same-inputs n))
