{-# OPTIONS --safe --without-K #-}

-- Connect the occurrence tests of CoverDepth to actual stock
-- convertibility on checked Unit expressions. The height is charged
-- on the original tree, with the hidden call as one leaf.
module Wall1.CoverTree where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using
  (_×_; _,_; _≤_; ⊥; ⊥-elim; ¬_; _⊎_; inl; inr)
import LawV2.SelfContainmentGenerativity as Logic
open import Wall1.ReflectFixed using (Public; extend; name; feed)
open import Wall1.ReflectAssignment using (app-cong)
open import Wall1.CoverBody using (Uses; hit; left; right; below; slots; fill; Respect; follow)
open import Wall1.CoverForward using (Presented)
open import Wall1.CoverDevelopment using (through; count; reaches; many)
open import Wall1.ForkLift using (to-normal)
import Wall1.CoverDepth as T
import Wall1.CoverErase as Erase
import Wall1.ReflectFixed as Q
import Wall1.ReflectReduction as D
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeDiamond as R
open R using (_≈_; same; dev)

private
  variable
    V W : Set
    α : V → Nat
    δ : W → Nat
    n : Nat
    t : KTm V

  -- Only variables actually occurring in a template need public
  -- images. This condition descends under the motive binder.
  insert : ∀ {σ : Sub V W} → Public α n t →
           (∀ i → Uses i t → Public δ (α i) (σ i)) → Public δ n (subst σ t)
  insert Q.level h = Q.level
  insert Q.unit h = Q.unit
  insert Q.star h = Q.star
  insert (name i) h = h i hit
  insert (feed p q) h = feed (insert p (λ i a → h i (left a)))
                            (insert q (λ i a → h i (right a)))
  insert (Q.motive p) h = Q.motive (insert p (λ
    { bound _ → name bound
    ; (free i) a → Q.ren free (λ _ → refl) (h i (right (below a))) }))

  fixed : dev t ≡ t → ∀ n → many n t ≡ t
  fixed h zero = refl
  fixed h (suc n) = trans (cong (many n) h) (fixed h n)

  -- No assumption about global normalization. If development already
  -- fixes t, every public representative must be t itself.
  literal : dev t ≡ t → Presented α t → Public α 0 t
  literal d (u , p , e) with count (to-normal (Q.normal p) e)
  ... | n , q with trans (sym (fixed d n)) (reaches (Q.normal p) q)
  ...   | refl = p

module Unit (S : Set) where
  data Slot : Set where
    v z b op : Slot
    sel : S → Slot

  ar : Slot → Nat
  ar op = 2
  ar (sel _) = 2
  ar _ = 0

  binary = k-pi {Slot} k-unit-ty (k-pi k-unit-ty k-unit-ty)

  type-of : Slot → KTm Slot
  type-of op = binary
  type-of (sel _) = binary
  type-of _ = k-unit-ty

  L : Slot → KTm Slot → Set
  L i A = type-of i ≡ A

  ref : ∀ i → D.Strict L (k-var i) (type-of i)
  ref i = D.var refl same

  constant = k-lam {Slot} k-unit-ty k-unit-ty
  arrow = k-lam {Slot} k-unit-ty (k-pi k-unit-ty k-unit-ty)
  identity = k-lam {Slot} k-unit-ty (k-var bound)
  hidden = k-app (K.use arrow identity (k-var z)) (k-var b)

  embed : T.Tree S → KTm Slot
  embed T.H = hidden
  embed T.v = k-var v
  embed (T.E a d) = K.use constant (embed a) (embed d)
  embed (T.select s a d) = Erase.apply (k-var (sel s)) (embed a) (embed d)

  checked : ∀ t → D.Strict L (embed t) k-unit-ty
  checked T.H = D.app
    (D.app (D.app (D.app (D.global same) motive same) seed same) (ref z)
      (R.forward (R.step (R.beta (R.stay _) R.var) R.stop))) (ref b) same
    where
    motive : D.Strict L arrow (k-pi k-unit-ty (k-sort 0))
    motive = D.lam (D.owner same) (D.pi (D.owner same) (D.owner same) same) same

    seed : D.Strict L identity (k-app arrow k-unit)
    seed = D.lam (D.owner same) (D.var same same)
      (R.back (R.forward (R.step (R.beta (R.stay _) R.star) R.stop)))
  checked T.v = ref v
  checked (T.E a d) = D.app (D.app
    (D.app (D.global same) (D.lam (D.owner same) (D.owner same) same) same)
    (D.change (checked a) (R.back (R.forward (R.step (R.beta R.unitTy R.star) R.stop)))) same)
    (checked d) (R.forward (R.step (R.beta R.unitTy (R.stay _)) R.stop))
  checked (T.select s a d) = D.app (D.app (ref (sel s)) (checked a) same) (checked d) same

  -- The two holes have arity zero. A public body can contain the
  -- independent binary op, other target selectors, or nested motives.
  Template = KTm (Lift (Lift Slot))
  Test = S → Template
  Valid : Test → Set
  Valid r = ∀ s → Public (extend (extend ar)) 0 (r s)

  support : Test → T.Row S
  support r (T.at s T.left) = Uses (free bound) (r s)
  support r (T.at s T.right) = Uses bound (r s)

  install : Test → Sub Slot Slot
  install r (sel s) = k-lam k-unit-ty (k-lam k-unit-ty (r s))
  install r i = k-var i

  typed : ∀ {r} → (∀ s → D.Strict L (install r (sel s)) binary) → D.Typed L L (install r)
  typed h {v} refl = ref v
  typed h {z} refl = ref z
  typed h {b} refl = ref b
  typed h {op} refl = ref op
  typed h {sel s} refl = h s

  eval : Test → T.Tree S → KTm Slot
  eval r T.H = hidden
  eval r T.v = k-var v
  eval r (T.E a d) = K.use constant (eval r a) (eval r d)
  eval r (T.select s a d) = fill id (r s) (eval r a) (eval r d)

  β : ∀ r t → subst (install r) (embed t) ≈ eval r t
  β r T.H = same
  β r T.v = same
  β r (T.E a d) = app-cong (app-cong same (β r a)) (β r d)
  β r (T.select s a d) = R.via (app-cong (app-cong same (β r a)) (β r d))
    (Erase.compute (r s) (eval r a) (eval r d))

  private
    respect : ∀ a d → Respect (extend (extend ar)) ar (slots id a d)
    Respect.positive (respect a d) bound ()
    Respect.positive (respect a d) (free bound) ()
    Respect.positive (respect a d) (free (free i)) h = cast h (name i)
      where
      cast : ∀ {m n t} → m ≡ n → Public ar m t → Public ar n t
      cast refl p = p

    stable : ∀ {r} → Valid r → ∀ t → dev (eval r t) ≡ eval r t
    stable h T.H = refl
    stable h T.v = refl
    stable h (T.E a d) = cong₂ (K.use constant) (stable h a) (stable h d)
    stable {r} h (T.select s a d) =
      trans (through (respect (eval r a) (eval r d)) (h s)) (subst-cong ok (r s))
      where
      ok : (dev ∘ slots id (eval r a) (eval r d)) ≗ slots id (eval r a) (eval r d)
      ok bound = stable h d
      ok (free bound) = stable h a
      ok (free (free _)) = refl

    blocked : ∀ {r t} → Valid r → T.Seen (support r) t → Public ar 0 (eval r t) → ⊥
    blocked h T.hit (feed (feed (feed (feed () _) _) _) _)
    blocked h (T.method q) (feed (feed _ p) _) = blocked h q p
    blocked h (T.index q) (feed _ p) = blocked h q p
    blocked {r} h (T.first {s} {a} {d} u q) p =
      blocked h q (follow (respect (eval r a) (eval r d)) refl u (h s) p)
    blocked {r} h (T.second {s} {a} {d} u q) p =
      blocked h q (follow (respect (eval r a) (eval r d)) refl u (h s) p)

    exposed : ∀ {r} → Valid r → ∀ t → ¬ T.Seen (support r) t → Public ar 0 (eval r t)
    exposed h T.H miss = ⊥-elim (miss T.hit)
    exposed h T.v miss = name v
    exposed h (T.E a d) miss = feed (feed (Q.motive Q.unit)
      (exposed h a (λ p → miss (T.method p)))) (exposed h d (λ p → miss (T.index p)))
    exposed {r} h (T.select s a d) miss =
      insert {σ = slots id (eval r a) (eval r d)} (h s) (λ
      { bound u → exposed h d (λ p → miss (T.second u p))
      ; (free bound) u → exposed h a (λ p → miss (T.first u p))
      ; (free (free i)) _ → name i })

  -- A row admits a stock public representative iff no hidden leaf is
  -- reached along a path of surviving inputs.
  accepts : ∀ {r t} → Valid r → ¬ T.Seen (support r) t →
            Presented ar (subst (install r) (embed t))
  accepts {r} {t} h miss = eval r t , exposed h t miss , β r t

  rejects : ∀ {r t} → Valid r → T.Seen (support r) t →
            ¬ Presented ar (subst (install r) (embed t))
  rejects {r} {t} h q (u , p , e) = blocked h q
    (literal (stable h t) (u , p , R.via (R.back (β r t)) e))

  private
    -- There are no hidden implementation choices in the embedding.
    stable-open : ∀ t → dev (embed t) ≡ embed t
    stable-open T.H = refl
    stable-open T.v = refl
    stable-open (T.E a d) = cong₂ (K.use constant) (stable-open a) (stable-open d)
    stable-open (T.select s a d) = cong₂ (Erase.apply (k-var (sel s)))
      (stable-open a) (stable-open d)

    bad : ∀ {t} → T.Seen T.full t → Public ar 0 (embed t) → ⊥
    bad T.hit (feed (feed (feed (feed () _) _) _) _)
    bad (T.method q) (feed (feed _ p) _) = bad q p
    bad (T.index q) (feed _ p) = bad q p
    bad (T.first _ q) (feed (feed _ p) _) = bad q p
    bad (T.second _ q) (feed _ p) = bad q p

    inspect : ∀ t → T.Seen T.full t ⊎ Public ar 0 (embed t)
    inspect T.H = inl T.hit
    inspect T.v = inr (name v)
    inspect (T.E a d) with inspect a | inspect d
    ... | inl q | _ = inl (T.method q)
    ... | inr _ | inl q = inl (T.index q)
    ... | inr p | inr q = inr (feed (feed (Q.motive Q.unit) p) q)
    inspect (T.select s a d) with inspect a | inspect d
    ... | inl q | _ = inl (T.first Logic.tt q)
    ... | inr _ | inl q = inl (T.second Logic.tt q)
    ... | inr p | inr q = inr (feed (feed (name (sel s)) p) q)

  open-rejects : ∀ {t} → T.Seen T.full t → ¬ Presented ar (embed t)
  open-rejects {t} q p = bad q (literal (stable-open t) p)

  open-seen : ∀ {t} → ¬ Presented ar (embed t) → T.Seen T.full t
  open-seen {t} miss with inspect t
  ... | inl q = q
  ... | inr p = ⊥-elim (miss (_ , p , same))

  -- For any panel, a successful false positive is exactly an open
  -- checked term outside public shape whose every substituted image
  -- has a public stock representative. No bound on template size,
  -- number of rows, or number of selectors is required.
  module Panel {I : Set} (r : I → Test) (valid : ∀ i → Valid (r i)) where
    module Paths = T.Panel (λ i → support (r i))

    Failure : Nat → Set
    Failure d = Σ (T.Tree S) (λ t → (T.height t ≤ d) ×
      D.Strict L (embed t) k-unit-ty × (¬ Presented ar (embed t)) ×
      (∀ i → Presented ar (subst (install (r i)) (embed t))))

    read : ∀ {d} → Failure d → Paths.Failure d
    read (t , limit , _ , outside , ok) = t , limit , open-seen {t} outside ,
      (λ i q → rejects {r i} {t} (valid i) q (ok i))

    build : ∀ {d} → Paths.Failure d → Failure d
    build (t , limit , q , miss) = t , limit , checked t , open-rejects q ,
      (λ i → accepts {r i} {t} (valid i) (miss i))

    extract : ∀ {d} → Failure d → Paths.Gap d
    extract f = Paths.extract (read f)

    construct : ∀ {d} → Paths.Gap d → Failure d
    construct g = build (Paths.construct g)

    minimum-list : ∀ {d} → Paths.Least Failure d → Paths.Least Paths.Gap d
    minimum-list (f , low) = extract f , λ g → low (construct g)

    minimum-checked : ∀ {d} → Paths.Least Paths.Gap d → Paths.Least Failure d
    minimum-checked (g , low) = construct g , λ f → low (extract f)
