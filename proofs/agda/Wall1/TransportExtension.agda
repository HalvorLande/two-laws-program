{-# OPTIONS --safe --without-K #-}

module Wall1.TransportExtension where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin
open import Wall1.TransportCongruence
open import Wall1.ForkTree using (Tree; _[_]; pat; point; hole; fork; eval; subst-eval)
open import Wall1.ForkFactor as F using (Slot; P; m; family; action; assign)
open import Wall1.GenericCall using (Source)
open import Wall1.GenericService using (call; stage; post)
open import Wall1.GenericOutput as O using (output)
open import Wall1.TransportGuard using (Good; images; reduce; lam; hit; ty; atom; app)
open import Wall1.TransportPreimage as T using (Factor)
open import Wall1.TransportIndex as N using (normalize; realizes)
open import Wall1.SpecializeInspect using (Decision; yes; no)
open import Wall1.GenericBoundary using (L; D)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.GenericImage as G

private variable
  V W : Set
  t s : Tree

α : Tree → Sub Source Source
α t = lift-sub (assign t)

private
  wk : ∀ t → C.up (family P t) ≡ family (free P) t
  wk t = trans (cong C.up (sym (subst-id (family P t))))
    (trans (rename-subst-fusion free id-sub (family P t)) (F.change (k-var ∘ free) P t))

  guarded : (t : Tree) (i : Source) → Good t (free P) (α t i)
  guarded t (free P) rewrite wk t = lam ty (hit (k-var bound) same)
  guarded t (free m) = atom (λ ())
  guarded t bound = atom (λ ())

  known : ∀ t → Normal (output (normalize t))
  known t (K.ap₁ (K.ap₁ (K.ap₁ ())))
  known t (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ()))))
  known t (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.ap₁ ())))))
  known t (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.ap₂ h))))) = N.clean t h
  known t (K.ap₁ (K.ap₂ ()))
  known t (K.ap₂ ())

  normalized : ∀ s → output s ≈ output (normalize s)
  normalized s = apps (apps (apps same (respect K.lam₂ (apps same
    (forward (N.reaches s (k-var bound)))))) same) same

  read : (t s : Tree) → Good t (free P) (output (normalize s)) → Factor t s
  read t s (app (app (app _ (lam _ (app (atom e) _))) _) _) with e refl
  ... | ()
  read t s (app (app (app _ (lam _ (hit x h))) _) _) =
    T.required t s x (via h (back (forward (N.reaches s (k-var bound)))))

-- No syntax, typing or normalization restriction on the generic reply.
required : (t s : Tree) (z : KTm Source) → subst (α t) z ≈ output s → Factor t s
required t s z h = read t s (reduce (images (guarded t) z)
  (to-normal (known s) (via h (normalized s))))

record Total (t s : Tree) : Set₁ where
  field
    run : ∀ {V} → Sub Source V → KTm V
    stable : ∀ {V} (σ τ : Sub Source V) → (∀ i → σ i ≈ τ i) → run σ ≈ run τ
    natural : ∀ {V W} (ρ : Sub V W) (σ : Sub Source V) →
              subst ρ (run σ) ≈ run (ρ ∘s σ)
    hits : ∀ {V} (σ : Sub Source V) → run (stage t σ) ≈ call s σ

necessary : Total t s → Factor t s
necessary {t} {s} r = required t s (Total.run r id-sub)
  (via (Total.natural r (α t) id-sub)
    (via (Total.stable r (α t) (stage t id-sub)
      (λ { (free P) → by-eq (wk t) ; (free m) → same ; bound → same }))
      (Total.hits r id-sub)))

private
  action-law : (t c : Tree) (g : KTm V) → action c (action t g) ≈ action (t [ c ]) g
  action-law t c g = stock (S.via (S.by-eq (sym (cong (action c) (F.change σ P t))))
    (S.via (S.by-eq (sym (G.external σ c (family P t))))
      (S.via (S.move σ (F.substitute c t P)) (S.by-eq (F.change σ P (t [ c ]))))))
    where
    import Wall1.SpecializeDiamond as S
    σ : Sub Slot _
    σ _ = g

sufficient : Factor t s → Total t s
sufficient {t} {s} (c , e) = record
  { run = call c
  ; natural = λ ρ σ → by-eq (post ρ c σ)
  ; stable = λ σ τ h → apps (apps (apps same
      (respect K.lam₂ (apps (ren free (h (free P))) same))) (h (free m))) (h bound)
  ; hits = λ σ → apps (apps (apps same (via (action-law t c (σ (free P)))
      (respect K.lam₂ (apps same (realizes (t [ c ]) s e))))) same) same }

data Verdict (t s : Tree) : Set₁ where
  possible : Total t s → Verdict t s
  impossible : (Total t s → K.Empty) → Verdict t s

decide : (t s : Tree) → Verdict t s
decide t s with T.decide t s
... | yes f = possible (sufficient f)
... | no e = impossible (λ r → e (necessary r))

-- R(*,u) can never give R(u,u). For a ground filler the whole
-- normalized tree is a point. A live filler leaves the left leaf *.
apart : Factor L D → K.Empty
apart (c , e) = clash (normalize c) e
  where
  clash : ∀ a → N.combine point a ≡ D → K.Empty
  clash point ()
  clash hole ()
  clash (fork _ _) ()

no-square : (z : KTm Source) → subst (α L) z ≈ output D → K.Empty
no-square z h = apart (required L D z h)

no-total : Total L D → K.Empty
no-total r = apart (necessary r)
