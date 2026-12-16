{-# OPTIONS --safe --without-K #-}

-- An observer may branch on arbitrary mixed Unit equalities, moves
-- from a fixed source to the reply, and moves to a fixed destination.
-- The observer is fixed before the direct program is revealed.
module Wall1.FiniteObserver where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (_⊎_; inl; inr; _×_; _,_; ¬_; ⊥; ⊥-elim; cong; trans; sym; subst;
   _≤_; _<_; ≤-refl; ≤-trans; s≤s; z≤n)
open import Wall1.OpenNormalization
open import Wall1.TerminalRecovery using (U; _[_])
open import Wall1.DirectedEvidence
open import Wall1.DirectedQuestions using (Can; enter; L; append; larger; only; enough; separates)
open import Wall1.BlindRecovery using (value)
open import Wall1.UseSection using (Section)
open import Wall1.Envelope using (Embed)
open import Wall1.AnswerChannel using (preserve)
open import Wall1.AdaptiveChecks using (Live; Hit; test)
open import Wall1.LargeAnswers using (large; repeated)
import Wall1.ReverseOrder as O
import Wall1.PositiveSolver as P
import Wall1.Envelope as E

private
  variable
    a b v w t : U
    n : Nat

  compose′ : ∀ a b v → a [ b [ v ] ] ≡ (a [ b ]) [ v ]
  compose′ star b v = refl
  compose′ z b v = refl
  compose′ (R a c) b v = pair′ (compose′ a b v) (compose′ c b v)
    where
    pair′ : ∀ {a b c d : U} → a ≡ b → c ≡ d → R a c ≡ R b d
    pair′ refl refl = refl

compose-embed : Embed a b → Embed b t → Embed a t
compose-embed {t = t} (p , l) (q , r) = p [ q ] ,
  then-do l (then-do (preserve p r) (cast (identical (compose′ p q t))))

monotone′ : ∀ a → Embed v w → Can v a → Can w a
monotone′ star _ h = h
monotone′ z _ ()
monotone′ (R a b) e (l , r) = monotone′ a e l , compose-embed r e

Mutual : U → U → Set
Mutual v w = Embed v w × Embed w v

data Question : Set where
  from to : U → Question
  equate : Body zero → Body zero → Question

Yes : Question → U → Set
Yes (from a) r = a ↝ r
Yes (to a) r = r ↝ a
Yes (equate A B) r = Hit A B r

ask′ : ∀ q r → Dec (Yes q r)
ask′ (from a) r = decide a r
ask′ (to a) r = decide r a
ask′ (equate A B) r = test A B r

data Tree : Set where
  stop : Tree
  branch : Question → Tree → Tree → Tree

path : Tree → U → List Bool
path stop _ = []
path (branch q l r) v with ask′ q v
... | inl _ = true ∷ path l v
... | inr _ = false ∷ path r v

-- A common lower bound on reply size makes all fixed destinations
-- unreachable and leaves only the universal equalities true.
private
  len : U → Nat
  len a = size (nf a)

  weight : Question → Nat
  weight (from _) = 0
  weight (to a) = len a
  weight (equate A B) with P.classify A B
  ... | P.single p = size (P.Answer.value p)
  ... | _ = 0

  limit : Tree → Nat
  limit stop = 0
  limit (branch q l r) = weight q + (limit l + limit r)

  extra : ∀ i j → i ≤ i + j
  extra zero j = z≤n
  extra (suc i) j = s≤s (extra i j)

  bound : a ↝ b → len a ≤ len b
  bound e = bound′ (growth (prune e))
    where
    bound′ : ∀ {a b : U} → Growth a b → size a ≤ size b
    bound′ equal = ≤-refl
    bound′ (strict p) = ≤-trans O.inc p

  big : ∀ a → n < len a → Live a
  big {n} a e f = impossible (subst (n <_) (cong size (sound f)) e)
    where
    impossible : ¬ (n < zero)
    impossible ()

  constant : ∀ A B a b → weight (equate A B) < len a → Hit A B a → Hit A B b
  constant A B a b with P.classify A B
  ... | P.universal p = λ _ _ → p b
  ... | P.absent n = λ e yes → ⊥-elim (n a (big a e) yes)
  ... | P.single p = λ e yes → ⊥-elim (O.absurd (subst (size (P.Answer.value p) <_)
      (cong size (P.Answer.unique p a (big a e) yes)) e))

  -- Append all possible source probes, including off-path questions.
  add : Question → Section → Section
  add (from a) h = append a h
  add (to _) h = h
  add (equate _ _) h = h

  extend : Tree → Section → Section
  extend stop h = h
  extend (branch q l r) h = extend r (extend l (add q h))

  grows : ∀ q h v → value h v ↝ value (add q h) v
  grows (from a) h v = larger a h v
  grows (to _) h v = cast same
  grows (equate _ _) h v = cast same

  raises : ∀ T h v → value h v ↝ value (extend T h) v
  raises stop h v = cast same
  raises (branch q l r) h v = then-do (grows q h v)
    (then-do (raises l (add q h) v) (raises r (extend l (add q h)) v))

  move : ∀ q h v w j →
    weight q < len (value h v) → Embed v w →
    value (add q h) v ↝ value j v → value (add q h) w ↝ value j w →
    Yes q (value j v) → Yes q (value j w)
  move (from a) h v w j _ e _ r p = then-do (enough a h w (monotone′ a e (only j v a p))) r
  move (to a) h v w j size′ _ l _ p = ⊥-elim (O.absurd (≤-trans size′ (bound (then-do l p))))
  move (equate A B) h v w j size′ _ l _ =
    constant A B (value j v) (value j w) (≤-trans size′ (bound l))

  same-path : ∀ T h j v w → Mutual v w →
    limit T < len (value h v) → limit T < len (value h w) →
    value (extend T h) v ↝ value j v → value (extend T h) w ↝ value j w →
    path T (value j v) ≡ path T (value j w)
  same-path stop h j v w e p q l r = refl
  same-path (branch q l r) h j v w (x , y) bv bw u d =
    compare′ (then-do (raises r second′ v) u) (then-do (raises r second′ w) d)
    where
    first′ = add q h
    second′ = extend l first′
    short : weight q ≤ limit (branch q l r)
    short = extra _ _
    lower : limit l ≤ limit (branch q l r)
    lower = ≤-trans (extra (limit l) (limit r)) (O.pad (weight q) _)
    upper : limit r ≤ limit (branch q l r)
    upper = ≤-trans (O.pad (limit l) _) (O.pad (weight q) _)

    compare′ : value second′ v ↝ value j v → value second′ w ↝ value j w →
               path (branch q l r) (value j v) ≡ path (branch q l r) (value j w)
    compare′ ev ew with ask′ q (value j v) | ask′ q (value j w)
    ... | inl _ | inl _ = cong (true ∷_) (same-path l first′ j v w (x , y)
      (≤-trans (s≤s lower) (≤-trans bv (bound (grows q h v))))
      (≤-trans (s≤s lower) (≤-trans bw (bound (grows q h w)))) ev ew)
    ... | inr _ | inr _ = cong (false ∷_) (same-path r second′ j v w (x , y)
      (≤-trans (s≤s upper) (≤-trans bv (bound (then-do (grows q h v) (raises l first′ v)))))
      (≤-trans (s≤s upper) (≤-trans bw (bound (then-do (grows q h w) (raises l first′ w))))) u d)
    ... | inl ok | inr no = ⊥-elim (no (move q h v w j (≤-trans (s≤s short) bv) x
      (then-do (raises l first′ v) ev) (then-do (raises l first′ w) ew) ok))
    ... | inr no | inl ok = ⊥-elim (no (move q h w v j (≤-trans (s≤s short) bw) y
      (then-do (raises l first′ w) ew) (then-do (raises l first′ v) ev) ok))

-- The program depends only on the finite test, not on either input.
common : ∀ T → Σ Section λ j → ∀ v w → Live v → Live w → Mutual v w →
         path T (value j v) ≡ path T (value j w)
common T = j , λ v w lv lw e → same-path T h j v w e
  (large (limit T) v lv) (large (limit T) w lw) (cast same) (cast same)
  where
  h = repeated (limit T)
  j = extend T h

-- There is no gain from a larger finite tree for separating one
-- given pair. One oriented request suffices whenever any tree works.
data Outcome (v w : U) : Set where
  left : (∀ h k → (L v ↝ value h v) × ¬ (L v ↝ value k w)) → Outcome v w
  right : (∀ h k → (L w ↝ value h w) × ¬ (L w ↝ value k v)) → Outcome v w
  tied : Mutual v w → (∀ T → Σ Section λ h → path T (value h v) ≡ path T (value h w)) → Outcome v w

classify : ∀ v w → Live v → Live w → Outcome v w
classify v w lv lw with E.decide v w | E.decide w v
... | inr no | _ = left (separates no)
... | inl _ | inr no = right (separates no)
... | inl a | inl b = tied (a , b) both
  where
  both : ∀ T → Σ Section λ h → path T (value h v) ≡ path T (value h w)
  both T with common T
  ... | h , same′ = h , same′ v w lv lw (a , b)

-- A nontrivial blind pair. Either z or its duplicate fits inside
-- a wrapper around the other. Their complete replies remain disjoint.
example : Mutual z (R z z)
example = E.direct (enter z z) , (R z z , cast same)
