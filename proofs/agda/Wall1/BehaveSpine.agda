{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveSpine where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality hiding (Fin; fzero; fsuc)
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.ProjectStep
open import Wall1.BehavePoint using (Must; Stable; single; point)
import Wall1.BehavePoint as P
import Wall1.ConsumerSyntax as K
import Wall1.ProjectSub as U

-- Every argument position is either a stable Unit input or an
-- input observable at a payload name. The result is a payload.
data Shape : Set where
  nil : Shape
  unit arg : Shape → Shape

Args : Shape → Set → Set
Args nil V = ⊤
Args (unit s) V = KTm V × Args s V
Args (arg s) V = KTm V × Args s V

Pos : Shape → Set
Pos nil = K.Empty
Pos (unit s) = Pos s
Pos (arg s) = Lift (Pos s)

Choice : Shape → Set → Set
Choice s I = I ⊎ Pos s

private variable
  I V W : Set
  s : Shape
  f g : KTm I
  t u v : KTm V

call : (s : Shape) → KTm V → Args s V → KTm V
call nil t _ = t
call (unit s) t (x , xs) = call s (k-app t x) xs
call (arg s) t (x , xs) = call s (k-app t x) xs

Both : KTm V → KTm V → Set
Both {V} t u = Σ V λ i → Must t (k-var i) × Must u (k-var i)

Related : (s : Shape) → Args s V → Args s V → Set
Related nil _ _ = ⊤
Related (unit s) (x , xs) (y , ys) = (Stable x × Stable y) × Related s xs ys
Related (arg s) (x , xs) (y , ys) = Both x y × Related s xs ys

Adm : Shape → KTm I → Set₁
Adm {I} s f = ∀ {V : Set} (σ τ : Sub I V) → (∀ i → Both (σ i) (τ i)) →
              (xs ys : Args s V) → Related s xs ys →
              Both (call s (subst σ f) xs) (call s (subst τ f) ys)

-- Unary success requires no comparison between distinct runs.
-- Only existence of a recoverable payload name is assumed.
Hit : KTm V → Set
Hit {V} t = Σ V λ i → Must t (k-var i)

Ready : (s : Shape) → Args s V → Set
Ready nil _ = ⊤
Ready (unit s) (x , xs) = Stable x × Ready s xs
Ready (arg s) (x , xs) = Hit x × Ready s xs

Unary : Shape → KTm I → Set₁
Unary {I} s f = ∀ {V : Set} (σ : Sub I V) → (∀ i → Hit (σ i)) →
                (xs : Args s V) → Ready s xs → Hit (call s (subst σ f) xs)

diagonal : (s : Shape) (xs : Args s V) → Ready s xs → Related s xs xs
diagonal nil _ _ = tt
diagonal (unit s) (_ , xs) (h , p) = (h , h) , diagonal s xs p
diagonal (arg s) (_ , xs) ((i , h) , p) = (i , h , h) , diagonal s xs p

unary : Adm s f → Unary s f
unary {s = s} h σ p xs q with h σ σ (λ i → fst (p i) , snd (p i) , snd (p i))
                                  xs xs (diagonal s xs q)
... | i , e , _ = i , e

-- Position-wise lookup and the unique generic sample.
at : (s : Shape) → Args s V → Pos s → KTm V
at nil _ ()
at (unit s) (_ , xs) i = at s xs i
at (arg s) (x , _) bound = x
at (arg s) (_ , xs) (free i) = at s xs i

fill : (s : Shape) → Sub I V → Args s V → Sub (Choice s I) V
fill s σ xs (inl i) = σ i
fill s σ xs (inr j) = at s xs j

fresh : (s : Shape) → (Pos s → V) → Args s V
fresh nil v = tt
fresh (unit s) v = k-unit , fresh s v
fresh (arg s) v = k-var (v bound) , fresh s (v ∘ free)

prepared : (s : Shape) (v : Pos s → V) → Ready s (fresh s v)
prepared nil _ = tt
prepared (unit s) v = point , prepared s v
prepared (arg s) v = (_ , single) , prepared s (v ∘ free)

raise : Sub I (Choice s I)
raise i = k-var (inl i)

sample : (s : Shape) → KTm I → KTm (Choice s I)
sample s f = call s (subst (raise {s = s}) f) (fresh s inr)

observe : Unary s f → Hit (sample s f)
observe {s = s} h = h (raise {s = s}) (λ i → _ , single) (fresh s inr) (prepared s inr)

choose : ∀ {I} {f : KTm I} → Unary s f → Choice s I
choose {s = s} {f = f} h = fst (observe {s = s} {f = f} h)

-- Arbitrary payloads are allowed for this oriented reduction. Only
-- Unit inputs need a path to the point, with no stability yet.
Reach : (s : Shape) → Args s V → Set
Reach nil _ = ⊤
Reach (unit s) (x , xs) = Steps x k-unit × Reach s xs
Reach (arg s) (_ , xs) = Reach s xs

reachable : (s : Shape) (xs : Args s V) → Ready s xs → Reach s xs
reachable nil _ _ = tt
reachable (unit s) (_ , xs) (h , p) = h done , reachable s xs p
reachable (arg s) (_ , xs) (_ , p) = reachable s xs p

offset : (s : Shape) (xs : Args s V) → Steps t u → Steps (call s t xs) (call s u xs)
offset nil _ h = h
offset (unit s) (_ , xs) h = offset s xs (inside ap₁ h)
offset (arg s) (_ , xs) h = offset s xs (inside ap₁ h)

private
  track : (s : Shape) (v : Pos s → W) (τ : Sub W V) (a : KTm W) (xs : Args s V) →
          (∀ i → at s xs i ≡ τ (v i)) → Reach s xs →
          Steps (call s (subst τ a) xs) (subst τ (call s a (fresh s v)))
  track nil _ _ _ _ _ _ = done
  track (unit s) v τ a (x , xs) e (p , q) =
    append (offset s xs (inside ap₂ p)) (track s v τ (k-app a k-unit) xs e q)
  track (arg s) v τ a (x , xs) e q rewrite e bound =
    track s (v ∘ free) τ (k-app a (k-var (v bound))) xs (λ i → e (free i)) q

  fuse : (s : Shape) (σ : Sub I V) (f : KTm I) (xs : Args s V) →
         subst (fill s σ xs) (subst (raise {s = s}) f) ≡ subst σ f
  fuse s σ f xs = trans (subst-comp (fill s σ xs) (raise {s = s}) f)
    (subst-cong (λ _ → refl) f)

  start : ∀ {t u v : KTm V} → t ≡ u → Steps t v → Steps u v
  start refl h = h

transport : (s : Shape) (f : KTm I) {i : Choice s I} →
            Steps (sample s f) (k-var i) → (σ : Sub I V) (xs : Args s V) → Reach s xs →
            Steps (call s (subst σ f) xs) (fill s σ xs i)
transport s f p σ xs q = append
  (start (cong (λ t → call s t xs) (fuse s σ f xs))
    (track s inr (fill s σ xs) (subst (raise {s = s}) f) xs (λ _ → refl) q))
  (U.along (fill s σ xs) p)

-- The selected coordinate has a stable name. A unary guarantee for
-- the actual call forces exactly this name, even if reductions at
-- the Unit inputs were rearranged, copied, or omitted.
rigid : ∀ {i j : V} → Steps (k-var i) (k-var j) → i ≡ j
rigid done = refl
rigid (more () _)

force : ∀ {i : V} {t u : KTm V} → Hit t → Steps t u → Must u (k-var i) → Must t (k-var i)
force (_ , h) p q with rigid (h (append p (q done)))
... | refl = h

private
  left : (s : Shape) (xs ys : Args s V) → Related s xs ys → Ready s xs
  left nil _ _ _ = tt
  left (unit s) (_ , xs) (_ , ys) ((h , _) , p) = h , left s xs ys p
  left (arg s) (_ , xs) (_ , ys) ((i , h , _) , p) = (i , h) , left s xs ys p

  right : (s : Shape) (xs ys : Args s V) → Related s xs ys → Ready s ys
  right nil _ _ _ = tt
  right (unit s) (_ , xs) (_ , ys) ((_ , h) , p) = h , right s xs ys p
  right (arg s) (_ , xs) (_ , ys) ((i , _ , h) , p) = (i , h) , right s xs ys p

  selected : (s : Shape) (xs ys : Args s V) → Related s xs ys →
             (i : Pos s) → Both (at s xs i) (at s ys i)
  selected nil _ _ _ ()
  selected (unit s) (_ , xs) (_ , ys) (_ , p) i = selected s xs ys p i
  selected (arg s) _ _ (h , _) bound = h
  selected (arg s) (_ , xs) (_ , ys) (_ , p) (free i) = selected s xs ys p i

target : (s : Shape) (σ τ : Sub I V) → (∀ i → Both (σ i) (τ i)) →
         (xs ys : Args s V) → Related s xs ys → (i : Choice s I) →
         Both (fill s σ xs i) (fill s τ ys i)
target s σ τ h xs ys p (inl i) = h i
target s σ τ h xs ys p (inr i) = selected s xs ys p i

-- Exact operational comparison. The observations are allowed to
-- reindex all slots and supply distinct but related inputs.
Equal : Shape → KTm I → KTm I → Set₁
Equal {I} s f g = ∀ {V : Set} (σ τ : Sub I V) → (∀ i → Both (σ i) (τ i)) →
                  (xs ys : Args s V) → Related s xs ys →
                  Both (call s (subst σ f) xs) (call s (subst τ g) ys)

Behavior : (s : Shape) → KTm I → Choice s I → Set₁
Behavior {I} s f i = ∀ {V : Set} (σ : Sub I V) → (∀ j → Hit (σ j)) →
                     (xs : Args s V) → Ready s xs → ∀ {j} →
                     Must (fill s σ xs i) (k-var j) →
                     Must (call s (subst σ f) xs) (k-var j)

classify : (s : Shape) (f : KTm I) (h : Unary s f) →
           Behavior s f (choose {s = s} {f = f} h)
classify s f h σ p xs q = force (h σ p xs q)
  (transport s f (snd (observe {s = s} {f = f} h) done) σ xs (reachable s xs q))

compare : (s : Shape) (f g : KTm I) (i : Choice s I) →
          Behavior s f i → Behavior s g i → Equal s f g
compare s f g i h k σ τ e xs ys p with target s σ τ e xs ys p i
... | j , a , b = j ,
  h σ (λ x → fst (e x) , fst (snd (e x))) xs (left s xs ys p) a ,
  k τ (λ x → fst (e x) , snd (snd (e x))) ys (right s xs ys p) b

-- Relational stability follows from unary success on every input.
relational : Unary s f → Adm s f
relational {s = s} {f = f} h =
  compare s f f (choose {s = s} {f = f} h) (classify s f h) (classify s f h)

-- No confluence outside the admitted tests is assumed.
private
  equal-at : ∀ {i j : V} {t u : KTm V} → Must t (k-var i) → Must u (k-var j) →
             Join t u → i ≡ j
  equal-at h k (join _ p q) = rigid (k (append q (h p)))

distinguish : (s : Shape) (f g : KTm I) (h : Unary s f) (k : Unary s g) →
              Join (sample s f) (sample s g) →
              choose {s = s} {f = f} h ≡ choose {s = s} {f = g} k
distinguish s f g h k = equal-at (snd (observe {s = s} {f = f} h))
                                 (snd (observe {s = s} {f = g} k))

necessary : (s : Shape) (f g : KTm I) (h : Unary s f) (k : Unary s g) →
            Equal s f g → choose {s = s} {f = f} h ≡ choose {s = s} {f = g} k
necessary s f g h k e with e (raise {s = s}) (raise {s = s}) (λ _ → _ , single , single)
  (fresh s inr) (fresh s inr) (diagonal s (fresh s inr) (prepared s inr))
... | _ , a , b = distinguish s f g h k (join _ (a done) (b done))

sufficient : (s : Shape) (f g : KTm I) (h : Unary s f) (k : Unary s g) →
             choose {s = s} {f = f} h ≡ choose {s = s} {f = g} k → Equal s f g
sufficient {I = I} s f g h k e =
  compare s f g (choose {s = s} {f = f} h) (classify s f h) (change e (classify s g k))
  where
  change : ∀ {i j : Choice s I} → i ≡ j → Behavior s g j → Behavior s g i
  change refl p = p

generic : (s : Shape) (f g : KTm I) → Unary s f → Unary s g →
          Join (sample s f) (sample s g) → Equal s f g
generic s f g h k e = sufficient s f g h k (distinguish s f g h k e)
