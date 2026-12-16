{-# OPTIONS --safe --without-K #-}

-- The receiver is asked only for two terminal outputs. It has a single
-- opaque binary operation and gets no name or index for the test.
-- Its actual terminal executions below never need to construct an open
-- expression. We derive a generic expression by symbolic execution.
module Wall1.SelectorReceiver where

open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (fzero; _×_; _,_; ¬_; cong; sym; trans; subst; _≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open _×_ using (proj₁; proj₂)
open import Wall1.OpenNormalization using
  (Term; star; z; R; ask; _≈_; under; same; inside; join; back; identical;
   Sub; images; image; body; sub; apply; along; Chain; resume; nf; flatten; replay; sound)
import Wall1.FixedNeutral as F
import Wall1.MovingNeutral as M
import Wall1.SelectorCost as C
import Wall1.SelectorLimit as L

-- Earlier results can be used repeatedly. Out-of-range slots have
-- a harmless default. No template contains a call to the late operation.
data Template : Set where
  point mark : Template
  slot : Nat → Template
  elim : Template → Template → Template

data Steps : Set where
  start : Steps
  fire : Steps → Template → Template → Steps

record Plan : Set where
  constructor plan
  field
    steps : Steps
    result : Template
open Plan

length : Steps → Nat
length start = zero
length (fire s _ _) = suc (length s)

budget : Plan → Nat
budget r = length (steps r)

private
  variable
    n : Nat
    x : Term n
    l : List (Term n)

get : List (Term n) → Nat → Term n
get [] _ = star
get (v ∷ _) zero = v
get (_ ∷ vs) (suc j) = get vs j

eval : Term n → List (Term n) → Template → Term n
eval w vs point = star
eval w vs mark = w
eval w vs (slot j) = get vs j
eval w vs (elim a b) = R (eval w vs a) (eval w vs b)

Op : Nat → Set
Op k = Term k → Term k → Term k

execute : Term n → Op n → Steps → List (Term n)
execute w op start = []
execute w op (fire s a b) = op (eval w vs a) (eval w vs b) ∷ vs
  where vs = execute w op s

run : Term n → Op n → Plan → Term n
run w op r = eval w (execute w op (steps r)) (result r)

-- Actual interface. A receiver uses only the mark and the action on
-- its chosen arguments. Neither the assignment nor its syntax is given
-- to the encoder, the templates or the individual continuation steps.
terminal : Sub 1 n → Plan → Term n
terminal σ = run (image σ) (apply (body σ fzero))

symbolic : Plan → Term 1
symbolic = run z (ask fzero)

private
  rename : Sub 1 n → List (Term 1) → List (Term n)
  rename σ [] = []
  rename σ (v ∷ vs) = sub σ v ∷ rename σ vs

  renamed : ∀ (σ : Sub 1 n) vs j → get (rename σ vs) j ≡ sub σ (get vs j)
  renamed σ [] j = refl
  renamed σ (v ∷ vs) zero = refl
  renamed σ (v ∷ vs) (suc j) = renamed σ vs j

  fills : ∀ (σ : Sub 1 n) vs t → eval (image σ) (rename σ vs) t ≡ sub σ (eval z vs t)
  fills σ vs point = refl
  fills σ vs mark = refl
  fills σ vs (slot j) = renamed σ vs j
  fills σ vs (elim a b) rewrite fills σ vs a | fills σ vs b = refl

  steps-law : ∀ (σ : Sub 1 n) s → execute (image σ) (apply (body σ fzero)) s ≡
                      rename σ (execute z (ask fzero) s)
  steps-law σ start = refl
  steps-law σ (fire s a b) rewrite steps-law σ s
    | fills σ (execute z (ask fzero) s) a | fills σ (execute z (ask fzero) s) b = refl

commutes : ∀ (σ : Sub 1 n) r → terminal σ r ≡ sub σ (symbolic r)
commutes σ (plan s t) rewrite steps-law σ s = fills σ (execute z (ask fzero) s) t

Matches : Term 1 → Plan → Set
Matches t r = (terminal F.plain r ≈ sub F.plain t) ×
              (terminal F.tagged r ≈ sub F.tagged t)

-- Only these two executions are needed in the hypothesis.
generic : ∀ t r → Matches t r → symbolic r ≈ t
generic t r (h , k) = F.separates (symbolic r) t
  (join (back (identical (commutes F.plain r))) h)
  (join (back (identical (commutes F.tagged r))) k)

single : ∀ t r → terminal M.Simple.code r ≈ sub M.Simple.code t → symbolic r ≈ t
single t r h = M.Simple.separates (symbolic r) t
  (join (back (identical (commutes M.Simple.code r))) h)

every : ∀ t r → symbolic r ≈ t → ∀ (σ : Sub 1 n) → terminal σ r ≈ sub σ t
every t r h σ = join (identical (commutes σ r)) (along σ h)

any-chain : ∀ {m} t r → Matches t r → (cs : Chain 1 m) →
            resume cs (nf (symbolic r)) ≡ nf (sub (flatten cs) t)
any-chain t r h cs rewrite sound (generic t r h) = replay cs t

-- Each symbolic step can add just one entry to the live call schedule.
private
  access : ∀ (vs : List (Term 1)) j → C.Free vs (get vs j)
  access [] j = C.unit
  access (_ ∷ _) zero = C.use C.here
  access (_ ∷ vs) (suc j) = C.lift C.there (access vs j)

  free : ∀ (vs : List (Term 1)) t → C.Free vs (eval z vs t)
  free vs point = C.unit
  free vs mark = C.mark
  free vs (slot j) = access vs j
  free vs (elim a b) = C.elim (free vs a) (free vs b)

  log : Steps → List (Term 1)
  log = execute z (ask fzero)

  built : ∀ s → C.Schedule (log s)
  built start = C.start
  built (fire s a b) = C.pay (built s) (free (log s) a) (free (log s) b)

  counted : ∀ s → C.size (log s) ≡ length s
  counted start = refl
  counted (fire s a b) = cong suc (counted s)

necessary : ∀ t r → symbolic r ≈ t → C.cost t ≤ budget r
necessary t (plan s u) h = subst (C.cost t ≤_) (counted s)
  (C.minimum t (built s) (C.convert (free (log s) u) h))

-- Compile the optimal schedule into a first-order plan. The output
-- carries only templates and indices. All equality witnesses disappear.
private
  address : ∀ {l : List (Term 1)} {u} → u C.∈ l → Nat
  address C.here = zero
  address (C.there e) = suc (address e)

  template : ∀ {l : List (Term 1)} {t} → C.Free l t → Template
  template C.unit = point
  template C.mark = mark
  template (C.use e) = slot (address e)
  template (C.elim d e) = elim (template d) (template e)
  template (C.convert d e) = template d

  compile : ∀ {l : List (Term 1)} → C.Schedule l → Steps
  compile C.start = start
  compile (C.pay s d e) = fire (compile s) (template d) (template e)

  agrees : List (Term 1) → List (Term 1) → Set
  agrees vs xs = ∀ {u} (m : u C.∈ xs) → get vs (address m) ≈ u

  output : ∀ {vs xs t} (d : C.Free xs t) → agrees vs xs → eval z vs (template d) ≈ t
  output C.unit h = same
  output C.mark h = same
  output (C.use e) h = h e
  output (C.elim d e) h = under (output d h) (output e h)
  output (C.convert d e) h = join (output d h) e

  correct : ∀ {xs} (s : C.Schedule xs) → agrees (log (compile s)) xs
  correct C.start ()
  correct (C.pay {i = fzero} s d e) C.here =
    inside fzero (output d (correct s)) (output e (correct s))
  correct (C.pay s d e) (C.there m) = correct s m

  exact : ∀ {xs : List (Term 1)} (s : C.Schedule xs) → length (compile s) ≡ C.size xs
  exact C.start = refl
  exact (C.pay s d e) = cong suc (exact s)

issue : Term 1 → Plan
issue t = plan (compile (C.order t)) (template (C.attains t))

attains : ∀ t → symbolic (issue t) ≈ t
attains t = output (C.attains t) (correct (C.order t))

optimal : ∀ t → budget (issue t) ≡ C.cost t
optimal t = exact (C.order t)

always : ∀ t (σ : Sub 1 n) → terminal σ (issue t) ≈ sub σ t
always t = every t (issue t) (attains t)

-- Therefore the exact cost at two fixed terminal tests equals the
-- optimum for all uses. No generic-term premise on the interface.
AtMost : Nat → Term 1 → Set
AtMost k t = Σ Plan (λ r → (budget r ≤ k) × Matches t r)

lower : ∀ k t → AtMost k t → C.cost t ≤ k
lower k t (r , bound , h) = ≤-trans (necessary t r (generic t r h)) bound

upper : ∀ k t → C.cost t ≤ k → AtMost k t
upper k t h = issue t , subst (_≤ k) (sym (optimal t)) h ,
              always t F.plain , always t F.tagged

private
  impossible : ∀ k → ¬ (suc k ≤ k)
  impossible zero ()
  impossible (suc k) (s≤s e) = impossible k e

-- A finite-use decoder cannot even reproduce the terminal observations
-- on the depth-one family. The encoder and the data carrier are arbitrary.
module Bounded {D : Set} (send : Term 1 → D) (prepare : D → Plan)
               (k : Nat) (bound : ∀ t → budget (prepare (send t)) ≤ k) where
  witness = L.flat (suc k)

  shallow : L.depth witness ≡ 1
  shallow = L.depth-one k

  fails : ¬ Matches witness (prepare (send witness))
  fails h = impossible k (subst (_≤ k) (L.flat-cost (suc k))
    (lower k witness (prepare (send witness) , bound witness , h)))
