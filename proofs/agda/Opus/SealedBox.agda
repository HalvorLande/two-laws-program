{-# OPTIONS --safe --without-K #-}

-- What "histories that differ never meet again" says about a sealed box.
--
--   1. A box with N states has room for at most log2 N settled choices,
--      whatever its dynamics. So it cannot make choices at a steady
--      rate, however low.
--   2. If a law of motion for a box with finitely many states never
--      merges two states, it is reversible: every state has a past.
--   3. The clause binds the whole, not a part. With a notebook beside
--      it, a particle may forget everything.
--   4. It is this clause that does the work. The clause on living
--      measures, as first formalised, is met by a world with four states in
--      which histories do meet again.
--   5. A repaired clause, where one claim has to fit whichever choice
--      was made, does keep them apart. The flat history meets it.
--
-- Nothing here uses quantum theory.
module Opus.SealedBox where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans
        ; _≤_; z≤n; s≤s; ≤-trans; _<_; Fin; fzero; fsuc
        ; fin-inj-le; strict-enlargement-fin; Iso; iso-to-inj)
open import Wall1.LawZero using (World; Setting; old)
open import Wall1.LawZeroStrong using (module Grown)
import Wall1.FlatRecurrence as A
import Wall1.FlatResidual as L
import Wall1.FlatHistory as H
open import Opus.OpenEnded using (pow; below-pow; Choices; word; all-different)
import Wall1.DiscreteGrowth as D

private
  irreflexive : ∀ {n} → ¬ (suc n ≤ n)
  irreflexive (s≤s p) = irreflexive p

  same≤ : ∀ {n} → n ≤ n
  same≤ {zero} = z≤n
  same≤ {suc n} = s≤s same≤

  step≤ : ∀ {n} → n ≤ suc n
  step≤ {zero} = z≤n
  step≤ {suc n} = s≤s step≤

  last-or-before : ∀ {i k} → i < suc k → (i ≡ k) ⊎ (i < k)
  last-or-before {zero} {zero} _ = inl refl
  last-or-before {zero} {suc k} _ = inr (s≤s z≤n)
  last-or-before {suc i} {zero} (s≤s ())
  last-or-before {suc i} {suc k} (s≤s p) with last-or-before p
  ... | inl e = inl (cong suc e)
  ... | inr q = inr (s≤s q)

------------------------------------------------------------------------
-- 1. No steady rate of choices

-- At each moment the box takes one step. Where `Open` says so, the step
-- depends on a choice, and the choice comes from nowhere else.
module Box {State : Set} (start : State) (step : Nat → Bool → State → State)
           (Open : Nat → Bool) where

  run : Choices → Nat → State
  run f zero = start
  run f (suc n) = step n (f n) (run f n)

  Settled : Set
  Settled = ∀ f g n → Open n ≡ true → ¬ (f n ≡ g n) → ∀ m → n < m → ¬ (run f m ≡ run g m)

  -- How many choices have been made before moment T.
  add : Bool → Nat → Nat
  add true k = suc k
  add false k = k

  made : Nat → Nat
  made zero = 0
  made (suc T) = add (Open T) (made T)

  -- The moment of the choice with number p.
  moment : ∀ T p → p < made T → Σ Nat λ n → (n < T) × ((Open n ≡ true) × (made n ≡ p))
  moment (suc T) p lt = go (Open T) refl lt
    where
    later : (Σ Nat λ n → (n < T) × ((Open n ≡ true) × (made n ≡ p))) →
            Σ Nat λ n → (n < suc T) × ((Open n ≡ true) × (made n ≡ p))
    later (n , before , rest) = n , ≤-trans before step≤ , rest
    go : ∀ b → Open T ≡ b → p < add b (made T) →
         Σ Nat λ n → (n < suc T) × ((Open n ≡ true) × (made n ≡ p))
    go false _ lt' = later (moment T p lt')
    go true open-now lt' with last-or-before lt'
    ... | inl refl = T , s≤s same≤ , open-now , refl
    ... | inr before = later (moment T p before)

  module _ {N : Nat} (label : State → Fin N) (tells : ∀ s t → label s ≡ label t → s ≡ t)
           (settled : Settled) where

    few-choices : ∀ T → pow (made T) ≤ N
    few-choices T = fin-inj-le name name-inj
      where
      play : Fin (pow (made T)) → Choices
      play i n = word (made T) i (made n)
      name : Fin (pow (made T)) → Fin N
      name i = label (run (play i) T)
      name-inj : ∀ {i j} → name i ≡ name j → i ≡ j
      name-inj {i} {j} e with D.fin-eq i j
      ... | inl same = same
      ... | inr ne with all-different (made T) i j ne
      ...   | p , lt , differ with moment T p lt
      ...     | n , before , open-now , refl =
        ⊥-elim (settled (play i) (play j) n open-now differ T before (tells _ _ e))

    -- If choices keep coming, however rarely, the box runs out.
    no-steady-rate : ¬ (∀ T → Σ Nat λ n → (T ≤ n) × (Open n ≡ true))
    no-steady-rate again with many N
      where
      climb : ∀ b k → k ≤ add b k
      climb true k = step≤
      climb false k = same≤
      grow : ∀ T n → T ≤ n → made T ≤ made n
      grow zero zero z≤n = z≤n
      grow T (suc n) le with last-or-before (s≤s le)
      ... | inl refl = same≤
      ... | inr (s≤s earlier) = ≤-trans (grow T n earlier) (climb (Open n) (made n))
      many : ∀ k → Σ Nat λ T → k ≤ made T
      many zero = 0 , z≤n
      many (suc k) with many k
      ... | T , enough with again T
      ...   | n , late , open-now = suc n , bump (Open n) open-now
        where
        bump : ∀ b → b ≡ true → suc k ≤ add b (made n)
        bump true _ = s≤s (≤-trans enough (grow T n late))
        bump false ()
    ... | T , enough = irreflexive (≤-trans (below-pow (made T)) (≤-trans (few-choices T) enough))

------------------------------------------------------------------------
-- 2. A law that never merges states is reversible

every-state-has-a-past : ∀ {State : Set} {N} → Iso State (Fin N) → (move : State → State) →
  (∀ s t → move s ≡ move t → s ≡ t) → ∀ t → Σ State λ s → move s ≡ t
every-state-has-a-past {State} {N} e move keeps t with search N inside
  where
  open Iso e
  inside : Fin N → Fin N
  inside i = to (move (from i))
  search : ∀ n (f : Fin n → Fin N) → (Σ (Fin n) λ i → f i ≡ to t) ⊎ (∀ i → ¬ (f i ≡ to t))
  search zero f = inr λ ()
  search (suc n) f with D.fin-eq (f fzero) (to t) | search n (λ i → f (fsuc i))
  ... | inl hit | _ = inl (fzero , hit)
  ... | inr _ | inl (i , hit) = inl (fsuc i , hit)
  ... | inr no | inr none = inr λ { fzero → no ; (fsuc i) → none i }
... | inl (i , hit) = Iso.from e i , iso-to-inj e hit
... | inr none = ⊥-elim (irreflexive (strict-enlargement-fin (λ i → to (move (from i)))
  (λ {i} {j} eq → trans (sym (to-from i))
    (trans (cong to (keeps _ _ (iso-to-inj e eq))) (to-from j))) (to t) none))
  where open Iso e

------------------------------------------------------------------------
-- 3. The whole may remember what a part forgets

module Notebook where
  -- A particle that is reset at every step, and a notebook.
  step : Nat → Bool → Bool × List Bool → Bool × List Bool
  step _ b (_ , notes) = false , b ∷ notes

  open Box (false , []) step (λ _ → true)

  particle : Bool × List Bool → Bool
  particle (p , _) = p

  notes : Bool × List Bool → List Bool
  notes (_ , l) = l

  forgets : ∀ f g n → particle (run f n) ≡ particle (run g n)
  forgets f g zero = refl
  forgets f g (suc n) = refl

  settled : Settled
  settled f g n _ differ m lt e = kept m lt (cong notes e)
    where
    first : ∀ {x y : Bool} {k l} → x ∷ k ≡ y ∷ l → x ≡ y
    first refl = refl
    rest : ∀ {x y : Bool} {k l : List Bool} → x ∷ k ≡ y ∷ l → k ≡ l
    rest refl = refl
    kept : ∀ m → n < m → ¬ (notes (run f m) ≡ notes (run g m))
    kept (suc m) before e with last-or-before before
    ... | inl refl = differ (first e)
    ... | inr earlier = kept m earlier (rest e)

------------------------------------------------------------------------
-- 4. Living measures alone do not keep histories apart

-- The clause as first formalised: the claim may depend on the history.
record FirstMeasures {W : World} (S : Setting W) : Set where
  open World W
  open Setting S
  field
    among : ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ N → Σ Nat λ n → Σ Nat λ m → Σ Claim λ c →
      (N ≤ n) × ((n < m) × ((turn (at r n) ≡ v) × ((turn (at r m) ≡ w) × Binds r c n m)))
    standing : ∀ r → Lawful r → ∀ n N → n < N →
      Σ Nat λ m → Σ Claim λ c → (N ≤ m) × Binds r c n m
    fallible : ∀ c a → Σ Act λ b → (writes b ≡ writes a) × ¬ (quotes c b ≡ quotes c a)

-- Two viewers take turns. Each act must quote the last bit and may write
-- either bit. An old bit can then always be "checked" by comparing the
-- last bit with it, directly or reversed, because the claim that fits
-- may be picked separately on each history.
module Coincidence where
  world : World
  world = record
    { State = Bool × Bool ; Act = Bool × Bool ; begin = false , false
    ; writes = λ { (_ , b) → b } ; grow = λ { (v , _) b → flip v , b }
    ; Legal = λ { (_ , last) (quoted , _) → quoted ≡ last } }
    where
    flip : Bool → Bool
    flip false = true
    flip true = false
  open World world

  flip : Bool → Bool
  flip false = true
  flip true = false

  same : Bool → Bool → Bool
  same false b = b
  same true b = flip b

  setting : Setting world
  setting = record
    { Viewer = Bool ; Sight = Bool ; Claim = Bool ; one = false ; other = true ; plural = λ ()
    ; capacity = 2 ; code = λ { false → fzero ; true → fsuc fzero }
    ; decode = λ { fzero → false ; (fsuc _) → true } ; exact = λ { false → refl ; true → refl }
    ; turn = λ { (v , _) → v } ; sees = λ { _ (_ , last) → last }
    ; quotes = λ { c (quoted , _) → same c quoted } }
  open Setting setting using (Binds; turn)

  bit : State → Bool
  bit (_ , last) = last

  fit : ∀ x y → Σ Bool λ c → same c x ≡ y
  fit false false = false , refl
  fit false true = true , refl
  fit true false = true , refl
  fit true true = false , refl

  checked : ∀ r n m → Σ Bool λ c → Binds r c n m
  checked r n m with fit (bit (at r m)) (writes (r n))
  ... | c , ok = c , λ { (quoted , _) legal → trans (cong (same c) legal) ok }

  whose : ∀ r n → turn (at r (suc n)) ≡ flip (turn (at r n))
  whose r n with at r n
  ... | false , _ = refl
  ... | true , _ = refl

  not-same : ∀ {v w : Bool} → ¬ (v ≡ w) → flip v ≡ w
  not-same {false} {false} ne = ⊥-elim (ne refl)
  not-same {false} {true} _ = refl
  not-same {true} {false} _ = refl
  not-same {true} {true} ne = ⊥-elim (ne refl)

  measures : FirstMeasures setting
  measures = record
    { among = λ r _ v w ne N → meet r v w ne N
    ; standing = λ r _ n N _ → N , fst (checked r n N) , same≤ , snd (checked r n N)
    ; fallible = λ { c (quoted , b) → (flip quoted , b) , refl , other c quoted } }
    where
    other : ∀ c q → ¬ (same c (flip q) ≡ same c q)
    other false false ()
    other false true ()
    other true false ()
    other true true ()
    found : ∀ r v N → Σ Nat λ n → (N ≤ n) × (turn (at r n) ≡ v)
    found r v N with bool-eq (turn (at r N)) v
      where
      bool-eq : (x y : Bool) → (x ≡ y) ⊎ (¬ (x ≡ y))
      bool-eq false false = inl refl
      bool-eq false true = inr λ ()
      bool-eq true false = inr λ ()
      bool-eq true true = inl refl
    ... | inl e = N , same≤ , e
    ... | inr ne = suc N , step≤ , trans (whose r N) (not-same ne)
    meet : ∀ r v w → ¬ (v ≡ w) → ∀ N → Σ Nat λ n → Σ Nat λ m → Σ Bool λ c → (N ≤ n) × ((n < m) ×
      ((turn (at r n) ≡ v) × ((turn (at r m) ≡ w) × Binds r c n m)))
    meet r v w ne N with found r v N
    ... | n , late , e = n , suc n , fst (checked r n (suc n)) , late , same≤ , e ,
      trans (whose r n) (trans (cong flip e) (not-same ne)) , snd (checked r n (suc n))

  -- Two lawful histories choose differently and are in the same state
  -- from moment 2 on.
  meet-again : Σ Run λ r → Σ Run λ q → Lawful r × (Lawful q ×
    ((¬ (writes (r 0) ≡ writes (q 0))) × (∀ n → at r (suc (suc n)) ≡ at q (suc (suc n)))))
  meet-again = follow false , follow true , lawful false , lawful true , (λ ()) , merged
    where
    follow : Bool → Run
    follow b zero = false , b
    follow b (suc zero) = b , false
    follow b (suc (suc n)) = false , false
    merged : ∀ n → at (follow false) (suc (suc n)) ≡ at (follow true) (suc (suc n))
    merged zero = refl
    merged (suc n) = cong (λ s → World.grow world s false) (merged n)
    later : ∀ b n → bit (at (follow b) (suc (suc n))) ≡ false
    later b zero = refl
    later b (suc n) = refl
    lawful : ∀ b → Lawful (follow b)
    lawful b zero = refl
    lawful b (suc zero) = refl
    lawful b (suc (suc n)) = sym (later b n)

------------------------------------------------------------------------
-- 5. The repair

-- At some later time, one and the same claim reports the choice made at
-- time n, whichever choice that was.
Checkable : ∀ {W} → Setting W → Set
Checkable {W} S = ∀ r → Lawful r → ∀ n N → n < N → Σ Nat λ m → Σ Claim λ c →
  (N ≤ m) × (∀ q → Lawful q → (∀ i → i < n → q i ≡ r i) → Binds q c n m)
  where
  open World W
  open Setting S

-- Then histories that chose differently differ again and again.
never-merged : ∀ {W} (S : Setting W) → Checkable S → let open World W in
  ∀ r q → Lawful r → Lawful q → ∀ n → (∀ i → i < n → q i ≡ r i) →
  ¬ (writes (r n) ≡ writes (q n)) → ∀ N → n < N → Σ Nat λ m → (N ≤ m) × ¬ (at r m ≡ at q m)
never-merged {W} S check r q ok ok' n before differ N lt with check r ok n N lt
... | m , c , late , binds = m , late , λ e → differ
  (trans (sym (binds r ok (λ _ _ → refl) (r m) (ok m)))
         (binds q ok' before (r m) (carry e (ok m))))
  where
  open World W
  carry : ∀ {s t a} → s ≡ t → Legal s a → Legal t a
  carry refl x = x

-- The coincidence world does not meet it.
not-by-coincidence : ¬ Checkable Coincidence.setting
not-by-coincidence check with Coincidence.meet-again
... | r , q , ok , ok' , differ , merged
  with never-merged Coincidence.setting check r q ok ok' 0 (λ _ ()) differ 2 (s≤s z≤n)
...   | suc (suc m) , _ , apart = apart (merged m)
...   | zero , () , _
...   | suc zero , s≤s () , _

-- The flat history, and so the growing one, does.
flat-is-checkable : Checkable Grown.setting
flat-is-checkable r _ n N lt with A.Stream.visits (Grown.bits r) N n lt
... | m , late , e = m , old , late , λ q ok _ →
  Grown.again q n m (trans (schedule (Grown.bits q) (Grown.bits r) m) e)
  where
  -- Which old event is audited depends on the time only.
  rank : H.State → Nat
  rank s = H.size (H.cursor s)
  schedule : ∀ f g m → A.Stream.pos f m ≡ A.Stream.pos g m
  schedule f g m = trans (sym (cong rank (H.reachable f m)))
    (trans (L.sync {h = H.log (H.path f m)} {k = H.log (H.path g m)}
                   (trans (H.depth f m) (sym (H.depth g m))))
           (cong rank (H.reachable g m)))
