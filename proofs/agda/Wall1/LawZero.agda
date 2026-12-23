{-# OPTIONS --safe --without-K #-}

-- Law 0 (Paper 1, "The Law of Appearance") stated as a property of an
-- arbitrary world, then tested on the flat history of FlatIndependence.
--
--   To appear as a shared cosmos, undivided actuality contracts into
--   finite viewpoints, sets living measures among them, and plays out
--   open choices.
--
-- Result. The flat history satisfies every clause below, under both
-- selection policies, and still has no small products, no small sums
-- and no informative loop at any positive stage. LawZero.md gives the
-- reading of each clause and what this does not settle.
module Wall1.LawZero where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; Iso)

------------------------------------------------------------------------
-- 1. Worlds and the three clauses

-- What Laws 1 and 2 hand over: states, and which act may come next.
-- An act writes one bit. It may also contain claims about the past,
-- which can make it illegal but cannot otherwise affect the state.
record World : Set₁ where
  field
    State Act : Set
    begin : State
    writes : Act → Bool
    grow : State → Bool → State
    Legal : State → Act → Set

  Run : Set
  Run = Nat → Act

  at : Run → Nat → State
  at r zero = begin
  at r (suc n) = grow (at r n) (writes (r n))

  Lawful : Run → Set
  Lawful r = ∀ n → Legal (at r n) (r n)

-- Who is there, what each can see, and what an act quotes. All sights
-- are functions of ONE state, and the capacity never grows.
record Setting (W : World) : Set₁ where
  open World W
  field
    Viewer Sight Claim : Set
    one other : Viewer
    plural : ¬ (one ≡ other)
    capacity : Nat
    code : Sight → Fin capacity
    decode : Fin capacity → Sight
    exact : ∀ x → decode (code x) ≡ x
    turn : State → Viewer
    sees : Viewer → State → Sight
    quotes : Claim → Act → Bool

  -- At time m EVERY legal act must quote what was written at time n.
  Binds : Run → Claim → Nat → Nat → Set
  Binds r c n m = ∀ a → Legal (at r m) a → quotes c a ≡ writes (r n)

module _ {W : World} (S : Setting W) where
  open World W
  open Setting S

  -- "undivided actuality contracts into finite viewpoints"
  record FiniteViewpoints : Set where
    field
      -- Nobody is blind, however late it is.
      sighted : ∀ v N → Σ Run λ r → Σ Run λ q → Lawful r × Lawful q ×
        Σ Nat λ m → (N ≤ m) × ¬ (sees v (at r m) ≡ sees v (at q m))
      -- Everyone, on their own turn, misses something that later binds.
      -- Both runs write the same bits from then on, so the difference
      -- was already there and not visible.
      hidden : ∀ v N → Σ Run λ r → Σ Run λ q → Lawful r × Lawful q ×
        Σ Nat λ m → (N ≤ m) × (turn (at r m) ≡ v) × (turn (at q m) ≡ v) ×
          (sees v (at r m) ≡ sees v (at q m)) ×
          (∀ j → m ≤ j → writes (r j) ≡ writes (q j)) ×
          Σ Nat λ k → (m ≤ k) × (∀ a → Legal (at r k) a → ¬ Legal (at q k) a)
      -- Nothing actual lies outside all viewpoints taken together.
      undivided : ∀ r q → Lawful r → Lawful q →
        (∀ v n → sees v (at r n) ≡ sees v (at q n)) → ∀ n → at r n ≡ at q n

  -- "sets living measures among them"
  record LivingMeasures : Set where
    field
      -- Between any two viewers, arbitrarily late, on every history:
      -- one and the same claim forces the second to repeat what the first
      -- wrote, whichever choice was made at time n.
      among : ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ N →
        Σ Nat λ n → Σ Nat λ m → Σ Claim λ c → (N ≤ n) × (n < m) ×
          (turn (at r n) ≡ v) × (turn (at r m) ≡ w) ×
          (∀ q → Lawful q → (∀ i → i < n → q i ≡ r i) → Binds q c n m)
      -- No event is ever finally beyond checking (with one uniform claim
      -- across all lawful continuations agreeing before n).
      standing : ∀ r → Lawful r → ∀ n N → n < N →
        Σ Nat λ m → Σ Claim λ c → (N ≤ m) ×
          (∀ q → Lawful q → (∀ i → i < n → q i ≡ r i) → Binds q c n m)
      -- The comparison can fail: a misquotation can always be uttered.
      fallible : ∀ c a → Σ Act λ b →
        (writes b ≡ writes a) × ¬ (quotes c b ≡ quotes c a)

  -- "and plays out open choices"
  record OpenChoices : Set where
    field
      -- At every point of every history the other bit was also lawful.
      tie : ∀ r → Lawful r → ∀ n → Σ Run λ q → Lawful q ×
        (∀ i → i < n → q i ≡ r i) × ¬ (writes (q n) ≡ writes (r n))
      -- Whichever is played, the two histories never meet again.
      settled : ∀ r q → Lawful r → Lawful q → ∀ n →
        ¬ (writes (r n) ≡ writes (q n)) → ∀ m → n < m → ¬ (at r m ≡ at q m)
      -- Every viewer gets to choose, again and again.
      everyone : ∀ r → Lawful r → ∀ v N →
        Σ Nat λ n → (N ≤ n) × (turn (at r n) ≡ v)

record Law0 (W : World) : Set₁ where
  field
    setting : Setting W
    viewpoints : FiniteViewpoints setting
    measures : LivingMeasures setting
    choices : OpenChoices setting

------------------------------------------------------------------------
-- 2. The clauses are not empty. Each control fails for EVERY choice of
-- viewers, sights, turns and claims.

private
  absurd : ¬ (false ≡ true)
  absurd ()

-- Nothing is ever checked, so no measure binds.
module Unchecked where
  world : World
  world = record { State = ⊤ ; Act = Bool × Bool ; begin = tt
    ; writes = _×_.proj₂ ; grow = λ _ _ → tt ; Legal = λ _ _ → ⊤ }

  fails : (S : Setting world) → ¬ LivingMeasures S
  fails S L with LivingMeasures.standing L (λ _ → false , false) (λ _ → tt) 0 1 (s≤s z≤n)
  ... | m , c , _ , binds with LivingMeasures.fallible L c (false , false)
  ...   | b , _ , differ = differ (trans (binds (λ _ → false , false) (λ _ → tt) (λ _ ()) b tt)
                                         (sym (binds (λ _ → false , false) (λ _ → tt) (λ _ ()) (false , false) tt)))

-- Only one act exists, so nothing is open.
module Clockwork where
  world : World
  world = record { State = Nat ; Act = ⊤ ; begin = 0
    ; writes = λ _ → false ; grow = λ n _ → suc n ; Legal = λ _ _ → ⊤ }

  fails : (S : Setting world) → ¬ OpenChoices S
  fails S C with OpenChoices.tie C (λ _ → tt) (λ _ → tt) 0
  ... | _ , _ , _ , differ = differ refl

-- Every act must quote the last bit and may then write either bit.
-- Comparison and choice are real, but whoever sees anything sees all.
module Relay where
  world : World
  world = record { State = Bool ; Act = Bool × Bool ; begin = false
    ; writes = _×_.proj₂ ; grow = λ _ x → x ; Legal = λ s a → _×_.proj₁ a ≡ s }
  open World world

  private
    decide : ∀ {n k} → n ≤ k → (n ≡ k) ⊎ (Σ Nat λ j → (k ≡ suc j) × (n ≤ j))
    decide {k = zero} z≤n = inl refl
    decide {k = suc k} z≤n = inr (k , refl , z≤n)
    decide (s≤s p) with decide p
    ... | inl refl = inl refl
    ... | inr (j , refl , q) = inr (suc j , refl , s≤s q)

    injective : {A : Set} (f : Bool → A) {x y : Bool} → ¬ (f x ≡ f y) →
                ∀ u v → f u ≡ f v → u ≡ v
    injective f ne false false _ = refl
    injective f ne true true _ = refl
    injective f {false} {false} ne false true _ = ⊥-elim (ne refl)
    injective f {true} {true} ne false true _ = ⊥-elim (ne refl)
    injective f {false} {true} ne false true e = ⊥-elim (ne e)
    injective f {true} {false} ne false true e = ⊥-elim (ne (sym e))
    injective f {false} {false} ne true false _ = ⊥-elim (ne refl)
    injective f {true} {true} ne true false _ = ⊥-elim (ne refl)
    injective f {false} {true} ne true false e = ⊥-elim (ne (sym e))
    injective f {true} {false} ne true false e = ⊥-elim (ne e)

  fails : (S : Setting world) → ¬ FiniteViewpoints S
  fails S F with FiniteViewpoints.sighted F (Setting.one S) 0
               | FiniteViewpoints.hidden F (Setting.one S) 0
  ... | _ , _ , _ , _ , _ , _ , differ
      | r , q , lawful , _ , m , _ , _ , _ , alike , writes-same , k , late , clash =
    clash (r k) (lawful k) (trans (lawful k) (same k late))
    where
    same : ∀ k → m ≤ k → at r k ≡ at q k
    same k late with decide late
    ... | inl refl = injective (Setting.sees S (Setting.one S)) differ _ _ alike
    ... | inr (j , refl , le) = writes-same j le

------------------------------------------------------------------------
-- 3. The flat history as two laboratories taking turns

open import Wall1.FlatHistory
  using (State; log; cursor; root; push; Seal; seal; tip; audit; fresh; issue
        ; Allowed; Word; head; size; height; path; depth; written; load
        ; reachable; backed; Suffix)
open import Wall1.FlatSelection using (Policy; module Stage; single)
open import Wall1.FlatIndependence using (Step; step; flash)
open import StreamA.ActivationBoundary
  using (Bits; splice; prefix-state) renaming (old to before; first to after)
import Wall1.FlatMachine as M
import Wall1.FlatRecurrence as A
import Wall1.FlatResidual as L
import Wall1.FlatCapacity as B
import Wall1.FlatTypes as T
import StreamA.FlatDeadlines as D

-- The events of the flat model, under any rule for which acts may come next.
Events : (State → Seal → Set) → World
Events Rule = record { State = State ; Act = Seal ; begin = root
  ; writes = fresh ; grow = push ; Legal = Rule }

-- The legal acts are exactly the eligible seals of the original model.
-- `grow s (fresh a)` is by definition its integration step.
Flat : Policy → World
Flat p = Events λ s a → Stage.Eligible s p (single a)

data Lab : Set where
  left right : Lab

swap : Lab → Lab
swap left = right
swap right = left

lab : Nat → Lab
lab zero = left
lab (suc n) = swap (lab n)

-- On its turn a laboratory reads two cells. Otherwise it reads nothing.
data Sight : Set where
  blank : Sight
  shown : Bool → Bool → Sight

look : Lab → Lab → Bool → Bool → Sight
look left left x y = shown x y
look right right x y = shown x y
look left right _ _ = blank
look right left _ _ = blank

data Claim : Set where
  last old : Claim

private
  code5 : Sight → Fin 5
  code5 blank = fzero
  code5 (shown false false) = fsuc fzero
  code5 (shown false true) = fsuc (fsuc fzero)
  code5 (shown true false) = fsuc (fsuc (fsuc fzero))
  code5 (shown true true) = fsuc (fsuc (fsuc (fsuc fzero)))

  decode5 : Fin 5 → Sight
  decode5 fzero = blank
  decode5 (fsuc fzero) = shown false false
  decode5 (fsuc (fsuc fzero)) = shown false true
  decode5 (fsuc (fsuc (fsuc fzero))) = shown true false
  decode5 (fsuc (fsuc (fsuc (fsuc fzero)))) = shown true true

  exact5 : ∀ x → decode5 (code5 x) ≡ x
  exact5 blank = refl
  exact5 (shown false false) = refl
  exact5 (shown false true) = refl
  exact5 (shown true false) = refl
  exact5 (shown true true) = refl

  flip : Bool → Bool
  flip false = true
  flip true = false

  flip-apart : ∀ b → ¬ (flip b ≡ b)
  flip-apart false ()
  flip-apart true ()

  up : ∀ {n} → n ≤ suc n
  up {zero} = z≤n
  up {suc n} = s≤s up

  tip-is : ∀ s x → head (log (push s x)) ≡ x
  tip-is s x rewrite written s x = refl

  look-own : ∀ l x y → look l l x y ≡ shown x y
  look-own left _ _ = refl
  look-own right _ _ = refl

  shown-tip : ∀ {x y u v} → shown x y ≡ shown u v → x ≡ u
  shown-tip refl = refl

  same-lab : ∀ v w → (v ≡ w) ⊎ (swap v ≡ w)
  same-lab left left = inl refl
  same-lab left right = inr refl
  same-lab right left = inr refl
  same-lab right right = inl refl

  when : ∀ v N → Σ Nat λ n → (N ≤ n) × (lab n ≡ v)
  when v N with same-lab (lab N) v
  ... | inl e = N , ≤-refl , e
  ... | inr e = suc N , up , e

  pos : Bits → Nat → Nat
  pos f = A.Stream.pos f

  -- The audit position depends on the time only, not on the bits.
  position : ∀ f g m → pos f m ≡ pos g m
  position f g m =
    trans (sym (cong rank (reachable f m)))
      (trans (L.sync {h = log (path f m)} {k = log (path g m)}
                     (trans (depth f m) (sym (depth g m))))
             (cong rank (reachable g m)))
    where
    rank : State → Nat
    rank s = size (cursor s)

  rooted : ∀ f m → Suffix (cursor (path f m)) (log (path f m))
  rooted f m = subst (λ t → Suffix (cursor t) (log t)) (reachable f m)
                     (backed (log (path f m)))

  -- What the audit cell shows is the bit written at its position.
  reads : ∀ f m j → pos f m ≡ suc j → head (cursor (path f m)) ≡ f j
  reads f m j e = trans (sym (M.address (rooted f m)))
    (trans (cong (M.cell (log (path f m))) e)
           (A.Stream.record-at f m j (subst (λ k → k ≤ m) e bound)))
    where
    bound : pos f m ≤ m
    bound = subst (λ k → pos f m ≤ k) (depth f m) (M.shorter (rooted f m))

  silent : ∀ f m → (∀ j → pos f m ≡ suc j → f j ≡ false) →
           head (cursor (path f m)) ≡ false
  silent f m h = go (pos f m) refl
    where
    empty : ∀ c → size c ≡ 0 → head c ≡ false
    empty [] _ = refl
    empty (_ ∷ _) ()
    go : ∀ k → pos f m ≡ k → head (cursor (path f m)) ≡ false
    go zero e = empty (cursor (path f m)) e
    go (suc j) e = trans (reads f m j e) (h j e)

-- Only two facts about the rule are used: each seal that quotes
-- correctly is legal, with either bit, and nothing else is.
module Turns (Rule : State → Seal → Set)
             (may : ∀ s x → Rule s (issue s x))
             (must : ∀ s a → Rule s a → Allowed s a) where
  open World (Events Rule) hiding (State)

  setting : Setting (Events Rule)
  setting = record
    { Viewer = Lab ; Sight = Sight ; Claim = Claim
    ; one = left ; other = right ; plural = λ ()
    ; capacity = 5 ; code = code5 ; decode = decode5 ; exact = exact5
    ; turn = λ s → lab (height s)
    ; sees = λ v s → look v (lab (height s)) (head (log s)) (head (cursor s))
    ; quotes = λ { last → tip ; old → audit } }
  open Setting setting hiding (Sight; Claim)

  bits : Run → Bits
  bits r n = fresh (r n)

  seals : Bits → Run
  seals f n = issue (path f n) (f n)

  -- Lawful runs and bit streams are the same thing.
  along : ∀ r n → at r n ≡ path (bits r) n
  along r zero = refl
  along r (suc n) = cong (λ s → push s (fresh (r n))) (along r n)

  lawful : ∀ f → Lawful (seals f)
  lawful f n = subst (λ s → Rule s (seals f n))
    (sym (along (seals f) n)) (may (path f n) (f n))

  -- The number of events is the time.
  clock : ∀ r n → height (at r n) ≡ n
  clock r n = trans (cong height (along r n)) (depth (bits r) n)

  private
    here : ∀ r m a → Legal (at r m) a → a ≡ issue (path (bits r) m) (fresh a)
    here r m a ok = trans (must (at r m) a ok)
      (cong (λ s → issue s (fresh a)) (along r m))

    turn-at : ∀ r n → turn (at r n) ≡ lab n
    turn-at r n = cong lab (clock r n)

    sight : ∀ r m → sees (lab m) (at r m) ≡
      shown (head (log (path (bits r) m))) (head (cursor (path (bits r) m)))
    sight r m rewrite along r m | depth (bits r) m = look-own (lab m) _ _

  -- The next act, always by the other laboratory, must quote the bit
  -- just written. No waiting is involved.
  at-once : ∀ r n → Binds r last n (suc n)
  at-once r n a ok = trans (cong tip (here r (suc n) a ok))
    (tip-is (path (bits r) n) (bits r n))

  again : ∀ r n m → pos (bits r) m ≡ suc n → Binds r old n m
  again r n m e a ok = trans (cong audit (here r m a ok)) (reads (bits r) m n e)

  measures : LivingMeasures setting
  measures = record { among = among ; standing = standing ; fallible = fallible }
    where
    among : ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ N →
      Σ Nat λ n → Σ Nat λ m → Σ Claim λ c → (N ≤ n) × (n < m) ×
        (turn (at r n) ≡ v) × (turn (at r m) ≡ w) ×
        (∀ q → Lawful q → (∀ i → i < n → q i ≡ r i) → Binds q c n m)
    among r _ v w ne N with when v N | same-lab v w
    ... | n , le , e | inl same = ⊥-elim (ne same)
    ... | n , le , e | inr e' = n , suc n , last , le , ≤-refl , trans (turn-at r n) e ,
      trans (turn-at r (suc n)) (trans (cong swap e) e') , λ q _ _ → at-once q n

    standing : ∀ r → Lawful r → ∀ n N → n < N →
      Σ Nat λ m → Σ Claim λ c → (N ≤ m) ×
        (∀ q → Lawful q → (∀ i → i < n → q i ≡ r i) → Binds q c n m)
    standing r _ n N lt with A.Stream.visits (bits r) N n lt
    ... | m , le , e = m , old , le , λ q _ _ →
      again q n m (trans (position (bits q) (bits r) m) e)

    fallible : ∀ c a → Σ Seal λ b →
      (fresh b ≡ fresh a) × ¬ (quotes c b ≡ quotes c a)
    fallible last (seal t u x) = seal (flip t) u x , refl , flip-apart t
    fallible old (seal t u x) = seal t (flip u) x , refl , flip-apart u

  choices : OpenChoices setting
  choices = record { tie = tie ; settled = settled ; everyone = everyone }
    where
    tie : ∀ r → Lawful r → ∀ n → Σ Run λ q → Lawful q ×
      (∀ i → i < n → q i ≡ r i) × ¬ (fresh (q n) ≡ fresh (r n))
    tie r ok n = seals g , lawful g , agree ,
      λ e → flip-apart (bits r n) (trans (sym (after n (bits r) other-bit)) e)
      where
      other-bit g : Bits
      other-bit _ = flip (bits r n)
      g = splice n (bits r) other-bit
      weaken : ∀ {i n} → i < n → i ≤ n
      weaken (s≤s z≤n) = z≤n
      weaken (s≤s (s≤s p)) = s≤s (weaken (s≤s p))
      agree : ∀ i → i < n → seals g i ≡ r i
      agree i lt = trans
        (trans (cong (λ s → issue s (g i)) (prefix-state n (bits r) other-bit i (weaken lt)))
               (cong (issue (path (bits r) i)) (before n (bits r) other-bit i lt)))
        (sym (here r i (r i) (ok i)))

    settled : ∀ r q → Lawful r → Lawful q → ∀ n →
      ¬ (fresh (r n) ≡ fresh (q n)) → ∀ m → n < m → ¬ (at r m ≡ at q m)
    settled r q _ _ n ne m lt e = ne
      (trans (sym (A.Stream.record-at (bits r) m n lt))
        (trans (cong (λ s → M.stored (log s) n)
                     (trans (sym (along r m)) (trans e (along q m))))
               (A.Stream.record-at (bits q) m n lt)))

    everyone : ∀ r → Lawful r → ∀ v N → Σ Nat λ n → (N ≤ n) × (turn (at r n) ≡ v)
    everyone r _ v N with when v N
    ... | n , le , e = n , le , trans (turn-at r n) e

  private
    zeros ones : Bits
    zeros _ = false
    ones _ = true

    -- A stream whose only true bit is at position 0 or at position 1.
    mark : Bool → Bits
    mark false zero = true
    mark false (suc _) = false
    mark true zero = false
    mark true (suc zero) = true
    mark true (suc (suc _)) = false

    place : Bool → Nat
    place false = 0
    place true = 1

    marked : ∀ b → mark b (place b) ≡ true
    marked false = refl
    marked true = refl

    clear : ∀ b j → ¬ (j ≡ place b) → mark b j ≡ false
    clear false zero ne = ⊥-elim (ne refl)
    clear false (suc _) _ = refl
    clear true zero _ = refl
    clear true (suc zero) ne = ⊥-elim (ne refl)
    clear true (suc (suc _)) _ = refl

    -- One of the first two events is not under the audit cell.
    choose : ∀ k → Σ Bool λ b → ¬ (k ≡ suc (place b))
    choose zero = false , λ ()
    choose (suc zero) = true , λ ()
    choose (suc (suc _)) = false , λ ()

    drop : ∀ {i j} → suc i ≡ suc j → i ≡ j
    drop refl = refl

  viewpoints : FiniteViewpoints setting
  viewpoints = record { sighted = sighted ; hidden = hidden ; undivided = undivided }
    where
    sighted : ∀ v N → Σ Run λ r → Σ Run λ q → Lawful r × Lawful q ×
      Σ Nat λ m → (N ≤ m) × ¬ (sees v (at r m) ≡ sees v (at q m))
    sighted v N with when v (suc N)
    ... | suc m , s≤s le , refl = seals zeros , seals ones , lawful zeros , lawful ones ,
      suc m , ≤-trans le up , λ e → absurd
        (trans (sym (tip-is (path zeros m) false))
          (trans (shown-tip (trans (sym (sight (seals zeros) (suc m)))
                              (trans e (sight (seals ones) (suc m)))))
                 (tip-is (path ones m) true)))

    hidden : ∀ v N → Σ Run λ r → Σ Run λ q → Lawful r × Lawful q ×
      Σ Nat λ m → (N ≤ m) × (turn (at r m) ≡ v) × (turn (at q m) ≡ v) ×
        (sees v (at r m) ≡ sees v (at q m)) ×
        (∀ j → m ≤ j → fresh (r j) ≡ fresh (q j)) ×
        Σ Nat λ k → (m ≤ k) × (∀ a → Legal (at r k) a → ¬ Legal (at q k) a)
    hidden v N with when v (suc (suc (suc N)))
    ... | m@(suc (suc (suc n))) , s≤s (s≤s (s≤s le)) , refl with choose (pos zeros m)
    ...   | b , unseen with A.Stream.visits zeros m (place b) (early b)
      where
      early : ∀ b → place b < suc (suc (suc n))
      early false = s≤s z≤n
      early true = s≤s (s≤s z≤n)
    ...     | k , late , e =
      seals zeros , seals f , lawful zeros , lawful f ,
      m , ≤-trans le (≤-trans up (≤-trans up up)) ,
      turn-at (seals zeros) m , turn-at (seals f) m , alike , quiet , k , late , clash
      where
      f : Bits
      f = mark b
      last-quiet : ∀ b → mark b (suc (suc n)) ≡ false
      last-quiet false = refl
      last-quiet true = refl
      alike : sees (lab m) (at (seals zeros) m) ≡ sees (lab m) (at (seals f) m)
      alike = trans (sight (seals zeros) m) (trans both (sym (sight (seals f) m)))
        where
        cell : head (cursor (path f m)) ≡ false
        cell = silent f m λ j q → clear b j λ { refl →
          unseen (trans (position zeros f m) q) }
        both : shown (head (log (path zeros m))) (head (cursor (path zeros m))) ≡
               shown (head (log (path f m))) (head (cursor (path f m)))
        both rewrite silent zeros m (λ _ _ → refl) | cell
                   | tip-is (path zeros (suc (suc n))) false
                   | tip-is (path f (suc (suc n))) (f (suc (suc n))) | last-quiet b = refl
      quiet : ∀ j → m ≤ j → zeros j ≡ f j
      quiet (suc (suc (suc j))) _ = sym (tail b)
        where
        tail : ∀ b → mark b (suc (suc (suc j))) ≡ false
        tail false = refl
        tail true = refl
      quiet zero ()
      quiet (suc zero) (s≤s ())
      quiet (suc (suc zero)) (s≤s (s≤s ()))
      clash : ∀ a → Legal (at (seals zeros) k) a → ¬ Legal (at (seals f) k) a
      clash a x y = absurd (trans (sym (again (seals zeros) (place b) k e a x))
        (trans (again (seals f) (place b) k (trans (position f zeros k) e) a y) (marked b)))

    undivided : ∀ r q → Lawful r → Lawful q →
      (∀ v n → sees v (at r n) ≡ sees v (at q n)) → ∀ n → at r n ≡ at q n
    undivided r q _ _ same zero = refl
    undivided r q x y same (suc n)
      rewrite undivided r q x y same n = cong (push (at q n)) bit
      where
      bit : fresh (r n) ≡ fresh (q n)
      bit = trans (sym (tip-is (path (bits r) n) (fresh (r n))))
        (trans (shown-tip (trans (sym (sight r (suc n)))
                            (trans (same (lab (suc n)) (suc n)) (sight q (suc n)))))
               (tip-is (path (bits q) n) (fresh (q n))))

  satisfied : Law0 (Events Rule)
  satisfied = record { setting = setting ; viewpoints = viewpoints
                     ; measures = measures ; choices = choices }

quotes-right : ∀ p s a → Stage.Eligible s p (single a) → Allowed s a
quotes-right p s a ok = _×_.proj₁ (Stage.legal s p
  (fst (_×_.proj₁ (Stage.Eligible.prime-base ok))))

module Laboratories (p : Policy) =
  Turns (λ s a → Stage.Eligible s p (single a)) (λ s → Stage.winner s p) (quotes-right p)

------------------------------------------------------------------------
-- 4. The test

-- The original certificate, at every step of every lawful run.
certified : ∀ p r → World.Lawful (Flat p) r → ∀ n →
  Step (World.at (Flat p) r n) (fresh (r n)) (World.at (Flat p) r (suc n))
certified p r _ n = step (World.at (Flat p) r n) (fresh (r n))

-- Law 0 holds, and at every positive stage of every lawful run small
-- products and sums are absent and every loop in a small type is trivial.
record StillFlat (p : Policy) : Set₁ where
  open World (Flat p)
  after-step : Run → Nat → Nat
  after-step r n = height (at r (suc n))
  field
    appears : Law0 (Flat p)
    no-products : ∀ r → Lawful r → ∀ n → ¬ T.Products (after-step r n)
    no-sums : ∀ r → Lawful r → ∀ n → ¬ T.Sums (after-step r n)
    no-loops : ∀ r → Lawful r → ∀ n (A : T.Code (after-step r n))
      (u : T.El A) (e : u ≡ u) → e ≡ refl

still-flat : ∀ p → StillFlat p
still-flat p = record
  { appears = Laboratories.satisfied p
  ; no-products = λ r ok n → Step.no-pi (certified p r ok n)
  ; no-sums = λ r ok n → Step.no-sigma (certified p r ok n)
  ; no-loops = λ r ok n → Step.fixed (certified p r ok n) }

-- In particular Law 0 cannot be what brings general products about.
Forces : Policy → Set₁
Forces p = Law0 (Flat p) → ∀ r → World.Lawful (Flat p) r →
  Σ Nat λ n → T.Products (height (World.at (Flat p) r (suc n)))

not-forced : ∀ p → Forces p → ⊥
not-forced p force with force (Laboratories.satisfied p) run (Laboratories.lawful p _)
  where
  run : Nat → Seal
  run = Laboratories.seals p (λ _ → false)
... | n , c = Step.no-pi (certified p _ (Laboratories.lawful p (λ _ → false)) n) c

-- Hiding does not depend on the two chosen sights. No viewer with a
-- fixed memory, even reading the whole record, can keep apart all
-- histories that have different lawful futures.
any-viewer : ∀ k (save : Word → Fin k) → ¬ B.Faithful k save
any-viewer = B.no-fixed

-- Private codes. If each viewer reports in its own code, the binding
-- comparisons hold after translation, in any world whatsoever.
module PrivateCodes {W : World} (S : Setting W)
                    (key : Setting.Viewer S → Iso Bool Bool) where
  open World W
  open Setting S
  open Iso

  translate : Viewer → Viewer → Bool → Bool
  translate v w x = to (key w) (from (key v) x)

  still-binds : ∀ {r c n m} v w → Binds r c n m → ∀ a → Legal (at r m) a →
    to (key w) (quotes c a) ≡ translate v w (to (key v) (writes (r n)))
  still-binds {r} {n = n} v w b a ok = trans (cong (to (key w)) (b a ok))
    (cong (to (key w)) (sym (from-to (key v) (writes (r n)))))

-- One shared event fixes the translation. It need not be given.
calibrated : (f g : Iso Bool Bool) (x : Bool) → Iso.to f x ≡ Iso.to g x →
             ∀ y → Iso.to f y ≡ Iso.to g y
calibrated f g x e y with match x y
  where
  match : ∀ x y → (x ≡ y) ⊎ (y ≡ flip x)
  match false false = inl refl
  match false true = inr refl
  match true false = inr refl
  match true true = inl refl
... | inl refl = e
... | inr refl = trans (turned f x) (trans (cong flip e) (sym (turned g x)))
  where
  other-value : ∀ a b → ¬ (a ≡ b) → a ≡ flip b
  other-value false false ne = ⊥-elim (ne refl)
  other-value false true _ = refl
  other-value true false _ = refl
  other-value true true ne = ⊥-elim (ne refl)
  turned : ∀ (h : Iso Bool Bool) x → Iso.to h (flip x) ≡ flip (Iso.to h x)
  turned h x = other-value _ _ λ q → flip-apart x
    (trans (sym (Iso.from-to h (flip x))) (trans (cong (Iso.from h) q) (Iso.from-to h x)))

------------------------------------------------------------------------
-- 5. Three stronger demands that the flat history does NOT meet. None
-- is part of the wording of Law 0.

-- (a) A common deadline for rechecking old events.
Deadline : {W : World} → Setting W → Set
Deadline {W} S = Σ Nat λ d → ∀ r → Lawful r → ∀ n N → n < N →
  Σ Nat λ j → Σ Claim' λ c → (j ≤ d) × Binds r c n (j + N)
  where
  open World W
  open Setting S renaming (Claim to Claim')

private
  -- Only event 0 is true, so a quotation of it is recognizable.
  first-only : Bits
  first-only zero = true
  first-only (suc _) = false

  later : ∀ j m → Σ Nat λ i → (j + suc m ≡ suc i) × (m ≤ i)
  later zero m = m , refl , ≤-refl
  later (suc j) m with later j m
  ... | i , e , q = suc i , cong suc e , ≤-trans q up

  tip-off : ∀ i → 1 ≤ i → first-only i ≡ false
  tip-off (suc _) _ = refl

no-deadline : ∀ p → ¬ Deadline (Laboratories.setting p)
no-deadline p (d , meets) with D.Gaps.arbitrary-gap first-only d
... | m , le , gap with meets (Laboratories.seals p first-only)
                              (Laboratories.lawful p first-only) 0 (suc m) (s≤s z≤n)
...   | j , c , soon , binds = wrong c binds
  where
  open Laboratories p
  time : Nat
  time = j + suc m
  shows : ∀ c → Setting.quotes setting c (issue (path first-only time) (first-only time)) ≡ false →
          Setting.Binds setting (seals first-only) c 0 time → ⊥
  shows c off b = absurd (trans (sym off) (b (seals first-only time) (lawful first-only time)))
  dark-tip : ∀ t → (Σ Nat λ i → (t ≡ suc i) × (m ≤ i)) →
             head (log (path first-only t)) ≡ false
  dark-tip .(suc i) (i , refl , q) = trans (tip-is (path first-only i) (first-only i))
    (tip-off i (≤-trans (s≤s z≤n) (≤-trans le q)))
  dark-cell : ∀ i → pos first-only time ≡ suc i → first-only i ≡ false
  dark-cell zero e = ⊥-elim (gap j soon e)
  dark-cell (suc _) _ = refl
  wrong : ∀ c → Setting.Binds setting (seals first-only) c 0 time → ⊥
  wrong last = shows last (dark-tip time (later j m))
  wrong old = shows old (silent first-only time dark-cell)

-- (b) One of a viewer's own small types stores its four operations on
-- a one-bit answer, with application (no call back to the rule book).
Internal : Nat → Set
Internal n = Σ (T.Code n) T.FunctionCode

no-internal : ∀ n → ¬ Internal n
no-internal n (A , c) = T.no-functions A c

-- (c) Something noticeable happens on every history, for a reader who
-- sees only the lamp of FlatIndependence.
Noticed : Policy → Set
Noticed p = ∀ r → World.Lawful (Flat p) r → Σ Nat λ n → flash (r n) ≡ true

not-noticed : ∀ p → ¬ Noticed p
not-noticed p sees with sees (Laboratories.seals p nothing) (Laboratories.lawful p nothing)
  where
  nothing : Bits
  nothing _ = false
... | n , e = absurd (trans (sym (off (issue (path (λ _ → false) n) false) refl)) e)
  where
  off : ∀ a → fresh a ≡ false → flash a ≡ false
  off (seal _ false _) _ = refl
  off (seal _ true _) q = q
