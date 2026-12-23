{-# OPTIONS --safe --without-K #-}

-- Does the strengthened Law 0 give every viewpoint the right to replay a
-- completed batch of calls on a later input? Paper 2 uses that right as
-- a premise.
--
-- Answer: no. The right has three parts.
--   Room.     Law 0 supplies it: everyone comes to hold a type with a
--             correct code for each batch.
--   Delivery. Law 0 does not supply it. In one and the same world, with
--             the same histories, everyone learns every event if the
--             laboratories alternate, and neither does if each takes
--             four turns in a row. Law 0 holds both times.
--   Memory.   Law 0 is silent. The definitions below grant it in full.
-- If every event reaches every viewer, the right follows. Without that,
-- the calls whose replay is guaranteed are exactly the commuting ones.
-- LawZeroReplay.md gives the reading and the limits.
module Wall1.LawZeroReplay where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; Iso)
open import Wall1.LawZero
open import Wall1.LawZeroStrong
open import Wall1.FlatHistory
  using (State; log; cursor; root; push; Seal; issue; fresh; head; size; height
        ; path; depth; seal; reachable; backed; written; Suffix)
import Wall1.FlatMachine as M
import Wall1.FlatRecurrence as A
import Wall1.FlatResidual as L

private
  absurd : ¬ (false ≡ true)
  absurd ()

  up : ∀ {n} → n ≤ suc n
  up {zero} = z≤n
  up {suc n} = s≤s up

  left-part : ∀ m n → m ≤ m + n
  left-part zero n = z≤n
  left-part (suc m) n = s≤s (left-part m n)

  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +-zero : ∀ n → n + 0 ≡ n
  +-zero zero = refl
  +-zero (suc n) = cong suc (+-zero n)

  right-part : ∀ m n → n ≤ m + n
  right-part zero n = ≤-refl
  right-part (suc m) n = ≤-trans (right-part m n) up

------------------------------------------------------------------------
-- 1. Batches of calls

-- Each event is one of two calls. The earlier call acts first.
module Calls {Site : Set} (A B : Site → Site) where
  call : Bool → Site → Site
  call false = A
  call true = B

  -- The k calls that start with event n.
  batch : (Nat → Bool) → Nat → Nat → Site → Site
  batch f n zero x = x
  batch f n (suc k) x = batch f (suc n) k (call (f n) x)

  power : (Site → Site) → Nat → Site → Site
  power F zero x = x
  power F (suc n) x = power F n (F x)

-- The public summary: how often each call occurs in the batch.
add : Bool → Nat × Nat → Nat × Nat
add false (a , b) = suc a , b
add true (a , b) = a , suc b

tally : (Nat → Bool) → Nat → Nat → Nat × Nat
tally f n zero = 0 , 0
tally f n (suc k) = add (f n) (tally f (suc n) k)

module _ {Site : Set} (A B : Site → Site) (law : ∀ x → A (B x) ≡ B (A x)) where
  open Calls A B

  -- If the two calls commute, the summary already fixes the effect.
  summary-suffices : ∀ f g n m k → tally f n k ≡ tally g m k →
                     ∀ x → batch f n k x ≡ batch g m k x
  summary-suffices f g n m k e x =
    trans (sorted f n k x) (trans (cong (λ t → normal t x) e) (sym (sorted g m k x)))
    where
    normal : Nat × Nat → Site → Site
    normal (a , b) x = power B b (power A a x)
    slide : ∀ a x → power A a (B x) ≡ B (power A a x)
    slide zero x = refl
    slide (suc a) x = trans (cong (power A a) (law x)) (slide a (A x))
    sorted : ∀ f n k x → batch f n k x ≡ normal (tally f n k) x
    sorted f n zero x = refl
    sorted f n (suc k) x with f n
    ... | false = sorted f (suc n) k (A x)
    ... | true with tally f (suc n) k | sorted f (suc n) k (B x)
    ...   | (a , b) | e = trans e (cong (power B b) (slide a x))

------------------------------------------------------------------------
-- 2. What a viewer can work out, and the right to replay

module _ {W : World} (S : Setting W) where
  open World W
  open Setting S hiding (Sight; Claim)

  bits : Run → Nat → Bool
  bits r n = writes (r n)

  -- Two histories that v cannot tell apart up to time M, with perfect
  -- memory of every sight, of whose turn it ever was, and of every act
  -- of its own, including all it had to quote.
  record Alike (v : Viewer) (r q : Run) (M : Nat) : Set where
    field
      looks : ∀ i → i ≤ M → sees v (at r i) ≡ sees v (at q i)
      turns : ∀ i → i ≤ M → turn (at r i) ≡ turn (at q i)
      acts : ∀ i → i ≤ M → turn (at r i) ≡ v → r i ≡ q i

  earlier : ∀ {v r q M N} → M ≤ N → Alike v r q N → Alike v r q M
  earlier le a = record
    { looks = λ i l → looks i (≤-trans l le) ; turns = λ i l → turns i (≤-trans l le)
    ; acts = λ i l → acts i (≤-trans l le) }
    where open Alike a

  -- At some time after the batch, v can answer for every later input,
  -- given the public summary: all histories that fit what v knows give
  -- the same effect. Any procedure that replays correctly needs this.
  Replays : Viewer → {Site : Set} → (A B : Site → Site) → Set
  Replays v {Site} A B = ∀ r → Lawful r → ∀ n k → Σ Nat λ M → (n + k ≤ M) ×
    (∀ q → Lawful q → Alike v r q M → tally (bits q) n k ≡ tally (bits r) n k →
     ∀ x → batch (bits q) n k x ≡ batch (bits r) n k x)
    where open Calls A B

  -- The same without being told the summary.
  Replays-alone : Viewer → {Site : Set} → (A B : Site → Site) → Set
  Replays-alone v {Site} A B = ∀ r → Lawful r → ∀ n k → Σ Nat λ M → (n + k ≤ M) ×
    (∀ q → Lawful q → Alike v r q M → ∀ x → batch (bits q) n k x ≡ batch (bits r) n k x)
    where open Calls A B

  -- Every event becomes known to v.
  Informed : Viewer → Set
  Informed v = ∀ r → Lawful r → ∀ n → Σ Nat λ M → (n < M) ×
    (∀ q → Lawful q → Alike v r q M → bits q n ≡ bits r n)

  -- Commuting calls need nothing from the world but the summary.
  commuting-free : ∀ v {Site} (A B : Site → Site) → (∀ x → A (B x) ≡ B (A x)) → Replays v A B
  commuting-free v A B law r _ n k = n + k , ≤-refl ,
    λ q _ _ e → summary-suffices A B law (bits q) (bits r) n n k e

  -- For general calls, being informed is exactly what is needed.
  informed-replays : ∀ v → Informed v → ∀ {Site} (A B : Site → Site) → Replays-alone v A B
  informed-replays v knows A B r ok n zero = n + 0 , ≤-refl , λ _ _ _ _ → refl
  informed-replays v knows A B r ok n (suc k)
    with knows r ok n | informed-replays v knows A B r ok (suc n) k
  ... | M , _ , one | N , le , rest = M + N ,
    ≤-trans (subst (λ i → i ≤ N) (sym (+-suc n k)) le) (right-part M N) ,
    λ q okq a x → trans
      (cong (λ b → batch (bits q) (suc n) k (call b x)) (one q okq (earlier (left-part M N) a)))
      (rest q okq (earlier (right-part M N) a) _)
    where open Calls A B

  replays-informed : ∀ v → (∀ (A B : Bool → Bool) → Replays-alone v A B) → Informed v
  replays-informed v all r ok n with all (λ _ → false) (λ _ → true) r ok n 1
  ... | M , le , same = M , subst (λ i → i ≤ M) (trans (+-suc n 0) (cong suc (+-zero n))) le ,
    λ q okq a → trans (sym (echo (bits q n))) (trans (same q okq a false) (echo (bits r n)))
    where
    open Calls {Bool} (λ _ → false) (λ _ → true)
    echo : ∀ b → call b false ≡ b
    echo false = refl
    echo true = refl

  told : ∀ v {Site} (A B : Site → Site) → Replays-alone v A B → Replays v A B
  told v A B can r ok n k with can r ok n k
  ... | M , le , same = M , le , λ q okq a _ → same q okq a

  -- The missing clause. Law 0 says that no event is ever finally beyond
  -- checking. Here that holds for each viewer in turn: every event was
  -- its own act, or it must quote that event at an appointed later time.
  Reaches-all : Set
  Reaches-all = ∀ v n → Σ Nat λ m → Σ (Setting.Claim S) λ c → (n < m) × (∀ r → Lawful r →
    (turn (at r n) ≡ v) ⊎ ((turn (at r m) ≡ v) × Binds r c n m))

  reached-informed : Reaches-all → ∀ v → Informed v
  reached-informed reach v r ok n with reach v n
  ... | m , c , lt , how = m , lt , λ q okq a → learn q okq a (how r ok) (how q okq)
    where
    learn : ∀ q → Lawful q → Alike v r q m →
      (turn (at r n) ≡ v) ⊎ ((turn (at r m) ≡ v) × Binds r c n m) →
      (turn (at q n) ≡ v) ⊎ ((turn (at q m) ≡ v) × Binds q c n m) → bits q n ≡ bits r n
    learn q okq a (inl mine) _ = sym (cong writes (Alike.acts a n (≤-trans up lt) mine))
    learn q okq a (inr _) (inl his) = sym (cong writes (Alike.acts a n (≤-trans up lt)
      (trans (Alike.turns a n (≤-trans up lt)) his)))
    learn q okq a (inr (t , b)) (inr (_ , b')) = trans (sym (b' (q m) (okq m)))
      (trans (cong (quotes c) (sym (Alike.acts a m ≤-refl t))) (b (r m) (ok m)))

------------------------------------------------------------------------
-- 3. Room: what Law 0 does supply

module Room {W : World} (law : Law0⁺ W) where
  open World W
  private S = Law0.setting (Law0⁺.law law)
  open Setting S hiding (Sight; Claim)
  open Holdings (Law0⁺.holdings law) hiding (room) renaming (size to extent)
  open Consequences (Law0⁺.holdings law) (Law0⁺.living law)

  -- Once anyone holds the sites, everyone else later holds, arbitrarily
  -- late, a type with a code for EVERY map of sites, usable on any later
  -- site without outside help.
  room : ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ {n} (site : Item (at r n)) → ∀ N →
    Σ Nat λ m → (N ≤ m) × Σ (Held (at r m) w) λ C → Stores (Of site) (λ _ → Of site) (El C)
  room r ok v w ne site N with grows r ok (many (extent (snd site)) (λ _ → extent (snd site))) v w ne N
  ... | m , le , C , big = m , le , C , Fam.products (finite C) big
    where module Fam = Family (finite (snd site)) (λ _ → Of site) (λ _ → extent (snd site))
                              (λ _ → finite (snd site)) (λ _ → point (snd site))

  -- With delivery added, the full right follows. The code fits what w
  -- holds, and it is right on every history that w cannot rule out.
  replay-right : Reaches-all S → ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) →
    ∀ {s} (site : Item (at r s)) (A B : Of site → Of site) → ∀ n k →
    Σ Nat λ m → (n + k ≤ m) × Σ (Held (at r m) w) λ C → Σ (El C) λ code →
      Σ (El C → Of site → Of site) λ play → ∀ q → Lawful q → Alike S w r q m →
        ∀ x → play code x ≡ Calls.batch A B (bits S q) n k x
  replay-right reach r ok v w ne {s} site A B n k
    with informed-replays S w (reached-informed S reach w) A B r ok n k
  ... | M , le , same with room r ok v w ne {s} site M
  ...   | m , le' , C , holds = m , ≤-trans le le' , C , close (batch (bits S r) n k) , apply ,
    λ q okq a x → trans (beta (batch (bits S r) n k) x) (sym (same q okq (earlier S le' a) x))
    where
    open Calls A B
    open Stores holds

------------------------------------------------------------------------
-- 4. The same world under any order of turns

private
  tip-is : ∀ s x → head (log (push s x)) ≡ x
  tip-is s x rewrite written s x = refl

  look-own : ∀ l x y → look l l x y ≡ shown x y
  look-own left _ _ = refl
  look-own right _ _ = refl

  look-off : ∀ v w x y x' y' → ¬ (w ≡ v) → look v w x y ≡ look v w x' y'
  look-off left left _ _ _ _ ne = ⊥-elim (ne refl)
  look-off left right _ _ _ _ _ = refl
  look-off right left _ _ _ _ _ = refl
  look-off right right _ _ _ _ ne = ⊥-elim (ne refl)

  shown-tip : ∀ {x y u v} → shown x y ≡ shown u v → x ≡ u
  shown-tip refl = refl

  apart : ∀ v → ¬ (swap v ≡ v)
  apart left ()
  apart right ()

  other-one : ∀ v w → ¬ (v ≡ w) → swap v ≡ w
  other-one left left ne = ⊥-elim (ne refl)
  other-one left right _ = refl
  other-one right left _ = refl
  other-one right right ne = ⊥-elim (ne refl)

  lab? : ∀ (v w : Lab) → (v ≡ w) ⊎ (¬ (v ≡ w))
  lab? left left = inl refl
  lab? left right = inr λ ()
  lab? right left = inr λ ()
  lab? right right = inl refl

  Bits = Nat → Bool

  pos : Bits → Nat → Nat
  pos f = A.Stream.pos f

  -- The audit position depends on the time only.
  position : ∀ f g m → pos f m ≡ pos g m
  position f g m = trans (sym (cong rank (reachable f m)))
    (trans (L.sync {h = log (path f m)} {k = log (path g m)}
                   (trans (depth f m) (sym (depth g m)))) (cong rank (reachable g m)))
    where
    rank : State → Nat
    rank s = size (cursor s)

  reads : ∀ f m j → pos f m ≡ suc j → head (cursor (path f m)) ≡ f j
  reads f m j e = trans (sym (M.address rooted))
    (trans (cong (M.cell (log (path f m))) e)
           (A.Stream.record-at f m j (subst (λ k → k ≤ m) e bound)))
    where
    rooted : Suffix (cursor (path f m)) (log (path f m))
    rooted = subst (λ t → Suffix (cursor t) (log t)) (reachable f m) (backed (log (path f m)))
    bound : pos f m ≤ m
    bound = subst (λ k → pos f m ≤ k) (depth f m) (M.shorter rooted)

  empty : ∀ c → size c ≡ 0 → head c ≡ false
  empty [] _ = refl
  empty (_ ∷ _) ()

  -- Two streams show the same audit cell if they agree at its position.
  same-cell : ∀ f g m → (∀ j → pos f m ≡ suc j → f j ≡ g j) →
              head (cursor (path f m)) ≡ head (cursor (path g m))
  same-cell f g m h = go (pos f m) refl
    where
    go : ∀ k → pos f m ≡ k → head (cursor (path f m)) ≡ head (cursor (path g m))
    go zero e = trans (empty (cursor (path f m)) e)
      (sym (empty (cursor (path g m)) (trans (position g f m) e)))
    go (suc j) e = trans (reads f m j e)
      (trans (h j e) (sym (reads g m j (trans (position g f m) e))))

  G = Grown.setting

open World Growing using (Run; Lawful; at)

-- σ says whose turn it is at each time. All that is asked of it is that
-- each laboratory hands over to the other again and again.
module Rota (σ : Nat → Lab)
            (hand : ∀ v w → ¬ (v ≡ w) → ∀ N → Σ Nat λ n → (N ≤ n) × (σ n ≡ v) × (σ (suc n) ≡ w)) where

  -- Everything but the order of turns is as in LawZeroStrong. On its
  -- turn a laboratory sees the last entry and the audited one.
  setting : Setting Growing
  setting = record
    { Viewer = Lab ; Sight = Sight ; Claim = Claim
    ; one = left ; other = right ; plural = λ ()
    ; capacity = Setting.capacity G ; code = Setting.code G
    ; decode = Setting.decode G ; exact = Setting.exact G
    ; turn = λ s → σ (height s)
    ; sees = λ v s → look v (σ (height s)) (head (log s)) (head (cursor s))
    ; quotes = Setting.quotes G }
  open Setting setting using (turn; sees)

  when : ∀ v N → Σ Nat λ n → (N ≤ n) × (σ n ≡ v)
  when v N with hand v (swap v) (λ e → apart v (sym e)) N
  ... | n , le , e , _ = n , le , e

  turn-at : ∀ r n → turn (at r n) ≡ σ n
  turn-at r n = cong σ (Grown.clock r n)

  sight : ∀ r v m → sees v (at r m) ≡
    look v (σ m) (head (log (path (Grown.bits r) m))) (head (cursor (path (Grown.bits r) m)))
  sight r v m rewrite Grown.along r m | depth (Grown.bits r) m = refl

  own-sight : ∀ r m → sees (σ m) (at r m) ≡
    shown (head (log (path (Grown.bits r) m))) (head (cursor (path (Grown.bits r) m)))
  own-sight r m = trans (sight r (σ m) m) (look-own (σ m) _ _)

  private
    zeros ones : Bits
    zeros _ = false
    ones _ = true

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

    clear : ∀ b j → ¬ (j ≡ place b) → false ≡ mark b j
    clear false zero ne = ⊥-elim (ne refl)
    clear false (suc _) _ = refl
    clear true zero _ = refl
    clear true (suc zero) ne = ⊥-elim (ne refl)
    clear true (suc (suc _)) _ = refl

    quiet : ∀ b j → false ≡ mark b (suc (suc j))
    quiet false _ = refl
    quiet true _ = refl

    choose : ∀ k → Σ Bool λ b → ¬ (k ≡ suc (place b))
    choose zero = false , λ ()
    choose (suc zero) = true , λ ()
    choose (suc (suc _)) = false , λ ()

  viewpoints : FiniteViewpoints setting
  viewpoints = record { sighted = sighted ; hidden = hidden ; undivided = undivided }
    where
    sighted : ∀ v N → Σ Run λ r → Σ Run λ q → Lawful r × Lawful q ×
      Σ Nat λ m → (N ≤ m) × ¬ (sees v (at r m) ≡ sees v (at q m))
    sighted v N with when v (suc N)
    ... | suc m , s≤s le , refl = Grown.seals zeros , Grown.seals ones ,
      Grown.lawful zeros , Grown.lawful ones , suc m , ≤-trans le up , λ e → absurd
        (trans (sym (tip-is (path zeros m) false))
          (trans (shown-tip (trans (sym (own-sight (Grown.seals zeros) (suc m)))
                              (trans e (own-sight (Grown.seals ones) (suc m)))))
                 (tip-is (path ones m) true)))

    hidden : ∀ v N → Σ Run λ r → Σ Run λ q → Lawful r × Lawful q ×
      Σ Nat λ m → (N ≤ m) × (turn (at r m) ≡ v) × (turn (at q m) ≡ v) ×
        (sees v (at r m) ≡ sees v (at q m)) ×
        (∀ j → m ≤ j → fresh (r j) ≡ fresh (q j)) ×
        Σ Nat λ k → (m ≤ k) × (∀ a → World.Legal Growing (at r k) a →
                                  ¬ World.Legal Growing (at q k) a)
    hidden v N with when v (suc (suc (suc N)))
    ... | m@(suc (suc (suc n))) , s≤s (s≤s (s≤s le)) , refl with choose (pos zeros m)
    ...   | b , unseen with A.Stream.visits zeros m (place b) (early b)
      where
      early : ∀ b → place b < suc (suc (suc n))
      early false = s≤s z≤n
      early true = s≤s (s≤s z≤n)
    ...     | k , late , e =
      Grown.seals zeros , Grown.seals f , Grown.lawful zeros , Grown.lawful f ,
      m , ≤-trans le (≤-trans up (≤-trans up up)) ,
      turn-at (Grown.seals zeros) m , turn-at (Grown.seals f) m , alike ,
      (λ { (suc (suc j)) _ → quiet b j ; (suc zero) (s≤s ()) }) , k , late , clash
      where
      f : Bits
      f = mark b
      tips : head (log (path zeros m)) ≡ head (log (path f m))
      tips = trans (tip-is (path zeros (suc (suc n))) false)
        (trans (quiet b n) (sym (tip-is (path f (suc (suc n))) (f (suc (suc n))))))
      cells : head (cursor (path zeros m)) ≡ head (cursor (path f m))
      cells = same-cell zeros f m λ j q → clear b j λ { refl → unseen q }
      alike : sees (σ m) (at (Grown.seals zeros) m) ≡ sees (σ m) (at (Grown.seals f) m)
      alike = trans (own-sight (Grown.seals zeros) m)
        (trans (trans (cong (λ x → shown x _) tips) (cong (shown _) cells))
               (sym (own-sight (Grown.seals f) m)))
      clash : ∀ a → World.Legal Growing (at (Grown.seals zeros) k) a →
                  ¬ World.Legal Growing (at (Grown.seals f) k) a
      clash a x y = absurd (trans (sym (Grown.again (Grown.seals zeros) (place b) k e a x))
        (trans (Grown.again (Grown.seals f) (place b) k (trans (position f zeros k) e) a y)
               (marked b)))

    undivided : ∀ r q → Lawful r → Lawful q →
      (∀ v n → sees v (at r n) ≡ sees v (at q n)) → ∀ n → at r n ≡ at q n
    undivided r q _ _ same zero = refl
    undivided r q x y same (suc n) =
      trans (cong (λ s → push s (fresh (r n))) (undivided r q x y same n)) (cong (push (at q n)) bit)
      where
      bit : fresh (r n) ≡ fresh (q n)
      bit = trans (sym (tip-is (path (Grown.bits r) n) (fresh (r n))))
        (trans (shown-tip (trans (sym (own-sight r (suc n)))
                            (trans (same (σ (suc n)) (suc n)) (own-sight q (suc n)))))
               (tip-is (path (Grown.bits q) n) (fresh (q n))))

  law0 : Law0 Growing
  law0 = record
    { setting = setting ; viewpoints = viewpoints
    ; measures = record
      { among = λ r _ v w ne N → comes r {v} {w} {N} (hand v w ne N)
      ; standing = LivingMeasures.standing Grown.measures
      ; fallible = LivingMeasures.fallible Grown.measures }
    ; choices = record
      { tie = OpenChoices.tie Grown.choices ; settled = OpenChoices.settled Grown.choices
      ; everyone = λ r _ v N → again r {v} {N} (when v N) } }
    where
    comes : ∀ r {v w N} → (Σ Nat λ n → (N ≤ n) × (σ n ≡ v) × (σ (suc n) ≡ w)) →
      Σ Nat λ n → Σ Nat λ m → Σ Claim λ c → (N ≤ n) × (n < m) ×
        (turn (at r n) ≡ v) × (turn (at r m) ≡ w) ×
        (∀ q → Lawful q → (∀ i → i < n → q i ≡ r i) → Setting.Binds setting q c n m)
    comes r (n , le , e , e') = n , suc n , last , le , ≤-refl ,
      trans (turn-at r n) e , trans (turn-at r (suc n)) e' , λ q _ _ → Grown.at-once q n
    again : ∀ r {v N} → (Σ Nat λ n → (N ≤ n) × (σ n ≡ v)) →
      Σ Nat λ n → (N ≤ n) × (turn (at r n) ≡ v)
    again r (n , le , e) = n , le , trans (turn-at r n) e

  -- The held types are those of LawZeroStrong, with the same owners.
  holdings : Holdings setting
  holdings = record
    { Held = Holdings.Held shares
    ; El = λ {s} {v} → Holdings.El shares {s} {v}
    ; size = λ {s} {v} → Holdings.size shares {s} {v}
    ; finite = λ {s} {v} → Holdings.finite shares {s} {v}
    ; point = λ {s} {v} → Holdings.point shares {s} {v}
    ; room = Holdings.room shares }

  strong : Law0⁺ Growing
  strong = record { law = law0 ; holdings = holdings
    ; living = record { equipped = Living.equipped alive ; measured = Living.measured alive } }

------------------------------------------------------------------------
-- 5. Taking alternate turns: everyone learns every event

alternating : Law0⁺ Growing
alternating = consistent

reaches : Reaches-all G
reaches v n with lab? (lab n) v
... | inl mine = suc n , last , ≤-refl , λ r _ → inl (trans (cong lab (Grown.clock r n)) mine)
... | inr not = suc n , last , ≤-refl , λ r _ → inr
  (trans (cong lab (Grown.clock r (suc n))) (other-one (lab n) v not) , Grown.at-once r n)

everyone-replays : ∀ v {Site} (A B : Site → Site) → Replays G v A B
everyone-replays v A B = told G v A B
  (informed-replays G v (reached-informed G reaches v) A B)

private
  off-turn : ∀ v m → ¬ (lab m ≡ v) → ∀ r q →
             Setting.sees G v (at r m) ≡ Setting.sees G v (at q m)
  off-turn v m not r q = trans (timed r) (trans (look-off v (lab m) _ _ _ _ not) (sym (timed q)))
    where
    timed : ∀ r → Setting.sees G v (at r m) ≡
      look v (lab m) (head (log (at r m))) (head (cursor (at r m)))
    timed r = cong (λ h → look v (lab h) (head (log (at r m))) (head (cursor (at r m))))
                   (Grown.clock r m)

-- Memory is a separate matter. Again and again a laboratory sees
-- nothing at all, so at that moment its sight tells it no past event.
glance : ∀ v N → Σ Nat λ m → (N ≤ m) ×
  (∀ r q → Setting.sees G v (at r m) ≡ Setting.sees G v (at q m))
glance v N with lab? (lab N) v
... | inr not = N , ≤-refl , off-turn v N not
... | inl mine = suc N , up , off-turn v (suc N) λ e → apart v (trans (cong swap (sym mine)) e)

------------------------------------------------------------------------
-- 6. Taking four turns in a row: neither does

-- Times 1 to 4 belong to the left laboratory, 5 to 8 to the right one,
-- and so on.
four : Nat → Lab
four 0 = right
four 1 = left
four 2 = left
four 3 = left
four 4 = left
four 5 = right
four 6 = right
four 7 = right
four (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = four n

eight : Nat → Nat
eight zero = zero
eight (suc q) = 8 + eight q

private
  over : ∀ q c → four (eight q + c) ≡ four c
  over zero c = refl
  over (suc q) c = over q c

  far : ∀ N c → N ≤ eight N + c
  far zero c = z≤n
  far (suc N) c = s≤s (≤-trans (far N c) (right-part 7 _))

  next : ∀ q c → suc (eight q + c) ≡ eight q + suc c
  next q c = sym (+-suc (eight q) c)

  hand-four : ∀ v w → ¬ (v ≡ w) → ∀ N →
    Σ Nat λ n → (N ≤ n) × (four n ≡ v) × (four (suc n) ≡ w)
  hand-four left left ne = ⊥-elim (ne refl)
  hand-four right right ne = ⊥-elim (ne refl)
  hand-four left right _ N =
    eight N + 4 , far N 4 , over N 4 , trans (cong four (next N 4)) (over N 5)
  hand-four right left _ N =
    eight N + 0 , far N 0 , over N 0 , trans (cong four (next N 0)) (over N 1)

module Long = Rota four hand-four

-- Two consecutive calls in each run of four, made by v.
pair : Lab → Nat → Nat
pair left j = eight j + 1
pair right j = eight j + 5

private
  rem : Nat → Nat
  rem (suc (suc (suc (suc (suc (suc (suc (suc n)))))))) = rem n
  rem n = n

  rem-over : ∀ q c → rem (eight q + c) ≡ rem c
  rem-over zero c = refl
  rem-over (suc q) c = rem-over q c

  shift : ∀ a b → a + (8 + b) ≡ 8 + (a + b)
  shift zero b = refl
  shift (suc a) b = cong suc (shift a b)

  twice : ∀ q → suc (eight q + 6) + suc (eight q + 6) ≡ eight (suc (q + q)) + 6
  twice zero = refl
  twice (suc q) = trans (cong (8 +_) (shift (suc (eight q + 6)) (suc (eight q + 6))))
    (trans (cong (16 +_) (twice q)) (cong (λ n → 8 + (eight (suc n) + 6)) (sym (+-suc q q))))

  -- Time and audit position add up to 6, up to multiples of 8. A sweep
  -- starts at time 2^k - 1 at the newest entry and steps back by one.
  phase : ∀ f m → Σ Nat λ q → (3 + m) + pos f (3 + m) ≡ eight q + 6
  phase f zero = 0 , refl
  phase f (suc m) = go (pos f (3 + m)) refl (phase f m)
    where
    go : ∀ k → pos f (3 + m) ≡ k → (Σ Nat λ q → (3 + m) + pos f (3 + m) ≡ eight q + 6) →
         Σ Nat λ q → (4 + m) + pos f (4 + m) ≡ eight q + 6
    go (suc k) p (q , e) = q ,
      trans (cong ((4 + m) +_) (A.Stream.advance-one f (3 + m) k p))
        (trans (sym (+-suc (3 + m) k)) (trans (cong ((3 + m) +_) (sym p)) e))
    go zero p (q , e) = suc (q + q) ,
      trans (cong ((4 + m) +_) (A.Stream.restart f (3 + m) p))
        (trans (cong (λ n → suc n + suc n) here) (twice q))
      where
      here : 3 + m ≡ eight q + 6
      here = trans (sym (+-zero (3 + m))) (trans (cong ((3 + m) +_) (sym p)) e)

  -- Which times audit the entries of a pair.
  at-two : ∀ h → rem (h + 2) ≡ 6 → four h ≡ left
  at-two 4 refl = refl
  at-two (suc (suc (suc (suc (suc (suc (suc (suc h)))))))) e = at-two h e
  at-three : ∀ h → rem (h + 3) ≡ 6 → four h ≡ left
  at-three 3 refl = refl
  at-three (suc (suc (suc (suc (suc (suc (suc (suc h)))))))) e = at-three h e
  at-six : ∀ h → rem (h + 6) ≡ 6 → four h ≡ right
  at-six 0 refl = refl
  at-six (suc (suc (suc (suc (suc (suc (suc (suc h)))))))) e = at-six h e
  at-seven : ∀ h → rem (h + 7) ≡ 6 → four h ≡ right
  at-seven 7 refl = refl
  at-seven (suc (suc (suc (suc (suc (suc (suc (suc h)))))))) e = at-seven h e

  lift : ∀ h j c → rem (h + (eight j + c)) ≡ rem (h + c)
  lift h zero c = refl
  lift h (suc j) c = trans (cong rem (shift h (eight j + c))) (lift h j c)

  audited-at : ∀ f h e → pos f h ≡ suc e → 1 ≤ e → rem (h + suc e) ≡ 6
  audited-at f 0 e () _
  audited-at f 1 .0 refl ()
  audited-at f 2 e () _
  audited-at f (suc (suc (suc m))) e p _ with phase f m
  ... | q , s = trans (cong (λ k → rem ((3 + m) + k)) (sym p)) (trans (cong rem s) (rem-over q 6))

  One : Lab → Nat → Nat → Set
  One v j e = (e ≡ pair v j) ⊎ (e ≡ suc (pair v j))

  late : ∀ v j → 1 ≤ pair v j
  late left j = right-part (eight j) 1
  late right j = ≤-trans (s≤s z≤n) (right-part (eight j) 5)

  -- Whoever makes, sees or quotes an entry of the pair is v.
  makes : ∀ v j e → One v j e → four e ≡ v
  makes left j _ (inl refl) = over j 1
  makes left j _ (inr refl) = trans (cong four (next j 1)) (over j 2)
  makes right j _ (inl refl) = over j 5
  makes right j _ (inr refl) = trans (cong four (next j 5)) (over j 6)

  follows : ∀ v j e → One v j e → four (suc e) ≡ v
  follows left j _ (inl refl) = trans (cong four (next j 1)) (over j 2)
  follows left j _ (inr refl) =
    trans (cong four (trans (cong suc (next j 1)) (next j 2))) (over j 3)
  follows right j _ (inl refl) = trans (cong four (next j 5)) (over j 6)
  follows right j _ (inr refl) =
    trans (cong four (trans (cong suc (next j 5)) (next j 6))) (over j 7)

  audits : ∀ f v j e → One v j e → ∀ h → pos f h ≡ suc e → four h ≡ v
  audits f v j e o h p = decide v o (audited-at f h e p (big o))
    where
    big : One v j e → 1 ≤ e
    big (inl refl) = late v j
    big (inr refl) = s≤s z≤n
    decide : ∀ v → One v j e → rem (h + suc e) ≡ 6 → four h ≡ v
    decide left (inl refl) s = at-two h (trans (sym (trans
      (cong (λ k → rem (h + k)) (next j 1)) (lift h j 2))) s)
    decide left (inr refl) s = at-three h (trans (sym (trans
      (cong (λ k → rem (h + k)) (trans (cong suc (next j 1)) (next j 2))) (lift h j 3))) s)
    decide right (inl refl) s = at-six h (trans (sym (trans
      (cong (λ k → rem (h + k)) (next j 5)) (lift h j 6))) s)
    decide right (inr refl) s = at-seven h (trans (sym (trans
      (cong (λ k → rem (h + k)) (trans (cong suc (next j 5)) (next j 6))) (lift h j 7))) s)

  -- Exchange events n and n+1.
  exchange : Nat → Bits → Bits
  exchange zero f zero = f 1
  exchange zero f (suc zero) = f 0
  exchange zero f (suc (suc i)) = f (suc (suc i))
  exchange (suc n) f zero = f zero
  exchange (suc n) f (suc i) = exchange n (λ k → f (suc k)) i

  first-is : ∀ n f → exchange n f n ≡ f (suc n)
  first-is zero f = refl
  first-is (suc n) f = first-is n _

  second-is : ∀ n f → exchange n f (suc n) ≡ f n
  second-is zero f = refl
  second-is (suc n) f = second-is n _

  elsewhere : ∀ n f e → ((e ≡ n) ⊎ (e ≡ suc n)) ⊎ (f e ≡ exchange n f e)
  elsewhere zero f zero = inl (inl refl)
  elsewhere zero f (suc zero) = inl (inr refl)
  elsewhere zero f (suc (suc e)) = inr refl
  elsewhere (suc n) f zero = inr refl
  elsewhere (suc n) f (suc e) with elsewhere n (λ k → f (suc k)) e
  ... | inl (inl p) = inl (inl (cong suc p))
  ... | inl (inr p) = inl (inr (cong suc p))
  ... | inr p = inr p

  -- Every lawful act is the seal the state asks for.
  canon : ∀ r → Lawful r → ∀ i → r i ≡ Grown.seals (Grown.bits r) i
  canon r ok i = trans (_×_.proj₁ (Repair.only (at r i) (r i) 1 (ok i)))
    (cong (λ s → issue s (fresh (r i))) (Grown.along r i))

  same-seal : ∀ s t {x y} → head (log s) ≡ head (log t) → head (cursor s) ≡ head (cursor t) →
              x ≡ y → issue s x ≡ issue t y
  same-seal s t {x} p q refl = trans (cong (λ u → seal u (head (cursor s)) x) p)
    (cong (λ u → seal (head (log t)) u x) q)

-- Exchange the two calls that v made. The other laboratory sees, does
-- and quotes exactly the same things for ever.
swapped : Lab → Nat → Run → Run
swapped v j r = Grown.seals (exchange (pair v j) (Grown.bits r))

unnoticed : ∀ v w → ¬ (v ≡ w) → ∀ r → Lawful r → ∀ j M →
            Alike Long.setting w r (swapped v j r) M
unnoticed v w ne r ok j M = record { looks = looks ; turns = turns ; acts = acts }
  where
  f g : Bits
  f = Grown.bits r
  g = exchange (pair v j) f
  q = swapped v j r
  tips : ∀ i → four i ≡ w → head (log (path f i)) ≡ head (log (path g i))
  tips zero _ = refl
  tips (suc n) t with elsewhere (pair v j) f n
  ... | inl o = ⊥-elim (ne (trans (sym (follows v j n o)) t))
  ... | inr e = trans (tip-is (path f n) (f n)) (trans e (sym (tip-is (path g n) (g n))))
  cells : ∀ i → four i ≡ w → head (cursor (path f i)) ≡ head (cursor (path g i))
  cells i t = same-cell f g i agree
    where
    agree : ∀ e → pos f i ≡ suc e → f e ≡ g e
    agree e p with elsewhere (pair v j) f e
    ... | inl o = ⊥-elim (ne (trans (sym (audits f v j e o i p)) t))
    ... | inr s = s
  looks : ∀ i → i ≤ M → Setting.sees Long.setting w (at r i) ≡ Setting.sees Long.setting w (at q i)
  looks i _ = trans (Long.sight r w i) (trans (compare (lab? (four i) w)) (sym (Long.sight q w i)))
    where
    compare : (four i ≡ w) ⊎ (¬ (four i ≡ w)) →
      look w (four i) (head (log (path f i))) (head (cursor (path f i))) ≡
      look w (four i) (head (log (path g i))) (head (cursor (path g i)))
    compare (inr off) = look-off w (four i) _ _ _ _ off
    compare (inl t) = trans
      (cong (λ x → look w (four i) x (head (cursor (path f i)))) (tips i t))
      (cong (look w (four i) (head (log (path g i)))) (cells i t))
  turns : ∀ i → i ≤ M → Setting.turn Long.setting (at r i) ≡ Setting.turn Long.setting (at q i)
  turns i _ = trans (Long.turn-at r i) (sym (Long.turn-at q i))
  acts : ∀ i → i ≤ M → Setting.turn Long.setting (at r i) ≡ w → r i ≡ q i
  acts i _ e with trans (sym (Long.turn-at r i)) e | elsewhere (pair v j) f i
  ... | t | inl o = ⊥-elim (ne (trans (sym (makes v j i o)) t))
  ... | t | inr s = trans (canon r ok i) (same-seal (path f i) (path g i) (tips i t) (cells i t) s)

-- What it holds is the same too.
same-holdings : ∀ w r q i →
  Holdings.Held Long.holdings (at r i) w ≡ Holdings.Held Long.holdings (at q i) w
same-holdings w r q i = by (trans (Grown.clock r i) (sym (Grown.clock q i)))
  where
  by : ∀ {g h} → g ≡ h → (Σ Nat λ k → (k ≤ g) × (lab k ≡ w)) ≡ (Σ Nat λ k → (k ≤ h) × (lab k ≡ w))
  by refl = refl

private
  two : ∀ b c → (b ≡ c → ⊥) → ((b ≡ false) × (c ≡ true)) ⊎ ((b ≡ true) × (c ≡ false))
  two false false ne = ⊥-elim (ne refl)
  two false true _ = inl (refl , refl)
  two true false _ = inr (refl , refl)
  two true true ne = ⊥-elim (ne refl)

-- However long it waits, and even if told how often each call occurred,
-- the other laboratory cannot replay the two calls, whenever they
-- differ and the order matters. This happens in every run of four.
cannot : ∀ v w → ¬ (v ≡ w) → ∀ {Site} (A B : Site → Site) x → ¬ (A (B x) ≡ B (A x)) →
  ∀ r → Lawful r → ∀ j → let n = pair v j ; b = Grown.bits in
  ¬ (b r n ≡ b r (suc n)) → ∀ M → let q = swapped v j r in
  Lawful q × Alike Long.setting w r q M × (tally (b q) n 2 ≡ tally (b r) n 2) ×
  ¬ (Calls.batch A B (b q) n 2 x ≡ Calls.batch A B (b r) n 2 x)
cannot v w ne A B x order r ok j mixed M =
  Grown.lawful g , unnoticed v w ne r ok j M , counts (two _ _ mixed) , differ (two _ _ mixed)
  where
  n = pair v j
  f g : Bits
  f = Grown.bits r
  g = exchange n f
  counts : ((f n ≡ false) × (f (suc n) ≡ true)) ⊎ ((f n ≡ true) × (f (suc n) ≡ false)) →
           tally g n 2 ≡ tally f n 2
  counts (inl (p , q)) rewrite first-is n f | second-is n f | p | q = refl
  counts (inr (p , q)) rewrite first-is n f | second-is n f | p | q = refl
  differ : ((f n ≡ false) × (f (suc n) ≡ true)) ⊎ ((f n ≡ true) × (f (suc n) ≡ false)) →
           ¬ (Calls.batch A B g n 2 x ≡ Calls.batch A B f n 2 x)
  differ (inl (p , q)) e rewrite first-is n f | second-is n f | p | q = order e
  differ (inr (p , q)) e rewrite first-is n f | second-is n f | p | q = order (sym e)

private
  odd : Bits
  odd zero = false
  odd (suc n) = turned (odd n)
    where
    turned : Bool → Bool
    turned false = true
    turned true = false

  odd-differs : ∀ n → ¬ (odd n ≡ odd (suc n))
  odd-differs n e with odd n
  odd-differs n () | false
  odd-differs n () | true

nobody-replays : ∀ w {Site} (A B : Site → Site) x → ¬ (A (B x) ≡ B (A x)) →
                 ¬ Replays Long.setting w A B
nobody-replays w A B x order can with can r (Grown.lawful odd) n 2
  where
  r = Grown.seals odd
  n = pair (swap w) 0
... | M , _ , same with cannot (swap w) w (apart w) A B x order
                          (Grown.seals odd) (Grown.lawful odd) 0 (odd-differs (pair (swap w) 0)) M
...   | ok , alike , counts , differ = differ (same _ ok alike counts x)

------------------------------------------------------------------------
-- 7. One batch that nobody can replay

-- The six calls from 8j+1 to 8j+6 contain a pair of each laboratory. If
-- calls are permutations, neither can replay them.
module Shared {Site : Set} (A B : Site → Site) (back : Bool → Site → Site)
              (undo : ∀ b x → back b (Calls.call A B b x) ≡ x)
              (redo : ∀ b x → Calls.call A B b (back b x) ≡ x) where
  open Calls A B

  private
    cancel : ∀ b {x y} → call b x ≡ call b y → x ≡ y
    cancel b e = trans (sym (undo b _)) (trans (cong (back b) e) (undo b _))

    step : ∀ q c → eight q + suc c ≡ suc (eight q + c)
    step q c = +-suc (eight q) c

    not-one : ∀ {n e : Nat} (f : Bits) → ¬ (e ≡ n) → ¬ (e ≡ suc n) → f e ≡ exchange n f e
    not-one {n} {e} f a b with elsewhere n f e
    ... | inl (inl p) = ⊥-elim (a p)
    ... | inl (inr p) = ⊥-elim (b p)
    ... | inr p = p

    skip : ∀ n d → ¬ (suc (d + n) ≡ n)
    skip (suc n) d e = skip n d (trans (sym (+-suc d n)) (down e))
      where
      down : ∀ {a b} → suc a ≡ suc b → a ≡ b
      down refl = refl

  common : ∀ w x → ¬ (A (B x) ≡ B (A x)) → ∀ r → Lawful r → ∀ j →
    let n = pair left j ; b = Grown.bits in
    ¬ (b r n ≡ b r (suc n)) → ¬ (b r (4 + n) ≡ b r (5 + n)) → ∀ M →
    Σ Run λ q → Lawful q × Alike Long.setting w r q M × (tally (b q) n 6 ≡ tally (b r) n 6) ×
    Σ Site λ y → ¬ (batch (b q) n 6 y ≡ batch (b r) n 6 y)
  common right x order r ok j early _ M = q , _×_.proj₁ found ,
    _×_.proj₁ (_×_.proj₂ found) , counts , x , λ e → differ (peel e)
    where
    n = pair left j
    f g : Bits
    f = Grown.bits r
    g = exchange n f
    q = swapped left j r
    found = cannot left right (λ ()) A B x order r ok j early M
    differ = _×_.proj₂ (_×_.proj₂ (_×_.proj₂ found))
    same : ∀ d → f (2 + (d + n)) ≡ g (2 + (d + n))
    same d = not-one f (skip n (suc d)) λ e → skip n d (down e)
      where
      down : ∀ {a b} → suc a ≡ suc b → a ≡ b
      down refl = refl
    counts : tally g n 6 ≡ tally f n 6
    counts rewrite sym (same 0) | sym (same 1) | sym (same 2) | sym (same 3)
                 | first-is n f | second-is n f = exchange-tally (f n) (f (suc n)) _
      where
      exchange-tally : ∀ b c t → add c (add b t) ≡ add b (add c t)
      exchange-tally false false _ = refl
      exchange-tally false true _ = refl
      exchange-tally true false _ = refl
      exchange-tally true true _ = refl
    peel : batch g n 6 x ≡ batch f n 6 x → batch g n 2 x ≡ batch f n 2 x
    peel e rewrite sym (same 0) | sym (same 1) | sym (same 2) | sym (same 3) =
      cancel (f (2 + n)) (cancel (f (3 + n)) (cancel (f (4 + n)) (cancel (f (5 + n)) e)))
  common left x order r ok j _ later M = q , _×_.proj₁ found ,
    _×_.proj₁ (_×_.proj₂ found) , counts , y , λ e → differ (peel e)
    where
    n p : Nat
    n = pair left j
    p = pair right j
    here : p ≡ 4 + n
    here = trans (step j 4) (cong suc (trans (step j 3) (cong suc
      (trans (step j 2) (cong suc (step j 1))))))
    f g : Bits
    f = Grown.bits r
    g = exchange p f
    q = swapped right j r
    found = cannot right left (λ ()) A B x order r ok j
      (subst (λ k → ¬ (f k ≡ f (suc k))) (sym here) later) M
    differ : ¬ (batch g (4 + n) 2 x ≡ batch f (4 + n) 2 x)
    differ = subst (λ k → ¬ (batch g k 2 x ≡ batch f k 2 x)) here
      (_×_.proj₂ (_×_.proj₂ (_×_.proj₂ found)))
    ends : tally g (4 + n) 2 ≡ tally f (4 + n) 2
    ends = subst (λ k → tally g k 2 ≡ tally f k 2) here
      (_×_.proj₁ (_×_.proj₂ (_×_.proj₂ found)))
    before : ∀ e d → p ≡ suc (d + e) → f e ≡ g e
    before e d is = not-one f (λ a → skip e d (trans (sym is) (sym a)))
      λ a → skip e (suc d) (trans (cong suc (sym is)) (sym a))
    s0 : f n ≡ g n
    s0 = before n 3 here
    s1 : f (1 + n) ≡ g (1 + n)
    s1 = before (1 + n) 2 (trans here (cong (3 +_) refl))
    s2 : f (2 + n) ≡ g (2 + n)
    s2 = before (2 + n) 1 here
    s3 : f (3 + n) ≡ g (3 + n)
    s3 = before (3 + n) 0 here
    y : Site
    y = back (f n) (back (f (1 + n)) (back (f (2 + n)) (back (f (3 + n)) x)))
    arrives : batch f n 4 y ≡ x
    arrives rewrite redo (f n) (back (f (1 + n)) (back (f (2 + n)) (back (f (3 + n)) x)))
                  | redo (f (1 + n)) (back (f (2 + n)) (back (f (3 + n)) x))
                  | redo (f (2 + n)) (back (f (3 + n)) x) = redo (f (3 + n)) x
    counts : tally g n 6 ≡ tally f n 6
    counts rewrite sym s0 | sym s1 | sym s2 | sym s3 | ends = refl
    peel : batch g n 6 y ≡ batch f n 6 y → batch g (4 + n) 2 x ≡ batch f (4 + n) 2 x
    peel e = trans (cong (batch g (4 + n) 2) (sym there))
      (trans e (cong (batch f (4 + n) 2) arrives))
      where
      there : batch g n 4 y ≡ x
      there rewrite sym s0 | sym s1 | sym s2 | sym s3 = arrives

------------------------------------------------------------------------
-- 8. The answer

-- One world, one set of lawful histories, the same held types. Law 0
-- holds under both orders of turns, and the replay right under one.
not-implied : Σ (Law0⁺ Growing) λ law → ∀ w {Site : Set} (A B : Site → Site) x →
  ¬ (A (B x) ≡ B (A x)) → ¬ Replays (Law0.setting (Law0⁺.law law)) w A B
not-implied = Long.strong , nobody-replays

not-excluded : Σ (Law0⁺ Growing) λ law → ∀ w {Site : Set} (A B : Site → Site) →
  Replays (Law0.setting (Law0⁺.law law)) w A B
not-excluded = alternating , everyone-replays

-- So the missing clause is really missing.
clause-is-new : ¬ Reaches-all Long.setting
clause-is-new all = nobody-replays left (λ _ → false) (λ _ → true) false (λ ())
  (told Long.setting left _ _ (informed-replays Long.setting left
    (reached-informed Long.setting all left) _ _))

-- Which calls can everyone replay, given the public summary, in EVERY
-- world that meets Law 0? Exactly those that commute.
Guaranteed : {Site : Set} → (A B : Site → Site) → Set₁
Guaranteed A B = ∀ {W : World} (law : Law0⁺ W) v →
  Replays (Law0.setting (Law0⁺.law law)) v A B

commuting-guaranteed : ∀ {Site : Set} (A B : Site → Site) →
  (∀ x → A (B x) ≡ B (A x)) → Guaranteed A B
commuting-guaranteed A B law L v = commuting-free (Law0.setting (Law0⁺.law L)) v A B law

guaranteed-commute : ∀ {Site : Set} (A B : Site → Site) → Guaranteed A B →
  ∀ x → ¬ ¬ (A (B x) ≡ B (A x))
guaranteed-commute A B all x apart' = nobody-replays left A B x apart' (all Long.strong left)
