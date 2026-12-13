{-# OPTIONS --safe --without-K #-}

module Wall1.DiscreteGrowth where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; Fin; fzero; fsuc; fsuc-inj; fin-inj-le
        ; Injective; Iso; iso; iso-to-inj; iso-from-inj; c-iface; disp-underivable)
open import Wall1.Marginal
  using (Dec; here; Productive; _⊑_; Scaled; never-self; Recoding; module Threshold)
open import Wall1.TwoRegimes
  using (Agenda; Survey; Proposal; Cone; module Select; module Invariance)
open Iso

-- A countermodel to the implication from *bare* invariance and executable
-- actualization to new internal paths. The host is finite sets, all
-- bijections, and a stipulated local cone. It does not model the full
-- founding language or derive which obligations must be activated.
--
-- The output is the extension, its inclusion, and a distinguished point.
-- A presentation is useful for certifying public tests. No presentation,
-- order on the input, or distinguished old element enters the output.

data Next (A : Set) : Set where
  old : A → Next A
  new : Next A

old-inj : ∀ {A} → Injective (old {A})
old-inj refl = refl

apart : ∀ {A} (a : A) → ¬ (old a ≡ new)
apart _ ()

extend-map : ∀ {A B : Set} → (A → B) → B → Next A → B
extend-map f b (old a) = f a
extend-map f b new = b

-- The free extension by a point, characterized pointwise.
unique-map : ∀ {A B : Set} (f : A → B) (b : B) (g : Next A → B) →
             (∀ a → g (old a) ≡ f a) → g new ≡ b →
             ∀ x → g x ≡ extend-map f b x
unique-map _ _ _ h _ (old a) = h a
unique-map _ _ _ _ p new = p

map : ∀ {A B} → (A → B) → Next A → Next B
map f = extend-map (λ a → old (f a)) new

map-id : ∀ {A} (x : Next A) → map (λ a → a) x ≡ x
map-id (old a) = refl
map-id new = refl

map-comp : ∀ {A B C} (g : B → C) (f : A → B) (x : Next A) →
           map g (map f x) ≡ map (λ a → g (f a)) x
map-comp g f (old a) = refl
map-comp g f new = refl

lift : ∀ {A B} → Iso A B → Iso (Next A) (Next B)
lift e = iso (map (to e)) (map (from e))
  (λ { new → refl ; (old a) → cong old (to-from e a) })
  (λ { new → refl ; (old a) → cong old (from-to e a) })

natural : ∀ {A B} (e : Iso A B) →
          ((a : A) → to (lift e) (old a) ≡ old (to e a)) × (to (lift e) new ≡ new)
natural e = (λ a → refl) , refl

-- The symmetry obstruction to choosing an old element is real.
swap : Fin 2 → Fin 2
swap fzero = fsuc fzero
swap (fsuc fzero) = fzero

flip : Iso (Fin 2) (Fin 2)
flip = iso swap swap twice twice
  where
  twice : ∀ i → swap (swap i) ≡ i
  twice fzero = refl
  twice (fsuc fzero) = refl

no-fixed : (x : Fin 2) → ¬ (to flip x ≡ x)
no-fixed fzero ()
no-fixed (fsuc fzero) ()

only-fixed : (x : Next (Fin 2)) → to (lift flip) x ≡ x → x ≡ new
only-fixed new _ = refl
only-fixed (old a) p = ⊥-elim (no-fixed a (old-inj p))

------------------------------------------------------------------------
-- Public test k asks if k pairwise distinct positions can be supplied.
-- Execution evidence is transported under relabelling. No ordering of
-- labels is itself an observation, and certificates need not be unique.

Can : Set → Nat → Set
Can A k = Σ (Fin k → A) Injective

push : ∀ {A B} (f : A → B) → Injective f → Can A ⊑ Can B
push f inj k (g , h) = (λ i → f (g i)) , (λ p → h (inj p))

same-test : Recoding Nat Nat
same-test = record
  { Match = _≡_ ; forward = λ k → k , refl ; backward = λ k → k , refl }

invariant : ∀ {A B} → Iso A B → Recoding.Same same-test (Can A) (Can B)
invariant e k .k refl = push (to e) (iso-to-inj e) k , push (from e) (iso-from-inj e) k

present : ∀ {A n} → Iso A (Fin n) → Iso (Next A) (Fin (suc n))
present e = iso (extend-map (λ a → fsuc (to e a)) fzero)
  (λ { fzero → new ; (fsuc i) → old (from e i) })
  (λ { fzero → refl ; (fsuc i) → cong fsuc (to-from e i) })
  (λ { new → refl ; (old a) → cong old (from-to e a) })

size : ∀ {A n k} → Iso A (Fin n) → Can A k → k ≤ n
size e (g , h) = fin-inj-le (λ i → to e (g i)) (λ p → h (iso-to-inj e p))

supply : ∀ {A n k} → Iso A (Fin n) → k ≤ n → Can A k
supply e le = push (from e) (iso-from-inj e) _ (include le)
  where
  include : ∀ {i j} → i ≤ j → Can (Fin j) i
  include z≤n = (λ ()) , λ { {()} }
  include (s≤s p) with include p
  ... | g , h = (λ { fzero → fzero ; (fsuc i) → fsuc (g i) }) ,
    λ { {fzero} {fzero} _ → refl
      ; {fzero} {fsuc _} ()
      ; {fsuc _} {fzero} ()
      ; {fsuc _} {fsuc _} q → cong fsuc (h (fsuc-inj q)) }

compare : ∀ i j → Dec (i ≤ j)
compare zero _ = inl z≤n
compare (suc i) zero = inr (λ ())
compare (suc i) (suc j) with compare i j
... | inl p = inl (s≤s p)
... | inr f = inr (λ { (s≤s p) → f p })

execute : ∀ {A n} → Iso A (Fin n) → (k : Nat) → Dec (Can A k)
execute {n = n} e k with compare k n
... | inl p = inl (supply e p)
... | inr f = inr (λ w → f (size e w))

larger : ∀ {n} → ¬ (suc n ≤ n)
larger (s≤s p) = larger p

gain : ∀ {A n} → Iso A (Fin n) → Productive (Can A) (Can (Next A))
gain {n = n} e = suc n , (supply (present e) ≤-refl , (λ w → larger (size e w)))

------------------------------------------------------------------------
-- Three semantic options. The two-point package is productive too.
-- Its one-point component is already sufficient. The empty package
-- cannot add a capability or satisfy the demand for a fresh point.

data Offer : Set where
  idle single double : Offer

cost : Offer → Nat
cost idle = 0
cost single = 1
cost double = 2

Part : Offer → Offer → Set
Part x y = suc (cost x) ≤ cost y

Result : Set → Offer → Set
Result A idle = A
Result A single = Next A
Result A double = Next (Next A)

embed : ∀ {A} (x : Offer) → A → Result A x
embed idle a = a
embed single a = old a
embed double a = old (old a)

embedding : ∀ {A} (x : Offer) → Injective (embed {A} x)
embedding idle p = p
embedding single p = old-inj p
embedding double p = old-inj (old-inj p)

recode : ∀ {A B} → Iso A B → (x : Offer) → Iso (Result A x) (Result B x)
recode e idle = e
recode e single = lift e
recode e double = lift (lift e)

Fresh : Set → Offer → Set
Fresh A x = Σ (Result A x) (λ b → (a : A) → ¬ (embed x a ≡ b))

impossible : ∀ {A} → ¬ (Fresh A idle)
impossible (b , h) = h b refl

-- Debt is an optional inherited client, not inferred from the open gain.
Client : Bool → Set
Client false = ⊥
Client true = ⊤

ledger : Set → Bool → Agenda
ledger A d = record
  { Question = Client d ; kind = λ _ → c-iface
  ; Old = λ _ → Fresh A idle ; Missing = λ _ → ¬ (Fresh A idle)
  ; exclusive = λ _ w f → f w }

survey : ∀ A d → Survey (ledger A d)
survey A false = record { listed = [] ; report = λ () }
survey A true = record { listed = tt ∷ [] ; report = λ _ → disp-underivable impossible }

census : ∀ A d → Survey.Complete (survey A d)
census A false = (λ ()) , (λ ())
census A true = (λ _ → here) , (λ _ → tt)

-- A fresh point is a paid clause, used precisely when returned.
proposal : ∀ A d (x : Offer) → Proposal (ledger A d)
proposal A d x = record
  { Clause = Fresh A x ; Paid = λ _ → ⊤ ; Admissible = ⊤
  ; Fills = λ _ → Fresh A x ; Uses = λ p k → fst p ≡ fst k
  ; unpaid = λ p none → ⊥-elim (none p refl tt) }

different : Nat → Nat → Set
different i j = ¬ (i ≡ j)

cone : ∀ A d → Cone (ledger A d)
cone A d = record
  { X = Offer ; offer = proposal A d ; Part = Part ; Test = Nat
  ; before = Can A ; after = λ x → Can (Result A x)
  ; weakening = λ x → push (embed x) (embedding x)
  ; burden = cost ; Critical = Scaled different 2 }

same-gain : ∀ {A B} (e : Iso A B) d x →
  Recoding.Same same-test (Cone.delta (cone A d) x) (Cone.delta (cone B d) x)
same-gain e d x = Recoding.same-gain same-test (invariant e) (invariant (recode e x))

-- One gain suffices on this scale at either positive burden.
open-step : ∀ {A} x → cost x ≤ 2 → Productive (Can A) (Can (Result A x)) →
            Cone.Open (cone A false) x
open-step x le (k , w) = (k , w) , (1 , (le , (λ _ → k) , ((λ _ → w) , sep)))
  where
  sep : ∀ (i j : Fin 1) → ¬ (i ≡ j) → different k k
  sep fzero fzero h = ⊥-elim (h refl)

module Stage {A : Set} {n : Nat} (e : Iso A (Fin n)) (d : Bool) where
  open Select (survey A d) (cone A d) public

  base-of : (b : Bool) → Select.Base (survey A b) (cone A b) single
  base-of false = Select.extend (λ ()) tt (open-step single (s≤s z≤n) (gain e)) , tt
  base-of true = Select.settle (tt , impossible) tt (λ _ _ → new , apart) , connected
    where
    connected : (k : Fresh A single) → ⊤ → Σ ⊤ (λ _ →
      Σ (¬ (Fresh A idle)) (λ _ → new ≡ fst k))
    connected (new , _) _ = tt , impossible , refl
    connected (old a , h) _ = ⊥-elim (h a refl)

  base : Base single
  base = base-of d

  competitor-of : (b : Bool) → Select.Enough (survey A b) (cone A b) double
  competitor-of false = Select.extend (λ ()) tt (open-step double ≤-refl twice)
    where
    twice : Productive (Can A) (Can (Next (Next A)))
    twice with gain e
    ... | k , (w , no) = k , (push old old-inj k w , no)
  competitor-of true = Select.settle (tt , impossible) tt (λ _ _ → new , λ a → apart (old a))

  competitor : Enough double
  competitor = competitor-of d

  not-idle : ¬ Enough idle
  not-idle (settle (q , m) _ pay) = m (pay q m)
  not-idle (extend _ _ ((k , (w , no)) , _)) = no w

  one : PrimeBase single
  one = base , λ { idle _ → not-idle ; single (s≤s ()) ; double (s≤s ()) }

  chosen : Eligible single
  chosen = admit (census A d) one
    λ { idle ((p , _) , _) _ → not-idle p
      ; single _ (_ , better) → never-self _ _ better
      ; double (_ , prime) _ → prime single ≤-refl (fst base) }

  unique : (x : Offer) → Eligible x → x ≡ single
  unique single _ = refl
  unique idle a = ⊥-elim (not-idle (fst (_×_.proj₁ (Eligible.prime-base a))))
  unique double a = ⊥-elim (_×_.proj₂ (Eligible.prime-base a) single ≤-refl (fst base))

  no-halt : ¬ Halt
  no-halt h = stops-exclude-steps h single chosen

------------------------------------------------------------------------
-- Arbitrary extra spellings of offers and tests. An executable encoding
-- gives a section of each decoder. No injectivity of decoding is needed.

record Naming (A : Set) : Set₁ where
  field
    Code : Set
    read : Code → A
    write : A → Code
    correct : ∀ a → read (write a) ≡ a

  names : Recoding A Code
  names = record
    { Match = λ a i → read i ≡ a
    ; forward = λ a → write a , correct a
    ; backward = λ i → read i , refl }

module Aliases (A : Set) (d : Bool) (options : Naming Offer) (tests : Naming Nat) where
  module O = Naming options
  module T = Naming tests
  module C = Cone (cone A d)

  distinguish : T.Code → T.Code → Set
  distinguish i j = different (T.read i) (T.read j)

  spelled : Cone (ledger A d)
  spelled = record
    { X = O.Code ; offer = λ i → C.offer (O.read i)
    ; Part = λ i j → C.Part (O.read i) (O.read j) ; Test = T.Code
    ; before = λ k → C.before (T.read k)
    ; after = λ i k → C.after (O.read i) (T.read k)
    ; weakening = λ i k → C.weakening (O.read i) (T.read k)
    ; burden = λ i → C.burden (O.read i) ; Critical = Scaled distinguish 2 }

  module I = Invariance (survey A d) (survey A d) (cone A d) spelled O.names T.names
  module D = Threshold T.names different distinguish

  both : ∀ {P : Set} → (P → P) × (P → P)
  both = (λ p → p) , (λ p → p)

  compatible : D.Compatible
  compatible _ _ _ _ refl refl = both

  bridge : I.Bridge
  bridge = record
    { complete = both ; clear = both
    ; admissible = λ { _ _ refl → both }
    ; payable = λ { _ _ refl → both }
    ; connected = λ { _ _ refl → both }
    ; parts = λ { _ _ refl _ _ refl → both }
    ; old = λ { _ _ refl → both }
    ; new = λ { _ _ refl _ _ refl → both }
    ; cost = λ { _ _ refl → refl }
    ; threshold = λ i → D.invariant 2 i compatible }

  stable : Recoding.Same O.names I.A.Eligible I.B.Eligible
  stable = I.Transport.eligible bridge

  decoded : ∀ {n} → Iso A (Fin n) → (i : O.Code) → I.B.Eligible i → O.read i ≡ single
  decoded e i p = Stage.unique e d (O.read i) (_×_.proj₂ (stable _ i refl) p)

  run : ∀ {n} → Iso A (Fin n) → I.B.Eligible (O.write single)
  run e = _×_.proj₁ (stable single _ (O.correct single)) (Stage.chosen e d)

------------------------------------------------------------------------
-- Uniform iteration at any finite horizon, with the same local decision
-- at every stage. The horizon is used for induction, never for selection.

Run : Nat → Set → Set
Run zero A = A
Run (suc k) A = Next (Run k A)

retain : ∀ {A} k → A → Run k A
retain zero a = a
retain (suc k) a = old (retain k a)

reflect : ∀ {A} k → Injective (retain {A} k)
reflect zero p = p
reflect (suc k) p = reflect k (old-inj p)

presentation : ∀ {A n} k → Iso A (Fin n) → Iso (Run k A) (Fin (k + n))
presentation zero e = e
presentation (suc k) e = present (presentation k e)

always : ∀ {A n} (e : Iso A (Fin n)) k d → Stage.Eligible (presentation k e) d single
always e k d = Stage.chosen (presentation k e) d

-- Triviality of loops is proved locally from decidable equality.
-- No global uniqueness-of-identity-proofs axiom is used.

fin-eq : ∀ {n} (i j : Fin n) → Dec (i ≡ j)
fin-eq fzero fzero = inl refl
fin-eq fzero (fsuc j) = inr (λ ())
fin-eq (fsuc i) fzero = inr (λ ())
fin-eq (fsuc i) (fsuc j) with fin-eq i j
... | inl p = inl (cong fsuc p)
... | inr f = inr (λ p → f (fsuc-inj p))

module Discrete {A : Set} {n : Nat} (e : Iso A (Fin n)) where
  choose : ∀ (x y : A) → x ≡ y → x ≡ y
  choose x y p with fin-eq (to e x) (to e y)
  ... | inl q = iso-to-inj e q
  ... | inr f = ⊥-elim (f (cong (to e) p))

  constant : ∀ x y (p q : x ≡ y) → choose x y p ≡ choose x y q
  constant x y p q with fin-eq (to e x) (to e y)
  ... | inl _ = refl
  ... | inr f = ⊥-elim (f (cong (to e) p))

  cancel : ∀ {x y : A} (p : x ≡ y) → trans (sym p) p ≡ refl
  cancel refl = refl

  recover : ∀ x y (p : x ≡ y) → trans (sym (choose x x refl)) (choose x y p) ≡ p
  recover x .x refl = cancel (choose x x refl)

  paths : ∀ x y (p q : x ≡ y) → p ≡ q
  paths x y p q = trans (sym (recover x y p))
    (trans (cong (trans (sym (choose x x refl))) (constant x y p q)) (recover x y q))

  trivial-transport : (P : A → Set) (x : A) (p : x ≡ x) (v : P x) → subst P p v ≡ v
  trivial-transport P x p v = cong (λ q → subst P q v) (paths x x p refl)
