{-# OPTIONS --safe --without-K #-}

module Wall1.BranchGuard where

-- An independent equation on a supplied selector. The equation takes
-- place in the original constant-motive Unit grammar. It adds no new
-- conversion rule and does not assert that any client requires the test.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (⊥; _⊎_; inl; inr; cong; sym; trans; Fin; fzero; fsuc; _≤_; Injective)
open import LawV2.WeakeningMarginalProvenance using
  (fin-sum-from; fin-sum-to; fin-sum-to-from; fin-sum-from-to)
open import Wall1.PointSyntax using
  (Tm; v; pt; rec; plug; _≈_; same; flip; chain; both; beta; along; nf; step;
   complete; sound)
open import Wall1.BitRequests using (power)
import Wall1.OpenNormalization as O
import Wall1.BranchSelectors as B
open import Wall1.BranchWords using (answer; write; Word)
open import Wall1.ObservedProgram using (run; naturality)
open import Wall1.OpenSection using (Open)

private variable
  X Y I : Set
  k m : Nat

-- Identifying variables preserves every constructor in the normal
-- form. Sending variables to terms such as pt can enable new contractions.
rename : (X → Y) → Tm X → Tm Y
rename f = plug (λ x → v (f x))

private
  step-map : (f : X → Y) (a b : Tm X) →
    rename f (step a b) ≡ step (rename f a) (rename f b)
  step-map f a pt = refl
  step-map f a (v x) = refl
  step-map f a (rec b c) = refl

  variable-inj : {x y : X} → v x ≡ v y → x ≡ y
  variable-inj refl = refl

  preimage : (f : X → Y) (t : Tm X) (y : Y) → rename f t ≡ v y →
    Σ X λ x → Σ (t ≡ v x) λ _ → f x ≡ y
  preimage f (v x) y p = x , refl , variable-inj p
  preimage f pt y ()
  preimage f (rec _ _) y ()

rename-nf : (f : X → Y) (t : Tm X) → rename f (nf t) ≡ nf (rename f t)
rename-nf f pt = refl
rename-nf f (v x) = refl
rename-nf f (rec a b)
  rewrite step-map f (nf a) (nf b) | rename-nf f a | rename-nf f b = refl

inverse-variable : (f : X → Y) (t : Tm X) (y : Y) → rename f t ≈ v y →
  Σ X λ x → Σ (t ≈ v x) λ _ → f x ≡ y
inverse-variable f t y h with preimage f (nf t) y (trans (rename-nf f t) (sound h))
... | x , eq , p = x , complete eq , p

-- X contains ambient variables, I indexes formal inputs of any arity.
-- The image of all formal inputs is a single NEW variable.
Body : Set → Set → Set
Body X I = Tm (X ⊎ I)

diagonal : X ⊎ I → X ⊎ ⊤
diagonal (inl x) = inl x
diagonal (inr i) = inr tt

Guard : Body X I → Set
Guard t = rename diagonal t ≈ v (inr tt)

Projection : Body X I → Set
Projection {I = I} t = Σ I λ i → t ≈ v (inr i)

extract : (t : Body X I) → Guard t → Projection t
extract t h with inverse-variable diagonal t (inr tt) h
... | inl x , _ , ()
... | inr i , p , _ = i , p

admit : {t : Body X I} → Projection t → Guard t
admit (i , p) = along (λ x → v (diagonal x)) p

unique : {t : Body X I} {i j : I} → t ≈ v (inr i) → t ≈ v (inr j) → i ≡ j
unique {X} {I} p q = strip (variable-inj (sound (chain (flip p) q)))
  where
  strip : ∀ {x y : I} → _≡_ {A = X ⊎ I} (inr x) (inr y) → x ≡ y
  strip refl = refl

-- A single projection works across every later substitution, even
-- when the environment and the arguments are changed together.
supply : (X → Tm Y) → (I → Tm Y) → X ⊎ I → Tm Y
supply σ args (inl x) = σ x
supply σ args (inr i) = args i

replay : (t : Body X I) (h : Guard t) (σ : X → Tm Y) (args : I → Tm Y) →
  plug (supply σ args) t ≈ args (fst (extract t h))
replay t h σ args = along (supply σ args) (snd (extract t h))

nullary : (t : Body X ⊥) → Guard t → ⊥
nullary t h = fst (extract t h)

-- The point loses this information, even for a body using both inputs.
PointGuard : Body X I → Set
PointGuard t = plug (supply v (λ _ → pt)) t ≈ pt

pair : Body X Bool
pair = rec (v (inr false)) (v (inr true))

passes-point : ∀ {X} → PointGuard (pair {X})
passes-point = beta pt

fails-fresh : ∀ {X} → Guard (pair {X}) → ⊥
fails-fresh h with sound h
... | ()

-- Reusing an ambient variable for the diagonal would also invalidate
-- the criterion. The constant ambient return would pass that test.
alias : Body ⊤ Bool
alias = v (inl tt)

passes-alias : plug (supply v (λ _ → v tt)) alias ≈ v tt
passes-alias = same

fails-alias : Guard alias → ⊥
fails-alias h with sound h
... | ()

-- Interpret terminal selector assignments from BranchSelectors in the
-- grammar above. The old neutral and the diagonal variable are distinct.
raw : O.Body 0 → Body ⊤ Bool
raw O.point = pt
raw O.first = v (inr false)
raw O.second = v (inr true)
raw O.neutral = v (inl tt)
raw (O.rec a b) = rec (raw a) (raw b)

-- The k checks are independent. Their answers need not agree.
Guarded : O.Sub k 0 → Set
Guarded s = ∀ i → Guard (raw (O.body s i))

Represents : (s : O.Sub k 0) → Fin (power k) → Set
Represents {k} s d = ∀ i → raw (O.body s i) ≈ raw (B.select k d i)

selected : ∀ k d → Guarded (B.chosen k d)
selected k d i with B.old k d i
... | inl p rewrite p = same
... | inr p rewrite p = same

sufficient : (s : O.Sub k 0) (d : Fin (power k)) → Represents s d → Guarded s
sufficient {k} s d h i =
  chain (along (λ x → v (diagonal x)) (h i)) (selected k d i)

private
  -- Construct the table index from the individually recovered choices.
  pack : (k : Nat) (f : Fin k → O.Body 0) → (∀ i → Guard (raw (f i))) →
    Σ (Fin (power k)) λ d → ∀ i → raw (f i) ≈ raw (B.select k d i)
  pack zero f h = fzero , λ ()
  pack (suc k) f h with extract (raw (f fzero)) (h fzero)
                      | pack k (λ i → f (fsuc i)) (λ i → h (fsuc i))
  ... | false , p | d , q = B.left {k} d , match
    where
    match : ∀ i → raw (f i) ≈ raw (B.select (suc k) (B.left {k} d) i)
    match fzero rewrite fin-sum-from-to {power k} {power k} (inl d) = p
    match (fsuc i) rewrite fin-sum-from-to {power k} {power k} (inl d) = q i
  ... | true , p | d , q = B.right {k} d , match
    where
    match : ∀ i → raw (f i) ≈ raw (B.select (suc k) (B.right {k} d) i)
    match fzero rewrite fin-sum-from-to {power k} {power k} (inr d) = p
    match (fsuc i) rewrite fin-sum-from-to {power k} {power k} (inr d) = q i

necessary : (s : O.Sub k 0) → Guarded s → Σ (Fin (power k)) (Represents s)
necessary {k} s = pack k (O.body s)

-- Conversion in PointSyntax suffices for every use in the terminal
-- grammar, including arguments that themselves call selectors.
private
  interpret : (a b : O.Term 0) → Body ⊤ Bool → O.Term 0
  interpret a b pt = O.star
  interpret a b (v (inl tt)) = O.z
  interpret a b (v (inr false)) = a
  interpret a b (v (inr true)) = b
  interpret a b (rec p q) = O.R (interpret a b p) (interpret a b q)

  apply-raw : (t : O.Body 0) (a b : O.Term 0) →
    interpret a b (raw t) ≡ O.apply t a b
  apply-raw O.first a b = refl
  apply-raw O.second a b = refl
  apply-raw O.point a b = refl
  apply-raw O.neutral a b = refl
  apply-raw (O.rec p q) a b rewrite apply-raw p a b | apply-raw q a b = refl

  valid : (a b : O.Term 0) {p q : Body ⊤ Bool} →
    p ≈ q → interpret a b p O.≈ interpret a b q
  valid a b same = O.same
  valid a b (flip p) = O.back (valid a b p)
  valid a b (chain p q) = O.join (valid a b p) (valid a b q)
  valid a b (both p q) = O.under (valid a b p) (valid a b q)
  valid a b (beta t) = O.beta (interpret a b t)

  change : (p q : O.Body 0) → raw p ≈ raw q → ∀ a b → O.apply p a b O.≈ O.apply q a b
  change p q h a b = O.join (O.identical (sym (apply-raw p a b)))
    (O.join (valid a b h) (O.identical (apply-raw q a b)))

-- There is also a test entirely in the old one-variable target.
-- At (z,z) the ambient variable may coincide with a formal input.
-- At (*,*) that extra possibility fails.
record TwoTests (a : O.Body 0) : Set where
  constructor tests
  field
    at-mark : O.apply a O.z O.z O.≈ O.z
    at-point : O.apply a O.star O.star O.≈ O.star

private
  read : O.Term 0 → Tm ⊤
  read O.star = pt
  read O.z = v tt
  read (O.R a b) = rec (read a) (read b)

  read-eq : {a b : O.Term 0} → a O.≈ b → read a ≈ read b
  read-eq O.same = same
  read-eq (O.back p) = flip (read-eq p)
  read-eq (O.join p q) = chain (read-eq p) (read-eq q)
  read-eq (O.under p q) = both (read-eq p) (read-eq q)
  read-eq (O.beta a) = beta (read a)

  marked : (a : O.Body 0) → rename (λ _ → tt) (raw a) ≈ read (O.apply a O.z O.z)
  marked O.point = same
  marked O.neutral = same
  marked O.first = same
  marked O.second = same
  marked (O.rec a b) = both (marked a) (marked b)

two-to-fresh : (a : O.Body 0) → TwoTests a → Guard (raw a)
two-to-fresh a (tests u w) with
  inverse-variable (λ _ → tt) (raw a) tt (chain (marked a) (read-eq u))
... | inr i , p , _ = admit (i , p)
... | inl tt , p , _ with
  O.sound (O.join (O.back (change a O.neutral p O.star O.star)) w)
...   | ()

fresh-to-two : (a : O.Body 0) → Guard (raw a) → TwoTests a
fresh-to-two a h with extract (raw a) h
... | false , p = tests (change a O.first p O.z O.z) (change a O.first p O.star O.star)
... | true , p = tests (change a O.second p O.z O.z) (change a O.second p O.star O.star)

-- Omitting either test admits an extra class.
mark-only : O.apply {0} O.neutral O.z O.z O.≈ O.z
mark-only = O.same

point-only : O.apply {0} (O.rec O.first O.second) O.star O.star O.≈ O.star
point-only = O.beta O.star

-- Both tests can be demanded by a single old equation using two calls.
Equation : O.Body 0 → Set
Equation a = O.R (O.apply a O.z O.z) (O.apply a O.star O.star) O.≈ O.z

guard-equation : (a : O.Body 0) → Guard (raw a) → Equation a
guard-equation a h with fresh-to-two a h
... | tests p q = O.join (O.under p q) (O.beta O.z)

equation-guard : (a : O.Body 0) → Equation a → Guard (raw a)
equation-guard a e with
  split (O.nf (O.apply a O.z O.z)) (O.nf (O.apply a O.star O.star)) (O.sound e)
  where
  split : ∀ (p q : O.Term 0) → O.contract p q ≡ O.z →
    Σ (p ≡ O.z) λ _ → q ≡ O.star
  split p O.star u = u , refl
  split p O.z ()
  split p (O.R x y) ()
... | p , q = two-to-fresh a (tests (O.complete _ _ p) (O.complete _ _ q))

-- Any one fixed query with predetermined target t admits a constant
-- body returning t. This lower bound concerns tests in the OLD context
-- and does not apply to a fresh formal variable.
constant-answer : ∀ (t x y : O.Term 0) → O.apply (O.embed t) x y O.≈ t
constant-answer t x y = O.identical (O.embedded t x y)

constant-fails : (t : O.Term 0) → Guard (raw (O.embed t)) → ⊥
constant-fails t h with fresh-to-two (O.embed t) h
... | tests p q with O.sound (O.join (O.back p) (O.join (constant-answer t O.z O.z)
                       (O.join (O.back (constant-answer t O.star O.star)) q)))
...   | ()

-- A client can write the check before seeing any assignments.
query : Fin k → O.Term k
query i = O.R (O.ask i O.z O.z) (O.ask i O.star O.star)

-- One equation can check all fields simultaneously. The fixed last z
-- prevents contraction of either R, even on an invalid assignment.
private
  collect : (m : Nat) → (Fin m → O.Term k) → O.Term k
  collect zero f = O.z
  collect (suc m) f = O.R (f fzero) (O.R (collect m (λ i → f (fsuc i))) O.z)

  recover-pair : ∀ {a b c d : O.Term 0} →
    O.R a (O.R b O.z) O.≈ O.R c (O.R d O.z) → Σ (a O.≈ c) λ _ → b O.≈ d
  recover-pair {a} {b} {c} {d} p with
    inject (O.nf a) (O.nf b) (O.nf c) (O.nf d) (O.sound p)
    where
    inject : ∀ (w x y z : O.Term 0) → O.R w (O.R x O.z) ≡ O.R y (O.R z O.z) →
      Σ (w ≡ y) λ _ → x ≡ z
    inject w x .w .x refl = refl , refl
  ... | e , g = O.complete a c e , O.complete b d g

request : (k : Nat) → O.Term k
request k = collect k query

expected : Nat → O.Term 0
expected k = collect k (λ _ → O.z)

module Check (s : O.Sub k 0) (ambient : O.image s O.≈ O.z) where
  received : ∀ i → O.sub s (query i) O.≈
    O.R (O.apply (O.body s i) O.z O.z) (O.apply (O.body s i) O.star O.star)
  received i = O.under (O.respects (O.body s i) ambient ambient) O.same

  forward : ∀ i → Guard (raw (O.body s i)) → O.sub s (query i) O.≈ O.z
  forward i h = O.join (received i) (guard-equation (O.body s i) h)

  backward : ∀ i → O.sub s (query i) O.≈ O.z → Guard (raw (O.body s i))
  backward i p = equation-guard (O.body s i) (O.join (O.back (received i)) p)

  private
    combine : (m : Nat) (f : Fin m → Fin k) → Guarded s →
      O.sub s (collect m (λ i → query (f i))) O.≈ expected m
    combine zero f h = ambient
    combine (suc m) f h = O.under (forward (f fzero) (h (f fzero)))
      (O.under (combine m (λ i → f (fsuc i)) h) ambient)

    unpack : (m : Nat) (f : Fin m → Fin k) →
      O.sub s (collect m (λ i → query (f i))) O.≈ expected m →
      ∀ i → Guard (raw (O.body s (f i)))
    unpack zero f p ()
    unpack (suc m) f p i with
      recover-pair (O.join (O.under O.same (O.under O.same (O.back ambient))) p) | i
    ... | u , v′ | fzero = backward (f fzero) u
    ... | u , v′ | fsuc j = unpack m (λ i → f (fsuc i)) v′ j

  verify : Guarded s → O.sub s (request k) O.≈ expected k
  verify = combine k (λ i → i)

  certify : O.sub s (request k) O.≈ expected k → Guarded s
  certify = unpack k (λ i → i)

-- The 2^k indices are observably distinct. Test each field on (*,z).
-- Only equations comparing answers are needed, including at k = 0.
probe : (k : Nat) → Fin (power k) → Fin k → O.Term 0
probe k d i = O.sub (B.chosen k d) (O.ask i O.star O.z)

private
  Side : Nat → Set
  Side k = Fin (power k) ⊎ Fin (power k)

  split : (k : Nat) → Fin (power (suc k)) → Side k
  split k = fin-sum-from {power k} {power k}

  bit : (k : Nat) → Side k → Fin (suc k) → O.Term 0
  bit k (inl d) fzero = O.star
  bit k (inr d) fzero = O.z
  bit k (inl d) (fsuc i) = probe k d i
  bit k (inr d) (fsuc i) = probe k d i

  bit-probe : ∀ k d i → bit k (split k d) i ≡ probe (suc k) d i
  bit-probe k d i with fin-sum-from {power k} {power k} d | i
  ... | inl _ | fzero = refl
  ... | inr _ | fzero = refl
  ... | inl _ | fsuc _ = refl
  ... | inr _ | fsuc _ = refl

  separate : (k : Nat) →
    (∀ d e → (∀ i → probe k d i O.≈ probe k e i) → d ≡ e) →
    (d e : Side k) → (∀ i → bit k d i O.≈ bit k e i) → d ≡ e
  separate k f (inl d) (inl e) h = cong inl (f d e (λ i → h (fsuc i)))
  separate k f (inr d) (inr e) h = cong inr (f d e (λ i → h (fsuc i)))
  separate k f (inl d) (inr e) h with O.sound (h fzero)
  ... | ()
  separate k f (inr d) (inl e) h with O.sound (h fzero)
  ... | ()

distinguish : ∀ k d e → (∀ i → probe k d i O.≈ probe k e i) → d ≡ e
distinguish zero fzero fzero h = refl
distinguish (suc k) d e h =
  trans (sym (fin-sum-to-from {power k} {power k} d))
    (trans (cong fin-sum-to (separate k (distinguish k) (split k d) (split k e) agree))
           (fin-sum-to-from {power k} {power k} e))
  where
  agree : ∀ i → bit k (split k d) i O.≈ bit k (split k e) i
  agree i = O.join (O.identical (bit-probe k d i))
    (O.join (h i) (O.identical (sym (bit-probe k e i))))

unique-index : (s : O.Sub k 0) (d e : Fin (power k)) →
  Represents s d → Represents s e → d ≡ e
unique-index {k} s d e p q = distinguish k d e λ i →
  change (B.select k d i) (B.select k e i) (chain (flip (p i)) (q i)) O.star O.z

-- The tests constrain only the supplied bodies. Agreement on the
-- ambient variable is a separate hypothesis.
module Recovery (s : O.Sub k 0) (h : Guarded s) (ambient : O.image s O.≈ O.z) where
  code : Fin (power k)
  code = fst (necessary s h)

  representative : Represents s code
  representative = snd (necessary s h)

  same-term : (t : O.Term k) → O.sub s t O.≈ O.sub (B.chosen k code) t
  same-term O.star = O.same
  same-term O.z = ambient
  same-term (O.R p q) = O.under (same-term p) (same-term q)
  same-term (O.ask i p q) =
    O.join (change (O.body s i) (B.select k code i) (representative i) (O.sub s p) (O.sub s q))
           (O.respects (B.select k code i) (same-term p) (same-term q))

  same-answer : (p : Open k) → answer p s O.≈ answer p (B.chosen k code)
  same-answer p = O.join (O.identical (naturality s p O.star))
    (O.join (same-term (run p O.star)) (O.identical (sym (naturality (B.chosen k code) p O.star))))

-- A raw implementation need only pass the k equations, with no index
-- supplied in advance. Recover the old finite service without changing
-- its program or adding any calls to it.
module Capacity (w : Fin (suc m) → Word) (p : Open k)
                (s : Fin (suc m) → O.Sub k 0)
                (h : ∀ i → Guarded (s i))
                (ambient : ∀ i → O.image (s i) O.≈ O.z)
                (correct : ∀ i → answer p (s i) O.≈ write (w i)) where
  module Row (i : Fin (suc m)) = Recovery (s i) (h i) (ambient i)
  module Binary = B.Binary w k

  service : Binary.Service
  service = record
    { program = p
    ; early-code = Row.code
    ; delivers = λ i → O.join (O.back (Row.same-answer i p)) (correct i)
    }

  minimum : Injective w → suc m ≤ power k
  minimum distinct = Binary.minimum distinct service
