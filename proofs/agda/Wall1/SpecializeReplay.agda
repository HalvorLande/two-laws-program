{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeReplay where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _-_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps
open import Wall1.SpecializeChain
import Wall1.CompositionSyntax as C
open EqContract using (ty)

private variable
  V W Z : Set
  a b c p q : KTm V
  x y : Atom V
  xs ys : List (Atom V)

data Each {A : Set} (F : A → Set) : List A → Set where
  nil : Each F []
  cons : ∀ {x xs} → F x → Each F xs → Each F (x ∷ xs)

merge : {A : Set} {F : A → Set} {xs ys : List A} →
        Each F xs → Each F ys → Each F (xs ++ ys)
merge nil k = k
merge (cons e u) k = cons e (merge u k)

finish : KTm V → KTm V → KTm V
finish a b = drop (depth a - depth b) a

exact-end : (i : Image a) (j : Image b) → Trace a xs b → finish (nf i) (nf j) ≡ nf j
exact-end i j h rewrite length i j h = unique (halt r) (normal j) (via (back (ends r)) (correct j))
  where
  r = read (normal i) (change (back (correct i)) h)

record Clean (x : Atom V) : Set where
  constructor clean
  field
    first-nf : Normal (motive x)
    second-nf : Normal (base x)

canonical : Reissue x y → Clean y
canonical (issue p m refl) = clean (normal p) (normal m)

already : Clean x → Reissue x y → x ≡ y
already {x = x} (clean p b) (issue i j refl) =
  cong₂ atom (unique p (normal i) (correct i)) (unique b (normal j) (correct j))

-- One fixed context, one type up to stock conversion, one fixed origin.
-- Check must test genuine authority, context, grants and any transport
-- obligations on an actual single reissued instance. It is a parameter.
-- The semantics permits conversion of endpoints and matching cuts only.
module Policy {V : Set} (T : KTm V) (Check : Atom V → Set) where
  record Ready (x : Atom V) : Set where
    constructor ready
    field
      parameters : Clean x
      type-ok : ty (claim x) ≈ T
      verified : Check x
  open Ready public

  data Run : KTm V → KTm V → Set where
    stock : ∀ {a b} → a ≈ b → Run a b
    unit : ∀ x → Ready x → Run (source x) (base x)
    chain : ∀ {a b c} → Run a b → Run b c → Run a c

  -- Universal property of the experimental rules, including the
  -- existential choice of all intermediate terms and cut positions.
  fold : (Q : KTm V → KTm V → Set) →
    (∀ {a b} → a ≈ b → Q a b) →
    (∀ x → Ready x → Q (source x) (base x)) →
    (∀ {a b c} → Q a b → Q b c → Q a c) →
    ∀ {a b} → Run a b → Q a b
  fold Q s u k (stock e) = s e
  fold Q s u k (unit x e) = u x e
  fold Q s u k (chain r t) = k (fold Q s u k r) (fold Q s u k t)

  record Program (a b : KTm V) : Set where
    constructor program
    field
      list : List (Atom V)
      order : Trace a list b
      accepts : Each Ready list
  open Program public

  flatten : {a b : KTm V} → Run a b → Program a b
  flatten = fold Program (λ e → program [] (end e) nil)
    (λ x h → program (x ∷ []) (link same (end same)) (cons h nil))
    (λ r t → program _ (cut (order r) (order t)) (merge (accepts r) (accepts t)))

  execute : {a b : KTm V} → Program a b → Run a b
  execute (program [] (end e) nil) = stock e
  execute (program (x ∷ xs) (link e t) (cons h k)) =
    chain (stock e) (chain (unit x h) (execute (program xs t k)))

  literal-list : {xs ys : List (Atom V)} → Each Ready xs → Reissues xs ys → xs ≡ ys
  literal-list nil none = refl
  literal-list (cons h s) (next e t) = cong₂ _∷_ (already (parameters h) e) (literal-list s t)

  forced : {a b : KTm V} (i : Image a) (j : Image b) (r : Program a b) →
           list r ≡ decode (nf i) (nf j)
  forced i j r = literal-list (accepts r) (recover i j (order r))

  record Test (a b : KTm V) : Set where
    constructor checked
    field
      reached : finish a b ≡ b
      passed : Each Ready (decode a b)
  open Test public

  necessary : {a b : KTm V} (i : Image a) (j : Image b) →
              Run a b → Test (nf i) (nf j)
  necessary i j h = checked (exact-end i j (order r)) (convert (forced i j r) (accepts r))
    where
    r = flatten h
    convert : ∀ {s t} → s ≡ t → Each Ready s → Each Ready t
    convert refl a = a

  -- Stop exactly at the supplied target. A new map may itself place
  -- another reducible constructor call at the old method.
  private
    walk : (n : Nat) (a : KTm V) → Each Ready (take n a) → Run a (drop n a)
    walk zero a _ = stock same
    walk (suc n) a h with face a
    ... | miss = stock same
    ... | hit p m with h
    ...   | cons e k = chain (unit (atom p m) e) (walk n m k)

  sufficient : {a b : KTm V} (i : Image a) (j : Image b) →
               Test (nf i) (nf j) → Run a b
  sufficient i j h = chain (stock (correct i))
    (chain (walk (depth (nf i) - depth (nf j)) (nf i) (passed h))
           (stock (via (by-eq (reached h)) (back (correct j)))))

  -- Specialize a verified run. Demand a new one-step check at each
  -- required normalized image. No closure of the authority is assumed.
  module To {W : Set} (σ : Sub V W) (a b : KTm V) (old : Run a b)
            (i : Image (subst σ a)) (j : Image (subst σ b)) where
    history = flatten old
    specialized = push σ (order history)
    reissue = recover i j specialized
    end-ok = exact-end i j specialized
    preserve-length = length i j specialized

-- New policy after any map. The source of the trace may come from a
-- different profile. A fresh request does not vouch for its history.
replay : {T : KTm V} {Check : Atom V → Set} {a b : KTm V} {xs : List (Atom V)} →
  (i : Image a) (j : Image b) → Trace a xs b →
  Each (Policy.Ready T Check) (decode (nf i) (nf j)) → Policy.Run T Check a b
replay {T = T} {Check} i j h ok =
  Policy.sufficient T Check i j (Policy.checked (exact-end i j h) ok)
