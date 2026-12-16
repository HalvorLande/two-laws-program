{-# OPTIONS --safe --without-K #-}

-- In the direct model both codes decode to the same two values.
-- Return preserves the payload. A fresh earlier parameter b : U
-- may still vary, and a chosen program must be stored before a : U
-- is supplied. No extensionality or uniqueness of tags is assumed.
module Wall1.ReturnCodes where

open import Wall1.ReturnSyntax
open import Wall1.ReturnModel
open import Wall1.ReturnSound
open import Wall1.ReturnBoundary using (x; Γ; m; P; direct-works; bad)
open import Agda.Builtin.Sigma using (Σ) renaming (_,_ to pack)

-- This rule operates uniformly on the underlying values and retains
-- every seed. Its computation is literal. Reindexing composes as usual.
payload : Bool → Bool → Bool
payload z a = a

retains : ∀ z a → payload z (step direct a z) ≡ a
retains _ _ = refl

model : ∀ {Ξ Δ e A} → Der direct Ξ Δ e A → ∀ μ ρ →
        Check.Real direct Ξ μ → Check.Live direct μ Δ ρ → El direct (Eval.val direct μ ρ A)
model = Sound.sound direct

-- Each of these two clients separately admits a one-slot answer.
-- For a shared reader the tag of the second must depend on b. The
-- lower bound even permits the first tag to depend on b, provided
-- the reader sees only the code and a, never b directly.
record Reader (C : Set) : Set where
  field
    keep replace : Bool → C
    read : C → Bool → Bool
    identity : ∀ b a → read (keep b) a ≡ a
    constant : ∀ b a → read (replace b) a ≡ b

module Count {C : Set} (r : Reader C) where
  open Reader r
  lo id hi : C
  lo = replace false
  id = keep false
  hi = replace true

  separate : ∀ c d a b e → read c a ≡ b → read d a ≡ e → ¬ (b ≡ e) → ¬ (c ≡ d)
  separate c d a b e l h k refl = k (trans (sym l) h)

  left : ¬ (lo ≡ id)
  left = separate lo id true false true (constant false true) (identity false true) (λ ())

  right : ¬ (id ≡ hi)
  right = separate id hi false false true (identity false false) (constant true false) (λ ())

  ends : ¬ (lo ≡ hi)
  ends = separate lo hi false false true (constant false false) (constant true false) (λ ())

private
  two : ∀ (a b c : Bool) → ¬ (a ≡ b) → ¬ (b ≡ c) → ¬ (a ≡ c) → ⊥
  two false false _ f g h = f refl
  two true true _ f g h = f refl
  two false true false f g h = h refl
  two false true true f g h = g refl
  two true false true f g h = h refl
  two true false false f g h = g refl

no-reader : ¬ Reader Bool
no-reader r = two lo id hi left right ends
  where open Count r

-- A candidate *single* type may depend on old parameters, but both
-- decodings are Bool. It cannot encode even the two projection arms.
-- An object function type U → U with abstraction, substitution and
-- application beta would in particular implement these arms.
Decode : Bool → Set
Decode _ = Bool

no-code : ¬ Σ Bool (λ c → Reader (Decode c))
no-code (pack _ r) = no-reader r

-- The external optimum. No claim that Tag is a primitive type of
-- the four-rule language. It covers all monotone unary bit tables.
data Tag : Set where
  zeroes copy ones : Tag

table : Tag → Bool → Bool
table zeroes a = false
table copy a = a
table ones a = true

optimal : Reader Tag
Reader.keep optimal b = copy
Reader.replace optimal false = zeroes
Reader.replace optimal true = ones
Reader.read optimal = table
Reader.identity optimal b a = refl
Reader.constant optimal false a = refl
Reader.constant optimal true a = refl

complete : ∀ (f : Bool → Bool) → f false ≤ f true → Σ Tag (λ c → ∀ a → table c a ≡ f a)
complete f h with f false in a | f true in b | h
... | false | false | _ = pack zeroes (λ { false → sym a ; true → sym b })
... | false | true | _ = pack copy (λ { false → sym a ; true → sym b })
... | true | true | _ = pack ones (λ { false → sym a ; true → sym b })
