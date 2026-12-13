{-# OPTIONS --safe --without-K #-}

module OriginClient where

open import CompositionBridge
open import CompositionClient using (here; family; module Example)
import RoutesClient as U

open Example using (S; Ω; T₀; L₀; R₀; Γ; F)
open Rules S Ω T₀ L₀ R₀

-- Competitor A. Extend only the evidence slot with composable conversions
-- for the same Unit computation. Parameter typings and allowed context maps
-- still come from the original mixed calculus D. No general symmetry of
-- arbitrary typing derivations, no reindexing by unverified images.
--
-- LambdaUnit uses Pi and application to encode contextual parameters.
-- The concrete port below uses only the existing predicate variable F.
-- No arrow-valued predicate, object function or new evidence term is built.
private
  variable
    X Y : Set
    Ξ : Context X
    Θ : Context Y

data Chain {V : Set} (ctx : Context V) : Tm V → Tm V → Set₁ where
  forth : ∀ {p b g} → D ctx p (family unit-type) → D ctx b (app p unit) →
          D ctx g (family (app p unit)) →
          Chain ctx (app g (U.w p b)) (app g b)
  back : ∀ {p b g} → D ctx p (family unit-type) → D ctx b (app p unit) →
         D ctx g (family (app p unit)) →
         Chain ctx (app g b) (app g (U.w p b))
  link : ∀ {A B C} → Chain ctx A B → Chain ctx B C → Chain ctx A C

-- The forward link on a D-typed input is already available.
original : ∀ {p b g d} → D Ξ p (family unit-type) → D Ξ b (app p unit) →
           D Ξ g (family (app p unit)) →
           D Ξ d (app g (U.w p b)) → D Ξ d (app g b)
original = U.step

-- A receipt retains the same raw evidence d throughout the entire chain.
-- Its target is a judgment of this extended protocol, not of D alone.
data Receipt {V : Set} (ctx : Context V) (d : Tm V) : Tm V → Set₁ where
  deliver : ∀ {A B} → Chain ctx A B → D ctx d A → Receipt ctx d B

move : ∀ {σ A B} → Map Ξ Θ σ → Chain Ξ A B →
       Chain Θ (substitute σ A) (substitute σ B)
move h (forth p b g) = forth (reindex h p) (reindex h b) (reindex h g)
move h (back p b g) = back (reindex h p) (reindex h b) (reindex h g)
move h (link k l) = link (move h k) (move h l)

along : ∀ {σ d B} → Map Ξ Θ σ → Receipt Ξ d B →
        Receipt Θ (substitute σ d) (substitute σ B)
along h (deliver k d) = deliver (move h k) (reindex h d)

A = app F U.middle
B = app F U.b

-- Prepared before any input has been supplied.
outward : Chain Γ A B
outward = forth U.p-typed U.b-typed U.f-typed

prepared : Chain Γ B A
prepared = back U.p-typed U.b-typed U.f-typed

-- Arbitrary later instance and independently supplied open evidence.
-- The same prepared derivation can be used repeatedly.
later : ∀ {σ d} → Map Γ Ξ σ → D Ξ d (substitute σ B) →
        Receipt Ξ d (substitute σ A)
later h = deliver (move h prepared)

-- Match the two concrete contexts of ReverseClient. Both trips
-- already have the initial variable as subject without a beta step.
ΔA = extend-context Γ A
ΔB = extend-context Γ B

weaken-port : ∀ {C} → Map Γ (extend-context Γ C) (λ x → var (free x))
weaken-port bound = varD (free bound)
weaken-port (free bound) = varD (free (free bound))
weaken-port (free (free bound)) = varD (free (free (free bound)))
weaken-port (free (free (free ())))

reverse : Receipt ΔB here (weaken A)
reverse = later weaken-port (varD bound)

-- Literal stock input typing succeeds. The same variable cannot have
-- the requested output typing by the unextended stock typing rules.
stock-input : S ⊢ ΔB ∶ here ∶ weaken B
stock-input = type-variable bound

stock-fails : S ⊢ ΔB ∶ here ∶ weaken A → Empty
stock-fails ()

left-trip : Receipt ΔA here (weaken A)
left-trip = deliver (move weaken-port (link outward prepared)) (varD bound)

right-trip : Receipt ΔB here (weaken B)
right-trip = deliver (move weaken-port (link prepared outward)) (varD bound)
