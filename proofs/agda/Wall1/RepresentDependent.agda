{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentDependent where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_; same; via; back; stock)
open import Wall1.TransportCongruence using (by-eq; apps; ren; move)
open import Wall1.FunIndexClosedSyntax using (Context; _▻_; slot; family)
open import Wall1.CompositionSyntax using (one; here; up; drop; under)
open import Wall1.FunIndexBackendClients using (Agree; sub)
import Wall1.FunIndexClosedSyntax as L
import Wall1.CompositionSyntax as C
import Wall1.SpecializeDiamond as S

open import Wall1.ProjectOld using (Old)
open import Wall1.ProjectStep using (R)
open import Wall1.FunIndexBackend using (C)
open import Wall1.RepresentSyntax using (Erase; functional; old)
import Wall1.RepresentSyntax as H
import Wall1.RepresentSub as U
import Wall1.RepresentDependentMaps as O
import Wall1.ConsumerSyntax as K

private variable
  V W Z : Set
  Γ : Context V
  Δ : Context W
  Θ : Context Z
  A B t u x y i j a b c T f r M : KTm V
  D E : KTm (Lift V)
  σ τ : Sub V W

-- Typing by representatives. Contexts here store the chosen old
-- declarations. Der checks the representative and its type in the
-- earlier small-object upper bound. It does not validate the internal
-- type of each eliminated operation. The rules below give sufficient
-- constructors with separately typed premises.
data Form {V : Set} (Γ : Context V) (A : KTm V) : Set₁ where
  form : ∀ {a} → Erase A a → L.Form Γ a → Form Γ A

data Der {V : Set} (Γ : Context V) (t A : KTm V) : Set₁ where
  der : ∀ {x a} → Erase t x → Erase A a → L.Der Γ x a → Der Γ t A

data Maps {V W : Set} (Γ : Context V) (Δ : Context W) (σ : Sub V W) : Set₁ where
  maps : ∀ {τ} → U.Maps σ τ → L.Maps Γ Δ τ → Maps Γ Δ σ

-- No proof irrelevance and no chosen reduction strategy are needed.
formation : Form Γ A → Erase A a → L.Form Γ a
formation (form p d) q = L.conv d (functional p q)

typed : Der Γ t A → Erase t x → Erase A a → L.Der Γ x a
typed (der p h d) q k = L.conv (L.term d (functional p q)) (functional h k)

assigned : Maps Γ Δ σ → U.Maps σ τ → L.Maps Γ Δ τ
assigned (maps p d) q = O.congr d (U.choices p q)

-- Reindex both the term and its *dependent type*, including
-- changes of the designated family at the generic Unit input.
cut-form : Form Γ A → Maps Γ Δ σ → Form Δ (subst σ A)
cut-form (form p d) (maps h m) = form (U.plug h p) (L.cut d m)

cut : Der Γ t A → Maps Γ Δ σ → Der Δ (subst σ t) (subst σ A)
cut (der p q d) (maps h m) = der (U.plug h p) (U.plug h q) (L.cut d m)

compose : ∀ {ρ : Sub W Z} → Maps Γ Δ σ → Maps Δ Θ ρ → Maps Γ Θ (ρ ∘s σ)
compose (maps p m) (maps q n) = maps (U.compose q p) (O.compose m n)

identity : Maps Γ Γ id-sub
identity = maps {τ = id-sub} (λ _ → H.var) O.identity

-- Choose a binder domain using the formation witness.
bind : ∀ {V} {Γ : Context V} {A} → Form Γ A → Context (Lift V)
bind {Γ = Γ} (form {a} _ _) = Γ ▻ a

body : (p q : Form Γ A) → Der (bind p) t D → Der (bind q) t D
body (form p _) (form q _) (der h k d) = der h k (O.body (functional p q) d)

codomain : (p q : Form Γ A) → Form (bind p) D → Form (bind q) D
codomain (form p _) (form q _) (form h d) = form h (O.codomain (functional p q) d)

lift : (m : Maps Γ Δ σ) (p : Form Γ A) (q : Form Δ (subst σ A)) →
       Maps (bind p) (bind q) (lift-sub σ)
lift (maps h m) (form p _) (form q _) =
  maps (U.lift h) (O.lift m (functional (U.plug h p) q))

private
  single : Erase t x → U.Maps (one t) (one x)
  single p bound = p
  single p (free i) = H.var

insert : (p : Form Γ A) → Der Γ x A → Maps (bind p) Γ (one x)
insert (form p _) (der h q d) = maps (single h) (O.insert (L.conv d (functional q p)))

instantiate : (p : Form Γ A) → Der (bind p) t D → Der Γ x A →
              Der Γ (C.cut x t) (C.cut x D)
instantiate p d e = cut d (insert p e)

-- Basic rules, with the representation of the type chosen afresh
-- at each premise. Different choices agree at dependent use sites.
unit : Form Γ k-unit-ty
unit = form H.unit L.unit

at : Old (family Γ) → Der Γ i k-unit-ty → Form Γ (k-app (family Γ) i)
at h (der p H.unit d) = form (H.app (H.identity h) p) (L.at d)

pi : (p : Form Γ A) → Form (bind p) D → Form Γ (k-pi A D)
pi (form p d) (form q e) = form (H.pi p q) (L.pi d e)

sig : (p : Form Γ A) → Form (bind p) D → Form Γ (k-sigma A D)
sig (form p d) (form q e) = form (H.sig p q) (L.sig d e)

var : ∀ {i} → slot Γ i A → Old A → Der Γ (k-var i) A
var h p = der H.var (H.identity p) (L.var h)

point : Der Γ k-unit k-unit-ty
point = der H.point H.unit L.point

lam : (p : Form Γ A) → Der (bind p) t D → Der Γ (k-lam A t) (k-pi A D)
lam (form p d) (der h k e) = der (H.lam p h) (H.pi p k) (L.lam d e)

app : Der Γ f (k-pi A D) → Der Γ x A → Der Γ (k-app f x) (C.cut x D)
app (der h (H.pi p q) d) (der k r e) = der (H.app h k) (U.plug (single k) q)
  (L.app d (L.conv e (functional r p)))

pair : Form Γ (k-sigma A D) → Der Γ x A → Der Γ y (C.cut x D) →
       Der Γ (k-pair (k-sigma A D) x y) (k-sigma A D)
pair (form p@(H.sig h k) d) (der a r e) (der b s f) =
  der (H.pair p a b) p (L.pair d (L.conv e (functional r h))
    (L.conv f (functional s (U.plug (single a) k))))

first : Der Γ t (k-sigma A D) → Der Γ (k-fst t) A
first (der h (H.sig p _) d) = der (H.first h) p (L.first d)

second : Der Γ t (k-sigma A D) → Der Γ (k-snd t) (C.cut (k-fst t) D)
second (der h (H.sig _ p) d) = der (H.second h) (U.plug (single (H.first h)) p) (L.second d)

-- The motive can contain further certified calls.
use : Erase M a → Der Γ t (k-app M k-unit) → Der Γ i k-unit-ty →
      Der Γ (K.use M t i) (k-app M i)
use p (der h k d) (der q H.unit e) =
  der (H.app (H.app (H.app (H.global tt) p) h) q) (H.app p q)
    (L.use _ (L.conv d (functional k (H.app p H.point))) e)

along : Erase D E → Der Γ i k-unit-ty → Der Γ j k-unit-ty →
        Der Γ t (C.cut i D) → Der Γ t (C.cut j D)
along {E = E} p (der h H.unit d) (der k H.unit e) (der q r f) =
  der q (U.plug (single k) p) (L.along E d e
    (L.conv f (functional r (U.plug (single h) p))))

reset : Der Γ t A → Der Γ (R k-unit t) A
reset (der p q d) = der (U.at-point p) q d

read : Der Γ r k-unit-ty → Der Γ x A → Der Γ y A → Der Γ (R r (C A r x y)) A
read (der h _ _) (der p q d) (der k _ _) = der (U.reader q h p k) q d

-- Reduction preserves the represented judgment. Joining a different
-- term or type also suffices if the new presentation is certified.
open import Wall1.ProjectStep using (Steps; Join)
open import Wall1.RepresentStep using (follow*)
open import Wall1.RepresentSound using (reflect)
import Wall1.ProjectOld as P
open import Wall1.ReflectBackend using (_×_)

preserve : Der Γ t A → Steps t u → Steps A B → Der Γ u B
preserve (der p q d) s z with follow* p s | follow* q z
... | _ , h , e | _ , k , f = der h k (L.conv (L.term d e) f)

convert : Der Γ t A → Erase u x → Erase B b → Join t u → Join A B → Der Γ u B
convert (der p q d) h k e f = der h k (L.conv (L.term d (reflect p h e)) (reflect q k f))

-- Lookup under a binder includes stock-convertible types. Although
-- a declaration is old, such a type might contain an erased R.
-- A coverage witness selects an old generator for each lookup.
Covered : Context V → Set
Covered Γ = ∀ {i T} → slot Γ i T → Σ _ λ A → Old A × slot Γ i A × (T ≈ A)

under-binder : Covered Γ → Old A → Covered (Γ ▻ A)
under-binder {A = A} _ p {bound} h =
  up A , P.weaken free A p , S.same , back (stock h)
under-binder d _ {free i} (T , p , h) with d p
... | B , k , b , e = up B , P.weaken free B k , (_ , b , S.same) ,
  via (back (stock h)) (ren free e)

-- A check of the actual mixed images at the old generators is enough.
-- The assignment can replace the distinguished family too.
Slots : Context V → Context W → Sub V W → Set₁
Slots Γ Δ σ = ∀ {i A} → slot Γ i A → Old A → Der Δ (σ i) (subst σ A)

assign : Covered Γ → Old (family Γ) → U.Maps σ τ →
         Form (Δ ▻ k-unit-ty) (L.test Γ σ) → Slots Γ Δ σ → Maps Γ Δ σ
assign {Γ = Γ} {σ = σ} {τ} {Δ} c p h d g = maps h (L.assign
  (formation d (H.app (U.raising free (U.plug h (H.identity {t = family Γ} p))) H.var)) at-slot)
  where
  at-slot : ∀ {i T} → slot Γ i T → L.Der Δ (τ i) (subst τ T)
  at-slot {i} l with c l
  ... | A , k , a , e = L.conv (typed (g a k) (h i) (U.plug h (H.identity {t = A} k))) (move τ (back e))

slots : Maps Γ Δ σ → Slots Γ Δ σ
slots (maps h (L.assign _ f)) {i} {A} l p = der (h i) (U.plug h (H.identity {t = A} p)) (f l)

test : Old (family Γ) → Maps Γ Δ σ → Form (Δ ▻ k-unit-ty) (L.test Γ σ)
test {Γ = Γ} p (maps h (L.assign d _)) =
  form (H.app (U.raising free (U.plug h (H.identity {t = family Γ} p))) H.var) d
