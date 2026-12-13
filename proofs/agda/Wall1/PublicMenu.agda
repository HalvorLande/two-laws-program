{-# OPTIONS --safe --without-K #-}

module Wall1.PublicMenu where

-- Exact scope of information obtained by testing fixed proposals.
-- The queries need not enumerate the entire menu. Each can expose
-- a different view, and there need not be one globally hidden pair.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; _⊎_; inl; inr; cong; trans; sym; subst; Iso; iso-to-inj)
open Iso
open import Wall1.Reconciliation using (module Pair)

module Menu {X Y Q V : Set} (offer : Q → Iso X Y) (view : Q → Y → V) where
  open Pair X Y
  PolicyType = Y → Link → Set

  -- An exact verdict on each named proposal must be constant on
  -- indistinguishable inputs for THAT query. Both directions follow by
  -- symmetry, but no equality of permission proofs is assumed.
  Reads : PolicyType → Set
  Reads A = (q : Q) (y z : Y) → view q y ≡ view q z → A y (offer q) → A z (offer q)

  record Public (A : PolicyType) : Set₁ where
    field
      answer : Q → V → Set
      sound : (q : Q) (y : Y) → answer q (view q y) → A y (offer q)
      complete : (q : Q) (y : Y) → A y (offer q) → answer q (view q y)

    reads : Reads A
    reads q y z p a = sound q z (subst (answer q) p (complete q y a))

  -- Semantic factorization. A witness to a possible hidden state
  -- need not be locally searchable. For executable finite verdicts
  -- one can also work with supplied representatives of actual views.
  factor : (A : PolicyType) → Reads A → Public A
  factor A h = record
    { answer = λ q v → Σ Y (λ y → (view q y ≡ v) × A y (offer q))
    ; sound = λ q z → λ { (y , p , ok) → h q y z p ok }
    ; complete = λ q y ok → y , refl , ok }

  -- Pull the unknown mark back through the named matching. Every
  -- covariant decision is a predicate on this one SOURCE position.
  role : Link → Y → X
  role = from

  module Reduce (A : PolicyType) (cov : Policy.Covariant A) where
    Row : X → Set
    Row u = Σ Link (λ f → A (to f u) f)

    encode : ∀ y f → A y f → Row (role f y)
    encode y f ok = f , subst (λ t → A t f) (sym (to-from f y)) ok

    decode : ∀ y g → Row (role g y) → A y g
    decode y g (f , ok) = subst (λ t → A t g)
      (trans (post-square f g (from g y)) (to-from g y))
      (cov (post f g) (to f (from g y)) f g (post-square f g) ok)

  -- The graph has one vertex for each source position. Pull each pair
  -- of indistinguishable target states back along its OWN fixed offer.
  data Walk : X → X → Set where
    stay : ∀ {u} → Walk u u
    edge : (q : Q) (y z : Y) → view q y ≡ view q z →
           Walk (role (offer q) y) (role (offer q) z)
    join : ∀ {u v w} → Walk u v → Walk v w → Walk u w

  back : ∀ {u v} → Walk u v → Walk v u
  back stay = stay
  back (edge q y z p) = edge q z y (sym p)
  back (join a b) = join (back b) (back a)

  Connected : Set
  Connected = (u v : X) → Walk u v

  module Transfer (A : PolicyType) (cov : Policy.Covariant A) (reads : Reads A) where
    open Reduce A cov

    follow : ∀ {u v} → Walk u v → Row u → Row v
    follow stay ok = ok
    follow (edge q y z p) ok =
      encode z (offer q) (reads q y z p (decode y (offer q) ok))
    follow (join a b) ok = follow b (follow a ok)

    replay : (y : Y) (f : Link) → A y f → (z : Y) (g : Link) →
             Walk (role f y) (role g z) → A z g
    replay y f ok z g w = decode z g (follow w (encode y f ok))

    full : Connected → Policy.Available A → (z : Y) (g : Link) → A z g
    full c (y , f , ok) z g = replay y f ok z g (c _ _)

    blind : Connected → Policy.Blind A
    blind c y z f ok = full c (y , f , ok) z f

  -- Sharp converse, even in the absence of finite graph search.
  -- Every connected component is itself a candidate policy.
  module Component (u : X) where
    permit : PolicyType
    permit y f = Walk u (role f y)

    covariant : Policy.Covariant permit
    covariant b y f g sq ok = subst (Walk u)
      (iso-to-inj g (trans (sym (sq (from f y)))
        (trans (cong (to b) (to-from f y)) (sym (to-from g (to b y)))))) ok

    reads : Reads permit
    reads q y z p ok = join ok (edge q y z p)

    witness : (f : Link) → permit (to f u) f
    witness f = subst (Walk u) (sym (from-to f u)) stay

    nonempty : Link → Policy.Available permit
    nonempty f = to f u , f , witness f

    reached : (v : X) (f : Link) → permit (to f v) f → Walk u v
    reached v f = subst (Walk u) (from-to f v)

    gets-mark : (x : X) (y : Y) → Policy.At.Split permit x y → Walk u x
    gets-mark x y s = subst (Walk u)
      (trans (sym (cong (from (fst meet)) hits)) (from-to (fst meet) x)) (snd meet)
      where open Policy.At.Split s

  -- Exact entailment for one actual approval. A required permission
  -- follows for ALL compatible policies iff there is a graph walk.
  Entails : (y : Y) (f : Link) (z : Y) (g : Link) → Set₁
  Entails y f z g = (A : PolicyType) → Policy.Covariant A → Reads A → A y f → A z g

  sufficient : ∀ y f z g → Walk (role f y) (role g z) → Entails y f z g
  sufficient y f z g w A cov h ok = Transfer.replay A cov h y f ok z g w

  necessary : ∀ y f z g → Entails y f z g → Walk (role f y) (role g z)
  necessary y f z g force = force permit covariant reads stay
    where open Component (role f y)

  ForcesFull : Set₁
  ForcesFull = (A : PolicyType) → Policy.Covariant A → Reads A →
               Policy.Available A → (y : Y) (g : Link) → A y g

  connected-full : Connected → ForcesFull
  connected-full c A cov h = Transfer.full A cov h c

  full-connected : Link → ForcesFull → Connected
  full-connected f all u v =
    reached v f (all permit covariant reads (nonempty f) (to f v) f)
    where open Component u

  -- The same graph criterion controls the UNIVERSAL GUARANTEE of a
  -- split at fixed endpoints. An individual disconnected policy might
  -- still produce both comparisons.
  ForcesSplit : X → Y → Set₁
  ForcesSplit x y = (A : PolicyType) → Policy.Covariant A → Reads A →
                    Policy.Available A → Policy.At.Split A x y

  connected-split : Connected →
      ((s t : Y) → Σ (Iso Y Y) (λ b → to b s ≡ t)) →
      (x : X) (y v : Y) → ¬ (v ≡ y) → ForcesSplit x y
  connected-split c reach x y v ne A cov h a =
    Policy.At.force A x y cov (Transfer.blind A cov h c) a reach v ne

  split-connected : Link → (x : X) (y : Y) → ForcesSplit x y → Connected
  split-connected f x y all u v = join (to-x u) (back (to-x v))
    where
    to-x : (s : X) → Walk s x
    to-x s = gets-mark x y (all permit covariant reads (nonempty f))
      where open Component s

  -- Sufficient coverage for a single pair of indistinguishable
  -- target states. Only the ability to address pairs matters.
  one-pair : (y z : Y) → ((q : Q) → view q y ≡ view q z) →
    ((u v : X) → (u ≡ v) ⊎
      Σ Q (λ q → (to (offer q) u ≡ y) × (to (offer q) v ≡ z))) → Connected
  one-pair y z hidden cover u v with cover u v
  ... | inl refl = stay
  ... | inr (q , p , t) = subst (Walk u) right
      (subst (λ s → Walk s (from f z)) left (edge q y z (hidden q)))
    where
    f = offer q
    left = trans (sym (cong (from f) p)) (from-to f u)
    right = trans (sym (cong (from f) t)) (from-to f v)
