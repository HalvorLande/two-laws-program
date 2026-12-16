{-# OPTIONS --safe --without-K #-}

-- A proof-relevant logical relation on the actual KTm syntax.
-- A dependent codomain may choose its relation from both its argument
-- and the proof that the argument belongs to the domain relation.
module Wall1.FunIndexClosedRelation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_; via; same; forward; back)
open import Wall1.TransportCongruence using (move; apps; by-eq; respect)
open import Wall1.FunIndexClosedHead using (Form; Head; parts; sides; disjoint; plug; beta)
import Wall1.FunIndexClosedHead as H
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

-- Tm ranges over a context with one family and an arbitrary set I
-- of available payloads. No extra constant at Unit is interpreted.
data Name (I : Set) : Set where
  P : Name I
  atom : I → Name I

module At (I : Set) where
  Tm = KTm (Name I)
  Body = KTm (Lift (Name I))
  Pred = Tm → Set

  private variable
    t u A B : Tm
    D E : Body
    X Y : Pred

  Index : Pred
  Index t = t ≈ k-unit

  Payload : Pred
  Payload t = Σ I (λ i → t ≈ k-var (atom i))

  Function : (X : Pred) → ((a : Tm) → X a → Pred) → Pred
  Function X Y f = ∀ a (x : X a) → Y a x (k-app f a)

  Product : (X : Pred) → ((a : Tm) → X a → Pred) → Pred
  Product X Y t = Σ Tm (λ a → Σ (X a) (λ x → Σ Tm (λ b → Σ (Y a x b)
      (λ _ → Σ Tm (λ D → t ≈ k-pair D a b)))))

  data Ty (T : Tm) : Pred → Set₁ where
    unit : T ≈ k-unit-ty → Ty T Index
    fibre : ∀ {i} → T ≈ k-app (k-var P) i → Ty T Payload
    fn : ∀ {A D X Y} → T ≈ k-pi A D → Ty A X →
         (∀ a (x : X a) → Ty (C.cut a D) (Y a x)) → Ty T (Function X Y)
    pair : ∀ {A D X Y} → T ≈ k-sigma A D → Ty A X →
           (∀ a (x : X a) → Ty (C.cut a D) (Y a x)) → Ty T (Product X Y)

  retype : A ≈ B → Ty A X → Ty B X
  retype h (unit d) = unit (via (back h) d)
  retype h (fibre d) = fibre (via (back h) d)
  retype h (fn d a b) = fn (via (back h) d) a b
  retype h (pair d a b) = pair (via (back h) d) a b

  -- Conversion closure of each interpretation. Product witnesses
  -- retain the original coordinates, even after a change of syntax.
  shift : Ty A X → t ≈ u → X t → X u
  shift (unit _) e x = via (back e) x
  shift (fibre _) e (i , x) = i , via (back e) x
  shift (fn _ _ k) e g = λ a x → shift (k a x) (apps e same) (g a x)
  shift (pair _ _ _) e (a , x , b , y , D , q) =
    a , x , b , y , D , via (back e) q

  record Match (X Y : Pred) : Set where
    constructor both
    field
      go : ∀ {t} → X t → Y t
      rev : ∀ {t} → Y t → X t
  open Match public

  private
    form : Ty A X → Form
    form (unit _) = H.unit
    form (fibre _) = H.data′
    form (fn _ _ _) = H.arr
    form (pair _ _ _) = H.prod

    reveal : (d : Ty A X) → Σ Tm (λ T → Σ (A ≈ T) (λ _ → Head (form d) T))
    reveal (unit h) = _ , h , H.point
    reveal (fibre h) = _ , h , H.fam
    reveal (fn h _ _) = _ , h , H.fn
    reveal (pair h _ _) = _ , h , H.pair

    shapes : (r : Ty A X) (s : Ty B Y) → A ≈ B → form r ≡ form s
    shapes r s e with reveal r | reveal s
    ... | _ , a , h | _ , b , k = disjoint h k (via (back a) (via e b))

  -- Pointwise equivalence suffices. No equality of relations, no
  -- proof irrelevance and no unique choice of a codomain are assumed.
  mutual
    align : Ty A X → Ty B Y → A ≈ B → Match X Y
    align r s e = compare r s e (shapes r s e)

    compare : (r : Ty A X) (s : Ty B Y) → A ≈ B → form r ≡ form s → Match X Y
    compare (unit _) (unit _) _ refl = both id id
    compare (fibre _) (fibre _) _ refl = both id id
    compare (fn h r p) (fn k s q) e refl with parts (via (back h) (via e k))
    ... | d , c = both
      (λ f a y → go (align (p a (rev (align r s d) y)) (q a y) (move (C.one a) c))
                    (f a (rev (align r s d) y)))
      (λ g a x → rev (align (p a x) (q a (go (align r s d) x)) (move (C.one a) c))
                     (g a (go (align r s d) x)))
    compare (pair h r p) (pair k s q) e refl with sides (via (back h) (via e k))
    ... | d , c = both
      (λ { (a , x , b , y , D , z) → a , go (align r s d) x , b ,
          go (align (p a x) (q a (go (align r s d) x)) (move (C.one a) c)) y , D , z })
      (λ { (a , x , b , y , D , z) → a , rev (align r s d) x , b ,
          rev (align (p a (rev (align r s d) x)) (q a x) (move (C.one a) c)) y , D , z })

  Small : Tm → Set₁
  Small A = Σ Pred (Ty A)

  Elem : Tm → Tm → Set₁
  Elem t A = Σ Pred (λ X → Σ (Ty A X) (λ _ → X t))

  change : A ≈ B → Elem t A → Elem t B
  change e (X , r , x) = X , retype e r , x

  convert : t ≈ u → Elem t A → Elem u A
  convert e (X , r , x) = X , r , shift r e x

  view : Ty A X → Elem t A → X t
  view r (_ , s , x) = go (align s r same) x

  -- The comparison at an arbitrary motive is usable because the
  -- index has already been shown equal to the point. This also works
  -- when the motive is a neutral term, not a syntactic lambda.
  use : ∀ M → Elem t (k-app M k-unit) → Elem u k-unit-ty →
        Elem (K.use M t u) (k-app M u)
  use {t} {u} M m i = convert (back computes) (change (apps same (back e)) m)
    where
    e : u ≈ k-unit
    e = view (unit same) i
    computes : K.use M t u ≈ t
    computes = via (apps same e) (forward (K.more (K.compute refl) K.done))

  -- The codomain relation at each argument is extracted from the
  -- derivation of the body itself. No simple shape annotation on the
  -- codomain or application is needed.
  lam : ∀ {b} → Small A → (∀ a → Elem a A → Elem (C.cut a b) (C.cut a D)) →
        Elem (k-lam A b) (k-pi A D)
  lam {A} {D} {b} (X , r) g = Function X Y′ , fn same r h , λ a x → shift (h a x)
    (back beta) (snd (snd (g a (X , r , x))))
    where
    Y′ : (a : Tm) → X a → Pred
    Y′ a x = fst (g a (X , r , x))
    h : ∀ a (x : X a) → Ty (C.cut a D) (Y′ a x)
    h a x = fst (snd (g a (X , r , x)))

  private
    expose : (r : Ty A X) → ∀ {j} → Head j A → form r ≡ j
    expose r h with reveal r
    ... | _ , a , k = disjoint k h (back a)

    apply : (r : Ty (k-pi A D) X) → form r ≡ H.arr →
            X t → Elem u A → Elem (k-app t u) (C.cut u D)
    apply {u = u} (fn e r p) refl f (_ , s , x) with parts e
    ... | d , c = change (back (move (C.one u) c))
      (_ , p u (go (align s r d) x) , f u (go (align s r d) x))

  app : Elem t (k-pi A D) → Elem u A → Elem (k-app t u) (C.cut u D)
  app (_ , r , x) = apply r (expose r H.fn) x

  form-pi : Small A → (∀ a → Elem a A → Small (C.cut a D)) → Small (k-pi A D)
  form-pi (X , r) g = Function X (λ a x → fst (g a (X , r , x))) ,
    fn same r (λ a x → snd (g a (X , r , x)))

  form-sig : Small A → (∀ a → Elem a A → Small (C.cut a D)) → Small (k-sigma A D)
  form-sig (X , r) g = Product X (λ a x → fst (g a (X , r , x))) ,
    pair same r (λ a x → snd (g a (X , r , x)))

  intro : Small (k-sigma A D) → Elem t A → Elem u (C.cut t D) →
          Elem (k-pair B t u) (k-sigma A D)
  intro {t = t} {u = u} {B = B} (X , r) h k with expose r H.pair
  intro {t = t} {u = u} {B = B} (X , pair e r p) h k | refl with sides e
  ... | d , c = _ , pair e r p , t , x , u ,
    view (p t x) (change (move (C.one t) c) k) , B , same
    where x = view r (change d h)

  private
    projections : (r : Ty (k-sigma A D) X) → form r ≡ H.prod → X t →
      Σ (Elem (k-fst t) A) (λ _ → Elem (k-snd t) (C.cut (k-fst t) D))
    projections {D = D} {t = t} (pair e r p) refl (a , x , b , y , T , w) with sides e
    ... | d , c =
      convert (back h) (change (back d) (_ , r , x)) ,
      convert (back k) (change (back (plug h c)) (_ , p a x , y))
      where
      h : k-fst t ≈ a
      h = via (respect K.pr₁ w) (forward (K.more K.fstβ K.done))
      k : k-snd t ≈ b
      k = via (respect K.pr₂ w) (forward (K.more K.sndβ K.done))

  first : Elem t (k-sigma A D) → Elem (k-fst t) A
  first (_ , r , x) = fst (projections r (expose r H.pair) x)

  second : Elem t (k-sigma A D) → Elem (k-snd t) (C.cut (k-fst t) D)
  second (_ , r , x) = snd (projections r (expose r H.pair) x)
