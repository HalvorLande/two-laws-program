{-# OPTIONS --safe --without-K #-}

module Wall1.FreeOverlap where

-- C consists of genuinely common origins. A and B are given complements.
-- Neither complements nor decidable membership in a shared subobject are
-- inferred from arbitrary embeddings. All maps and uniqueness are pointwise.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊤; tt; ⊥; ¬_; _⊎_; inl; inr; _×_; _,_; cong; sym; trans; subst; Injective; Iso; iso)
open Iso
open import Wall1.PartialReconciliation using (Contexts)
open import Wall1.FreeObservation using (module Interface)

module Pieces (C A B : Set) where
  X = C ⊎ A
  Y = C ⊎ B

  data Joint : Set where
    shared : C → Joint
    west : A → Joint
    east : B → Joint

  l : X → Joint
  l (inl c) = shared c
  l (inr a) = west a

  r : Y → Joint
  r (inl c) = shared c
  r (inr b) = east b

  keepsL : Injective l
  keepsL {inl c} {inl .c} refl = refl
  keepsL {inr a} {inr .a} refl = refl

  keepsR : Injective r
  keepsR {inl c} {inl .c} refl = refl
  keepsR {inr b} {inr .b} refl = refl

  Agree : {T : Set} → (X → T) → (Y → T) → Set
  Agree f g = (c : C) → f (inl c) ≡ g (inl c)

  agrees : Agree l r
  agrees c = refl

  -- Any two maps, including common observations, agreeing on the
  -- complete overlap have exactly one joint interpretation on points.
  module Out {T : Set} (f : X → T) (g : Y → T) (agree : Agree f g) where
    extend : Joint → T
    extend (shared c) = f (inl c)
    extend (west a) = f (inr a)
    extend (east b) = g (inr b)

    left : (x : X) → extend (l x) ≡ f x
    left (inl _) = refl
    left (inr _) = refl

    right : (y : Y) → extend (r y) ≡ g y
    right (inl c) = agree c
    right (inr _) = refl

    unique : (h : Joint → T) → ((x : X) → h (l x) ≡ f x) →
             ((y : Y) → h (r y) ≡ g y) → (u : Joint) → h u ≡ extend u
    unique h p q (shared c) = p (inl c)
    unique h p q (west a) = p (inr a)
    unique h p q (east b) = q (inr b)

  Origin : X → Y → Set
  Origin x y = Σ C (λ c → (x ≡ inl c) × (y ≡ inl c))

  only : ∀ x y → l x ≡ r y → Origin x y
  only (inl c) (inl .c) refl = c , refl , refl
  only (inl _) (inr _) ()
  only (inr _) (inl _) ()
  only (inr _) (inr _) ()

  -- Two ways a contact might be forced. The first tests only faithful
  -- realizations. The second asks for equality on all compatible probes.
  Forced SameAnswers : X → Y → Set₁
  Forced x y = (T : Set) (f : X → T) (g : Y → T) →
    Injective f → Injective g → Agree f g → f x ≡ g y
  SameAnswers x y = (T : Set) (f : X → T) (g : Y → T) → Agree f g → f x ≡ g y

  answers : ∀ x y → Origin x y → SameAnswers x y
  answers _ _ (c , refl , refl) T f g p = p c

  forced : ∀ x y → SameAnswers x y → Forced x y
  forced x y ok T f g _ _ = ok T f g

  inherited : ∀ x y → Forced x y → Origin x y
  inherited x y p = only x y (p Joint l r keepsL keepsR agrees)

  -- Even the existential target of the delivery may depend on the
  -- realization. In the free target no private point has a recipient.
  nowhere : (a : A) (y : Y) → ¬ (l (inr a) ≡ r y)
  nowhere a y p with only (inr a) y p
  ... | _ , () , _

  no-uniform-recipient : (a : A) →
    ((T : Set) (f : X → T) (g : Y → T) → Injective f → Injective g → Agree f g →
     Σ Y (λ y → f (inr a) ≡ g y)) → ⊥
  no-uniform-recipient a send with send Joint l r keepsL keepsR agrees
  ... | y , p = nowhere a y p

  -- A single joint test suffices to exclude fresh contacts: it remembers
  -- the common origin or the side with its private position. Require
  -- this only for models whose observation vocabulary admits that test.
  module Tests {D : Set} (u : X → D) (v : Y → D) (common : Agree u v) where
    module Canonical = Out u v common

    record Reads {T : Set} (f : X → T) (g : Y → T) : Set where
      constructor reads
      field
        read : D → T
        left : (x : X) → read (u x) ≡ f x
        right : (y : Y) → read (v y) ≡ g y
    open Reads

    Every : Set₁
    Every = (T : Set) (f : X → T) (g : Y → T) → Agree f g → Reads f g

    recover : Every → Reads l r
    recover all = all Joint l r agrees

    sufficient : Reads l r → Every
    sufficient h T f g a = reads (λ d → extend (read h d))
      (λ x → trans (cong extend (left h x)) (F.left x))
      (λ y → trans (cong extend (right h y)) (F.right y))
      where
      module F = Out f g a
      open F using (extend)

    reflects : Reads l r → ∀ x y → u x ≡ v y → Origin x y
    reflects h x y p = only x y
      (trans (sym (left h x)) (trans (cong (read h) p) (right h y)))

    -- When every target point has a representative, even the entire
    -- target is fixed up to isomorphism by this single observation.
    module Exact (h : Reads l r) where
      open Canonical using (extend)

      retract : (t : Joint) → read h (extend t) ≡ t
      retract (shared c) = left h (inl c)
      retract (west a) = left h (inr a)
      retract (east b) = right h (inr b)

      covered : ((d : D) → Σ Joint (λ t → extend t ≡ d)) → Iso Joint D
      covered cover = iso extend (read h) recover-all retract
        where
        recover-all : (d : D) → extend (read h d) ≡ d
        recover-all d with cover d
        ... | t , refl = cong extend (retract t)

  -- Arbitrary owner-indexed predicates are retained, including predicates
  -- that do not have a common meaning on the shared part.
  onL : (X → Set) → Joint → Set
  onL P (shared c) = P (inl c)
  onL P (west a) = P (inr a)
  onL P (east b) = ⊥

  onR : (Y → Set) → Joint → Set
  onR Q (shared c) = Q (inl c)
  onR Q (west a) = ⊥
  onR Q (east b) = Q (inr b)

  restoreL : (P : X → Set) (x : X) → onL P (l x) ≡ P x
  restoreL P (inl _) = refl
  restoreL P (inr _) = refl

  restoreR : (Q : Y → Set) (y : Y) → onR Q (r y) ≡ Q y
  restoreR Q (inl _) = refl
  restoreR Q (inr _) = refl

  -- Executable, possibly adaptive clients of either owner's own API.
  -- The old operations have distinct owner names. This statement is
  -- about each old client's observations, with no mixed command imposed.
  module Programs (Command Test Answer : Set) where
    module I = Interface Command Test Answer

    module Run {S : Set} (put : S → Joint) (get : Joint → S)
               (restore : (s : S) → get (put s) ≡ s)
               (start : S) (step : Command → S → S) (read : Test → S → Answer) where
      old new : I.Model
      old = I.model S start step read
      new = I.model Joint (put start) (λ c j → put (step c (get j))) (λ q j → read q (get j))

      keep : I.Interpretation old new
      keep = I.interpretation put refl
        (λ c s → sym (cong (λ t → put (step c t)) (restore s)))
        (λ q s → cong (read q) (restore s))

      all : (k : I.Client) (s : S) → I.run new k (put s) ≡ I.run old k s
      all = I.preserve keep

    -- The default is used only off an owner's image. The interpretation
    -- proof above guarantees its irrelevance for every old client.
    module Left (start : X) where
      module F = Out {T = X} (λ x → x) (λ { (inl c) → inl c ; (inr _) → start }) (λ _ → refl)
      module Client = Run l F.extend F.left start

    module Right (start : Y) where
      module F = Out {T = Y} (λ { (inl c) → inl c ; (inr _) → start }) (λ y → y) (λ _ → refl)
      module Client = Run r F.extend F.right start

  -- The single free cocone is stable under all invertible changes of
  -- local coordinates inducing the same old-origin permutation.
  contexts : Contexts X Y ⊤
  contexts = record { space = λ _ → Joint ; l = λ _ → l ; r = λ _ → r
                    ; keepsL = λ _ → keepsL ; keepsR = λ _ → keepsR }
  module K = Contexts contexts

  allow : ⊤ → Set
  allow _ = ⊤

  existing : C → K.Overlap allow
  existing c = tt , tt , inl c , inl c , refl

  no-split : (x : X) (y : Y) → ¬ K.At.Split x y allow
  no-split x y s = K.At.Split.distinct s refl

  module Recode (a : Iso X X) (b : Iso Y Y) (e : Iso C C)
                (p : (c : C) → to a (inl c) ≡ inl (to e c))
                (q : (c : C) → to b (inl c) ≡ inl (to e c)) where
    agree : Agree (λ x → l (to a x)) (λ y → r (to b y))
    agree c = trans (cong l (p c)) (sym (cong r (q c)))

    module Map = Out (λ x → l (to a x)) (λ y → r (to b y)) agree

    undo : {D : Set} (g : Iso (C ⊎ D) (C ⊎ D)) →
      ((c : C) → to g (inl c) ≡ inl (to e c)) → (c : C) → from g (inl c) ≡ inl (from e c)
    undo g m c = trans (cong (from g) (sym (trans (m (from e c)) (cong inl (to-from e c)))))
                        (from-to g (inl (from e c)))

    back : Agree (λ x → l (from a x)) (λ y → r (from b y))
    back c = trans (cong l (undo a p c)) (sym (cong r (undo b q c)))

    module Back = Out (λ x → l (from a x)) (λ y → r (from b y)) back

    identity : (h : Joint → Joint) → ((x : X) → h (l x) ≡ l x) →
      ((y : Y) → h (r y) ≡ r y) → (t : Joint) → h t ≡ t
    identity h left right (shared c) = left (inl c)
    identity h left right (west u) = left (inr u)
    identity h left right (east v) = right (inr v)

    change : Iso Joint Joint
    change = iso Map.extend Back.extend
      (identity (λ t → Map.extend (Back.extend t))
        (λ x → trans (cong Map.extend (Back.left x))
                 (trans (Map.left (from a x)) (cong l (to-from a x))))
        (λ y → trans (cong Map.extend (Back.right y))
                 (trans (Map.right (from b y)) (cong r (to-from b y)))))
      (identity (λ t → Back.extend (Map.extend t))
        (λ x → trans (cong Back.extend (Map.left x))
                 (trans (Back.left (to a x)) (cong l (from-to a x))))
        (λ y → trans (cong Back.extend (Map.right y))
                 (trans (Back.right (to b y)) (cong r (from-to b y)))))

    respects : (x : X) (y : Y) → K.Change tt x y tt (to a x) (to b y)
    respects x y = record { a = a ; b = b ; h = change ; lx = refl ; ry = refl
                          ; left = Map.left ; right = Map.right }

-- Moving a genuine common point onto a private one changes the span.
-- Such a recoding fails the unrestricted pre-mark closure premise.
module SingleOrigin where
  open Pieces ⊤ ⊤ ⊤

  present : K.Overlap allow
  present = existing tt

  flip : X → X
  flip (inl u) = inr u
  flip (inr u) = inl u

  twice : (x : X) → flip (flip x) ≡ x
  twice (inl _) = refl
  twice (inr _) = refl

  restricted : ¬ K.Closed allow
  restricted closed with closed tt tt (iso flip flip twice twice)
                                       (iso (λ y → y) (λ y → y) (λ _ → refl) (λ _ → refl))
  ... | tt , _ , carry = nowhere tt (inl tt) (carry (inl tt) (inl tt) refl)

-- A smaller common observation suffices. On Y the fact is always
-- witnessed. On X it means "already from the common origin". The
-- evidence can be proof-relevant. Neither point comparison nor a
-- Boolean-valued classifier is required.
module Provenance (C A B : Set) where
  open Pieces C A B

  module Target {D : Set} (u : X → D) (v : Y → D)
                (common : Agree u v) (faithful : Injective v) where
    Old : X → Set
    Old x = Σ C (λ c → x ≡ inl c)

    record Register : Set₁ where
      field
        known : D → Set
        right : (y : Y) → known (v y)
        reflect : (x : X) → known (u x) → Old x

      preserve : (x : X) → Old x → known (u x)
      preserve _ (c , refl) = subst known (sym (common c)) (right (inl c))

    Exact : Set
    Exact = ∀ x y → u x ≡ v y → Origin x y

    excludes : Register → Exact
    excludes k x y p with reflect x (subst known (sym p) (right y))
      where open Register k
    ... | c , e = c , e , faithful (trans (sym p) (trans (cong u e) (common c)))

    -- The reverse implication uses the actual right image as evidence.
    -- It yields no decision procedure or right to publish this test.
    obtain : Exact → Register
    Register.known (obtain exact) d = Σ Y (λ y → d ≡ v y)
    Register.right (obtain exact) y = y , refl
    Register.reflect (obtain exact) x (y , p) with exact x y p
    ... | c , e , _ = c , e
