{-# OPTIONS --safe --without-K #-}

module Wall1.HandoffRepresentation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- Work in a category of allowed parameter contexts over a fixed base.
-- Equalities are in its adopted extensional quotient. Obj need not
-- consist of single licensed types. Eligible marks those separately.
record Scope : Set₁ where
  infixr 9 _∘_
  field
    Obj : Set
    Hom : Obj → Obj → Set
    id : ∀ {X} → Hom X X
    _∘_ : ∀ {X Y Z} → Hom Y Z → Hom X Y → Hom X Z
    left : ∀ {X Y} (f : Hom X Y) → id ∘ f ≡ f
    right : ∀ {X Y} (f : Hom X Y) → f ∘ id ≡ f
    assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X) →
            (h ∘ g) ∘ f ≡ h ∘ g ∘ f
    Eligible : Obj → Set

-- R X is an answer with the later variable still open, modulo the
-- registered observation relation. Its elements are not object codes.
record Responses (C : Scope) : Set₁ where
  open Scope C
  infixl 10 _[_]
  field
    R : Obj → Set
    _[_] : ∀ {X Y} → R Y → Hom X Y → R X
    unit : ∀ {X} (r : R X) → r [ id ] ≡ r
    action : ∀ {X Y Z} (r : R Z) (g : Hom Y Z) (f : Hom X Y) →
             r [ g ∘ f ] ≡ r [ g ] [ f ]

infixr 3 _∙_
_∙_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
refl ∙ q = q

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

module Test (C : Scope) (F : Responses C) where
  open Scope C
  open Responses F
  private
    variable X Y Q H : Obj

  -- Every legal family has some preparation from the old telescope.
  -- No substitution law or uniqueness for the preparations is assumed.
  Covers : ∀ {H} → R H → Set
  Covers {H} u = ∀ {X} (r : R X) → Σ (Hom X H) (λ a → u [ a ] ≡ r)

  record Represents (Q : Obj) : Set where
    field
      licensed : Eligible Q
      eval : R Q
      all : Covers eval
      unique : ∀ {X} (f g : Hom X Q) → eval [ f ] ≡ eval [ g ] → f ≡ g

    send : ∀ {X} → R X → Hom X Q
    send r = fst (all r)

    beta : ∀ {X} (r : R X) → eval [ send r ] ≡ r
    beta r = snd (all r)

    eta : ∀ {X} (a : Hom X Q) → send (eval [ a ]) ≡ a
    eta a = unique _ _ (beta (eval [ a ]))

    -- Even a possibly incoherent choice of preimages is now natural.
    natural : ∀ {X Y} (r : R Y) (f : Hom X Y) →
              send (r [ f ]) ≡ send r ∘ f
    natural r f = unique _ _ (beta (r [ f ]) ∙
      sym (action eval (send r) f ∙ cong (_[ f ]) (beta r)))

  module From {H : Obj} (u : R H) where
    -- Factor through a single eligible object. The first law is one
    -- open replay at the original parameter context, not a table of
    -- future runs. The second compares pairs over arbitrary contexts.
    record Compression (Q : Obj) : Set where
      field
        licensed : Eligible Q
        pack : Hom H Q
        unpack : Hom Q H
        replay : u [ unpack ∘ pack ] ≡ u
        identify : ∀ {X} (a b : Hom X H) → u [ a ] ≡ u [ b ] →
                   pack ∘ a ≡ pack ∘ b
        round : pack ∘ unpack ≡ id

    -- Removing the carrier requirement yields a test on one old endomap.
    record Normalize (n : Hom H H) : Set where
      field
        keeps : u [ n ] ≡ u
        merges : ∀ {X} (a b : Hom X H) → u [ a ] ≡ u [ b ] → n ∘ a ≡ n ∘ b

      idempotent : n ∘ n ≡ n
      idempotent = merges n id (keeps ∙ sym (unit u)) ∙ right n

    normalize : (c : Compression Q) →
                Normalize (Compression.unpack c ∘ Compression.pack c)
    normalize c = record
      { keeps = replay
      ; merges = λ a b e → assoc unpack pack a ∙ cong (unpack ∘_) (identify a b e) ∙
                           sym (assoc unpack pack b) }
      where open Compression c

    split : ∀ {n} → Normalize n → Eligible Q → (p : Hom H Q) (i : Hom Q H) →
            i ∘ p ≡ n → p ∘ i ≡ id → Compression Q
    split N ok p i refl back = record
      { licensed = ok
      ; pack = p
      ; unpack = i
      ; replay = Normalize.keeps N
      ; identify = λ a b e → sym (cancel (p ∘ a)) ∙ cong (p ∘_)
          (sym (assoc i p a) ∙ Normalize.merges N a b e ∙ assoc i p b) ∙ cancel (p ∘ b)
      ; round = back }
      where
      cancel : ∀ {X} (f : Hom X _) → p ∘ i ∘ f ≡ f
      cancel f = sym (assoc p i f) ∙ cong (_∘ f) back ∙ left f

    -- No endomorphism needs to be guessed if we already have a
    -- substitution-uniform preparation in H. Its generic value works.
    from-stable : (s : ∀ {X} → R X → Hom X H) →
      (∀ {X} (r : R X) → u [ s r ] ≡ r) →
      (∀ {X Y} (r : R Y) (a : Hom X Y) → s (r [ a ]) ≡ s r ∘ a) →
      Normalize (s u)
    from-stable s ok stable = record
      { keeps = ok u
      ; merges = λ a b e → sym (stable u a) ∙ cong s e ∙ stable u b }

    module Covered (cover : Covers u) where
      prepare : ∀ {X} → R X → Hom X H
      prepare r = fst (cover r)
      correct : ∀ {X} (r : R X) → u [ prepare r ] ≡ r
      correct r = snd (cover r)

      module Normal {n : Hom H H} (N : Normalize n) where
        open Normalize N
        fix : ∀ {X} → R X → Hom X H
        fix r = n ∘ prepare r

        correct-fix : ∀ {X} (r : R X) → u [ fix r ] ≡ r
        correct-fix r = action u n (prepare r) ∙
                        cong (_[ prepare r ]) keeps ∙ correct r

        stable : ∀ {X Y} (r : R Y) (a : Hom X Y) → fix (r [ a ]) ≡ fix r ∘ a
        stable r a = merges _ _
          (correct (r [ a ]) ∙ sym (action u (prepare r) a ∙ cong (_[ a ]) (correct r))) ∙
          sym (assoc n (prepare r) a)

        -- If every observable-preserving endomap is cancellable on
        -- the left then the old telescope already has uniqueness.
        separate : (∀ {X} (a b : Hom X H) → n ∘ a ≡ n ∘ b → a ≡ b) →
                   ∀ {X} (a b : Hom X H) → u [ a ] ≡ u [ b ] → a ≡ b
        separate mono a b e = mono a b (merges a b e)

      -- Necessity uses coverage just once at the generic evaluator.
      required : Represents Q → Compression Q
      required r = record
        { licensed = licensed
        ; pack = send u
        ; unpack = prepare eval
        ; replay = action u (prepare eval) (send u) ∙
                   cong (_[ send u ]) (correct eval) ∙ beta u
        ; identify = λ a b e → sym (natural u a) ∙ cong send e ∙ natural u b
        ; round = sym (natural u (prepare eval)) ∙ cong send (correct eval) ∙
                  cong send (sym (unit eval)) ∙ eta id }
        where open Represents r

      sufficient : Compression Q → Represents Q
      sufficient c = record
        { licensed = licensed
        ; eval = u [ unpack ]
        ; all = λ r → pack ∘ prepare r , (replay-at (prepare r) ∙ correct r)
        ; unique = λ f g e → sym (restore f) ∙
            identify (unpack ∘ f) (unpack ∘ g)
              (action u unpack f ∙ e ∙ sym (action u unpack g)) ∙ restore g }
        where
        open Compression c
        replay-at : ∀ {X} (a : Hom X H) → u [ unpack ] [ pack ∘ a ] ≡ u [ a ]
        replay-at a = sym (action u unpack (pack ∘ a)) ∙
          cong (u [_]) (sym (assoc unpack pack a)) ∙ action u (unpack ∘ pack) a ∙
          cong (_[ a ]) replay
        restore : ∀ {X} (f : Hom X _) → pack ∘ unpack ∘ f ≡ f
        restore f = sym (assoc pack unpack f) ∙ cong (_∘ f) round ∙ left f

    -- A single public challenge that reads back the preparation.
    -- In the Unit experiment, query the linked computation at the point.
    module Anchor (read : ∀ {X} → R X → Hom X H)
                  (point : ∀ {X} (a : Hom X H) → read (u [ a ]) ≡ a) where
      faithful : ∀ {X} (a b : Hom X H) → u [ a ] ≡ u [ b ] → a ≡ b
      faithful a b e = sym (point a) ∙ cong read e ∙ point b

      -- Coverage is the only missing test for this specific evaluator.
      Separates : Set
      Separates = ∀ {X} (r s : R X) → read r ≡ read s → r ≡ s

      replay : Covers u → ∀ {X} (r : R X) → u [ read r ] ≡ r
      replay c r with c r
      ... | a , ok = cong (u [_]) (sym (cong read ok) ∙ point a) ∙ ok

      separates : Covers u → Separates
      separates c r s e = sym (replay c r) ∙ cong (u [_]) e ∙ replay c s

      covers : Separates → Covers u
      covers sep r = read r , sep (u [ read r ]) r (point (read r))

      reuse : Eligible H → Covers u → Represents H
      Represents.licensed (reuse ok c) = ok
      Represents.eval (reuse ok c) = u
      Represents.all (reuse ok c) r = read r , replay c r
      Represents.unique (reuse ok c) = faithful

      -- A pair agreeing at the anchor and separated later witnesses
      -- failure of coverage even if both have some other implementation.
      obstruction : ∀ {X} (r s : R X) → read r ≡ read s → Covers u → r ≡ s
      obstruction r s e c = separates c r s e
