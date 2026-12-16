{-# OPTIONS --safe --without-K #-}

-- A terminal response and an evaluator admitted as a binary expression
-- of the very language it is supposed to cover are different services.
module Wall1.PublicEvaluation where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.SelfContainmentGenerativity using (⊤; tt; ¬_; ⊥; cong; sym; trans)
open import Wall1.TwoPins using (flip)
open import Wall1.ArchiveNames using (decoder; reads; name; parse)
open import Wall1.ArchiveScope using (readTree; size; for-size; separate; parity; no-parity)

private
  apart : ∀ b → ¬ (b ≡ flip b)
  apart false ()
  apart true ()

-- The arguments of an old binary expression have the same type.
-- The only two closure rules needed are contraction and output flip.
-- Neither arbitrary predicates nor a name for every input is assumed.
module Test {X P B : Set} (one : P → X → Bool) (two : B → X → X → Bool)
            (copy : B → P) (opp : P → P)
            (contracts : ∀ v x → one (copy v) x ≡ two v x x)
            (flips : ∀ p x → one (opp p) x ≡ flip (one p x)) where
  escapes : B → P
  escapes v = opp (copy v)

  fails : ∀ v s → ¬ (two v s s ≡ one (escapes v) s)
  fails v s e = apart _ (trans e (trans (flips (copy v) s) (cong flip (contracts v s))))

  -- Even a noncomputable choice of names with arbitrary aliases fails.
  -- There is no restriction on the size or internal form of the records.
  impossible : ∀ v → ¬ (∀ p → Σ X (λ s → ∀ x → two v s x ≡ one p x))
  impossible v covers with covers (escapes v)
  ... | s , h = fails v s (h s)

  -- A different code type does not help if the old binary expression
  -- can actually use a name for each emitted code. Only correctness on
  -- the emitted names is needed. No retraction on all codes is assumed.
  named : ∀ {C : Set} (issue : P → C) (deliver : C → X → Bool)
          (exact : ∀ p x → deliver (issue p) x ≡ one p x) →
          ∀ v → ¬ (∀ p → Σ X (λ s → ∀ x → two v s x ≡ deliver (issue p) x))
  named issue deliver exact v names = impossible v
    (λ p → fst (names p) , (λ x → trans (snd (names p) x) (exact p x)))

-- Controls with two distinguishable old clients. Without contraction,
-- first projection covers both constant clients, which admit flip.
-- Without flip, conjunction covers false and identity and its diagonal
-- is identity. In each case a single internal binary evaluator suffices.
module Controls where
  constant : Bool → Bool → Bool
  constant b _ = b

  negates : ∀ b x → constant (flip b) x ≡ flip (constant b x)
  negates b x = refl

  no-copy : ∀ b → ¬ (∀ x → constant b x ≡ constant x x)
  no-copy b h = apart b (h (flip b))

  both : Bool → Bool → Bool
  both false x = false
  both true  x = x

  copies : ∀ x → both true x ≡ both x x
  copies false = refl
  copies true = refl

  no-flip : ∀ b → ¬ (∀ x → both b x ≡ flip (both false x))
  no-flip false h = apart false (h false)
  no-flip true h = apart false (h false)

-- A concrete interpreter extension. All data are finite strings.
-- A call takes two arguments, each either a literal or a variable.
-- It can leave the answer unchanged or reverse it. There is no
-- special diagonal instruction and no recursive call to this level.
Bits = List Bool
Decoder = Bits → Bits → Bool

data Arg (V : Set) : Set where
  var : V → Arg V
  lit : Bits → Arg V

data Call (V : Set) : Set where
  call : Bool → Arg V → Arg V → Call V

resolve : ∀ {V} → (V → Bits) → Arg V → Bits
resolve env (var i) = env i
resolve env (lit x) = x

sign : Bool → Bool → Bool
sign false b = b
sign true  b = flip b

inputs : Bits → Bits → Bool → Bits
inputs x y false = x
inputs x y true = y

module Calls (U : Decoder) where
  eval : ∀ {V} → Call V → (V → Bits) → Bool
  eval (call b l r) e = sign b (U (resolve e l) (resolve e r))

  unary : Call ⊤ → Bits → Bool
  unary t x = eval t (λ _ → x)

  binary : Call Bool → Decoder
  binary t x y = eval t (inputs x y)

  pair : ∀ b {a a′ d d′} → a ≡ a′ → d ≡ d′ → sign b (U a d) ≡ sign b (U a′ d′)
  pair b refl refl = refl

  bind : ∀ {V W} → (V → W) → Arg V → Arg W
  bind f (var i) = var (f i)
  bind f (lit x) = lit x

  rename : ∀ {V W} → (V → W) → Call V → Call W
  rename f (call b l r) = call b (bind f l) (bind f r)

  copy : Call Bool → Call ⊤
  copy = rename (λ _ → tt)

  contract : ∀ t x → unary (copy t) x ≡ binary t x x
  contract (call b l r) x = pair b (same l) (same r)
    where
    same : ∀ a → resolve (λ _ → x) (bind (λ _ → tt) a) ≡
                 resolve (inputs x x) a
    same (var false) = refl
    same (var true) = refl
    same (lit _) = refl

  opposite : Call ⊤ → Call ⊤
  opposite (call b l r) = call (flip b) l r

  negates : ∀ t x → unary (opposite t) x ≡ flip (unary t x)
  negates (call false l r) x = refl
  negates (call true l r) x with U (resolve (λ _ → x) l) (resolve (λ _ → x) r)
  ... | false = refl
  ... | true = refl

  module Old = Test unary binary copy opposite contract negates

  -- For each individual client there IS an in-language evaluator.
  -- Old.impossible concerns one common evaluator across clients.
  single : ∀ p → Σ (Call Bool) (λ v → ∀ s x → binary v s x ≡ unary p x)
  single (call b l r) = rename (λ _ → true) (call b l r) , law
    where
    law : ∀ s x → binary (rename (λ _ → true) (call b l r)) s x ≡ unary (call b l r) x
    law s x = pair b (same l) (same r)
      where
      same : ∀ a → resolve (inputs s x) (bind (λ _ → true) a) ≡
                   resolve (λ (_ : ⊤) → x) a
      same (var tt) = refl
      same (lit _) = refl

  apply : Call Bool
  apply = call false (var false) (var true)

  row : Bits → Call ⊤
  row c = call false (lit c) (var tt)

  diagonal : Call ⊤
  diagonal = Old.escapes apply

  differs : ∀ c → ¬ (U c c ≡ unary diagonal c)
  differs = Old.fails apply

-- A self-delimiting first field and an undelimited final field.
-- Short or malformed strings also have a total interpretation.
private
  put : Bits → Bits → Bits
  put [] r = false ∷ r
  put (x ∷ xs) r = true ∷ x ∷ put xs r

  get : Bits → Σ Bits (λ _ → Bits)
  get (false ∷ r) = [] , r
  get (true ∷ b ∷ xs) with get xs
  ... | s , r = (b ∷ s) , r
  get _ = [] , []

  round : ∀ s r → get (put s r) ≡ (s , r)
  round [] r = refl
  round (b ∷ s) r rewrite round s r = refl

  tag : Arg ⊤ → Bits
  tag (var tt) = []
  tag (lit s) = true ∷ s

  arg : Bits → Arg ⊤
  arg [] = var tt
  arg (_ ∷ s) = lit s

  untag : ∀ a → arg (tag a) ≡ a
  untag (var tt) = refl
  untag (lit s) = refl

encode : Call ⊤ → Bits
encode (call b l r) = b ∷ put (tag l) (tag r)

decode : Bits → Call ⊤
decode [] = call false (var tt) (var tt)
decode (b ∷ xs) with get xs
... | l , r = call b (arg l) (arg r)

roundtrip : ∀ t → decode (encode t) ≡ t
roundtrip (call b l r) rewrite round (tag l) (tag r) | untag l | untag r = refl

next : Decoder → Decoder
next U c = Calls.unary U (decode c)

-- The old operation, with separate arguments, is now public. The NEW
-- evaluator handles every old client. It is available as an expression
-- at the following level. No change to the name type is needed.
complete : ∀ U p x → next U (encode p) x ≡ Calls.unary U p x
complete U p x rewrite roundtrip p = refl

external : ∀ U p x → Calls.binary (next U) (Calls.apply (next U)) (encode p) x ≡
                     Calls.unary U p x
external = complete

keep : Decoder → Bits → Bits
keep U s = encode (Calls.row U s)

preserve : ∀ U s x → next U (keep U s) x ≡ U s x
preserve U s x = complete U (Calls.row U s) x

fresh : Decoder → Bits
fresh U = encode (Calls.diagonal U)

strict : ∀ U s → ¬ (U s s ≡ next U (fresh U) s)
strict U s e = Calls.differs U s (trans e (complete U (Calls.diagonal U) s))

-- Even translation into *other* old binary operations cannot cover
-- this entire next response class. Correctness is needed only on the
-- named rows in the image of encode.
no-internal : ∀ U v → ¬ (∀ p → Σ Bits
              (λ s → ∀ x → Calls.binary U v s x ≡ next U (encode p) x))
no-internal U = Calls.Old.named U encode (next U) (complete U)

level : Nat → Decoder
level zero = decoder
level (suc n) = next (level n)

includes : ∀ n s x → level (suc n) (keep (level n) s) x ≡ level n s x
includes n = preserve (level n)

grows : ∀ n s → ¬ (level n s s ≡ level (suc n) (fresh (level n)) s)
grows n = strict (level n)

-- Seed at the actual tree decoder. Every old tree is named. Its own
-- opponent agrees with some tree at each arity, but with none globally.
old : ∀ t x → level zero (name t) x ≡ readTree t x
old = reads

challenge : Bits → Bool
challenge = level 1 (fresh decoder)

slice : ∀ x → readTree (for-size challenge (size x)) x ≡ challenge x
slice = separate challenge

outside : ∀ t → ¬ (∀ x → readTree t x ≡ challenge x)
outside t h = grows zero (name t) (trans (reads t (name t)) (h (name t)))

-- Adding the parity scanner to the *initial* language does not affect
-- the diagonal test. It fixes the particular failure in ArchiveScope.
plus : Decoder
plus [] = parity
plus (_ ∷ s) = decoder s

scanner : ∀ x → plus [] x ≡ parity x
scanner x = refl

scanner-new : ∀ s → ¬ (decoder s ≡ plus [])
scanner-new s e = no-parity (parse s) (λ x → cong (λ f → f x) e)

still-strict : ∀ s → ¬ (plus s s ≡ next plus (fresh plus) s)
still-strict = strict plus
