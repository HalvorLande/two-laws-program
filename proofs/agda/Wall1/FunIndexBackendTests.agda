{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexBackendTests where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (inl; inr)
open import Wall1.ReflectBackend using (Lookup; add; family; _×_)
open import Wall1.ReflectReduction using (Strict)
open import Wall1.CoverPrefix using (Name; prefix; A; P; v; w; x; y; ar)
open import Wall1.ReadoutReceiptPrefix using (carrier)
open import Wall1.CompositionSyntax using (up; one; here)
open import Wall1.ReflectFixed using (extend)
open import Wall1.ForkTree using (Tree; hole; point; fork; eval)
open import Wall1.ForkSyntax using (Live)
open import Wall1.FunIndexBackend
open import Wall1.FunIndexBackendTrees using (requires; typed; closed-C)
open import Wall1.FunIndexBackendWords using
  (word; packet; packet-ok; packet-map; word-ok; word-map; packet-public; word-public;
   packet-reflects; word-reflects; packet-point; word-point; All; nil; cons; Matches; empty; pair)
open import Wall1.TransportJoin using (_≈_; unique; same; via; back; forward)
open import Wall1.TransportIndex using (closed)
import Wall1.FunIndexPublic as U
import Wall1.ReflectReduction as R
import Wall1.SpecializeDiamond as S
import Wall1.ConsumerSyntax as K

-- Ordinary named prefix, before adding any independent Unit input.
X Y : KTm Name
X = k-var x
Y = k-var y

x-ok : Strict prefix X A
x-ok = R.var S.same S.same

y-ok : Strict prefix Y A
y-ok = R.var S.same S.same

xy : X ≈ Y → K.Empty
xy h with unique (λ ()) (λ ()) h
... | ()

-- A single pair of probes determines whether the complete readout
-- loses its second input. This criterion tests an arbitrary term z.
module Probe (z : KTm Name) where
  detects : d A z X ≈ d A z Y → z ≈ k-unit
  detects p with d-exact p
  ... | inl q = q
  ... | inr r with xy r
  ... | ()

  identifies : z ≈ k-unit → d A z X ≈ d A z Y
  identifies q = d-agree (inl q)

  requires-point : C A z X X ≈ C A z X Y → z ≈ k-unit
  requires-point h = detects (d-agree (snd (C-exact h)))

  enough : z ≈ k-unit → C A z X X ≈ C A z X Y
  enough q = C-agree (same , inl q)

  always-left : C A z X X ≈ C A z Y X → K.Empty
  always-left h = xy (fst (C-exact h))

  raw-right : C A z X X S.≈ C A z X Y → K.Empty
  raw-right h = xy (Wall1.TransportJoin.stock (snd (C-stock h)))

  raw-read : d A z X S.≈ d A z Y → K.Empty
  raw-read h = xy (Wall1.TransportJoin.stock (d-stock h))

-- Every closed composite from the ordinary Unit grammar checks at
-- the very same stock type as the free test. Including the registered
-- computation in conversion makes all these selectors projections.
closed-ok : ∀ t → Strict prefix (C A (eval t k-unit) X Y) A
closed-ok t = C-ok carrier (typed t (R.point S.same)) x-ok y-ok

closed-alone : ∀ t → C A (eval t k-unit) X Y ≈ X
closed-alone t = closed-C t

-- Add one separate Unit name. No additional operation or predicate.
N = Lift Name
L = add prefix k-unit-ty
α = extend ar

fresh : Strict L here k-unit-ty
fresh = R.var S.same S.same

fresh-var : here {Name} ≈ k-unit → K.Empty
fresh-var h with unique (λ ()) (λ ()) h
... | ()

open-ok : Strict L (C (up A) here (up X) (up Y)) (up A)
open-ok = C-ok (R.wk carrier) fresh (R.wk x-ok) (R.wk y-ok)

left : ∀ {t} → C (up A) t (up X) (up X) ≈ C (up A) t (up Y) (up X) → K.Empty
left h with unique (λ ()) (λ ()) (fst (C-exact h))
... | ()

right : ∀ t → Live t →
  C (up A) (eval t here) (up X) (up X) ≈ C (up A) (eval t here) (up X) (up Y) → K.Empty
right t h e with snd (C-exact e)
... | inl p = fresh-var (requires h p)
... | inr q with unique (λ ()) (λ ()) q
... | ()

-- A typed substitution replacing this exact free name by a closed
-- tree realizes the collapse; the other declarations stay fixed.
close : Tree → Sub N Name
close t = one (eval t k-unit)

close-ok : ∀ t → R.Typed L prefix (close t)
close-ok t = R.one (typed t (R.point S.same))

after : ∀ t → subst (close t) (C (up A) here (up X) (up Y)) ≈ X
after t = closed-alone t

-- The alphabet below is external. Only the existing constants v,w
-- appear in object syntax. No Boolean eliminator or reader is added.
bit : Bool → KTm N
bit false = k-var (free v)
bit true = k-var (free w)

spell : List Bool → List (KTm N)
spell [] = []
spell (b ∷ bs) = bit b ∷ spell bs

private
  data-ok : ∀ bs → All (λ u → Strict L u (up A)) (spell bs)
  data-ok [] = nil
  data-ok (false ∷ bs) = cons (R.wk (R.var {x = v} S.same S.same)) (data-ok bs)
  data-ok (true ∷ bs) = cons (R.wk (R.var {x = w} S.same S.same)) (data-ok bs)

  data-public : ∀ bs → All (U.Public α 0) (spell bs)
  data-public [] = nil
  data-public (false ∷ bs) = cons (U.var _) (data-public bs)
  data-public (true ∷ bs) = cons (U.var _) (data-public bs)

  A-public : U.Public α 0 (up A)
  A-public = U.feed (U.var _) U.point

  read-bit : ∀ a b → bit a ≈ bit b → a ≡ b
  read-bit false false _ = refl
  read-bit true true _ = refl
  read-bit false true h with unique (λ ()) (λ ()) h
  ... | ()
  read-bit true false h with unique (λ ()) (λ ()) h
  ... | ()

  read-list : ∀ as bs → Matches (spell as) (spell bs) → as ≡ bs
  read-list [] [] empty = refl
  read-list [] (_ ∷ _) ()
  read-list (_ ∷ _) [] ()
  read-list (a ∷ as) (b ∷ bs) (pair h q) rewrite read-bit a b h | read-list as bs q = refl

units values : List Bool → KTm N
units bs = word (up A) here (spell bs)
values bs = packet (up A) here (bit false) (spell bs)

units-ok : ∀ bs → Strict L (units bs) k-unit-ty
units-ok bs = word-ok (R.wk carrier) fresh (data-ok bs)

values-ok : ∀ bs → Strict L (values bs) (up A)
values-ok bs = packet-ok (R.wk carrier) fresh (R.wk (R.var {x = v} S.same S.same)) (data-ok bs)

units-public : ∀ bs → U.Public α 0 (units bs)
units-public bs = word-public A-public (U.var _) (data-public bs)

values-public : ∀ bs → U.Public α 0 (values bs)
values-public bs = packet-public A-public (U.var _) (U.var _) (data-public bs)

units-injective : ∀ as bs → units as ≈ units bs → as ≡ bs
units-injective as bs h = read-list as bs (word-reflects (spell as) (spell bs) h)

values-injective : ∀ as bs → values as ≈ values bs → as ≡ bs
values-injective as bs h = read-list as bs (snd (packet-reflects (spell as) (spell bs) h))

units-erased : ∀ t bs → subst (close t) (units bs) ≈ k-unit
units-erased t bs rewrite word-map (close t) (up A) here (spell bs) =
  word-point (forward (closed t)) _

values-erased : ∀ t bs → subst (close t) (values bs) ≈ k-var v
values-erased t bs rewrite packet-map (close t) (up A) here (bit false) (spell bs) =
  packet-point (forward (closed t)) _

-- A comparison of output classes is stronger than an internal
-- decoder. No single raw term with a hole can separate two chosen
-- codes into the fixed names v and w, even while z remains free.
open import Wall1.CompositionSyntax using (cut)
open import Wall1.FunIndexBackendClients using (context)

different : k-var v ≈ k-var w → K.Empty
different e with unique (λ ()) (λ ()) e
... | ()

no-unit-client : ∀ as bs t → cut (units as) t ≈ bit false → cut (units bs) t ≈ bit true → K.Empty
no-unit-client as bs t p q = different (context {a = units as} {b = units bs}
  {u = bit false} {v = bit true} (close point)
  (via (units-erased point as) (back (units-erased point bs))) t p q)

no-value-client : ∀ as bs t → cut (values as) t ≈ bit false → cut (values bs) t ≈ bit true → K.Empty
no-value-client as bs t p q = different (context {a = values as} {b = values bs}
  {u = bit false} {v = bit true} (close point)
  (via (values-erased point as) (back (values-erased point bs))) t p q)

-- In particular neither the unary readout nor a selector with
-- fixed first input admits a decoder for the second letter.
no-inverse : ∀ t →
  (∀ b → cut (d (up A) here (bit b)) t ≈ bit b) → K.Empty
no-inverse t f = no-unit-client (false ∷ []) (true ∷ []) t (f false) (f true)

no-projection : ∀ t →
  (∀ b → cut (C (up A) here (bit false) (bit b)) t ≈ bit b) → K.Empty
no-projection t f = no-value-client (false ∷ []) (true ∷ []) t (f false) (f true)
