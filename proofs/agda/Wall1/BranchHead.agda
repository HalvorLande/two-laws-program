{-# OPTIONS --safe --without-K #-}

-- Extend the direct grammar with a separate neutral motive P.
-- Do not identify P with λ u → P u. A raw answer can mention both.
module Wall1.BranchHead where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_; suc)
open import Agda.Builtin.Unit using (tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LawV2.SelfContainmentGenerativity using (cong; trans; sym; Fin; _≤_; Injective)
open import Wall1.BranchMotive using (T; M; Out; slot; at)
open import Wall1.BranchPivot using (_++_; slots)
open import Wall1.BranchWords using (Word; scan; scan-append)
open import Wall1.UnitFactors using (raw)
open import Wall1.OpenNormalization using
  (Term; Sub; sub; image; star; z; _≈_; same; back; join; along; sound)
open import Wall1.BranchMarked using (Marked; mark; show; before; after; cast-out)
import Wall1.BranchMarked as W
import Wall1.BranchFlow as F
import Wall1.BranchOpaque as O
import Wall1.BranchGuard as G
import Wall1.BranchPlan as L
import Wall1.BitRequests
import Wall1.PointSyntax as P
import Wall1.DirectedEvidence as A
import Wall1.SuffixSyntax as D
import Wall1.TerminalEvidence as E

private variable
  n k m : Nat
  i j o : Bool

data Raw : Set where
  method : Raw
  wrap : M → Raw → T → Raw
  bare : Raw → T → Raw

infix 4 _~_
data _~_ : Raw → Raw → Set where
  id : ∀ {x} → x ~ x
  inv : ∀ {x y} → x ~ y → y ~ x
  seq : ∀ {x y z} → x ~ y → y ~ z → x ~ z
  inside : ∀ {A B e f t u} → A P.≈ B → e ~ f → t P.≈ u → wrap A e t ~ wrap B f u
  under-bare : ∀ {e f t u} → e ~ f → t P.≈ u → bare e t ~ bare f u
  beta : ∀ {A e} → wrap A e P.pt ~ e
  point-law : ∀ {e} → bare e P.pt ~ e

-- Replacing the neutral by its expansion is a map in one direction.
flatten : Raw → Out
flatten method = F.seed
flatten (wrap A e t) = D.call A (flatten e) t
flatten (bare e t) = D.call slot (flatten e) t

flat : ∀ {x y} → x ~ y → flatten x D.≃ flatten y
flat id = D.rid
flat (inv p) = D.rev (flat p)
flat (seq p q) = D.via (flat p) (flat q)
flat (inside a h t) = D.inside a (flat h) t
flat (under-bare h t) = D.inside P.same (flat h) t
flat beta = D.compute
flat point-law = D.compute

live-or : T → Bool → Bool
live-or P.pt b = b
live-or (P.v _) b = true
live-or (P.rec _ _) b = true

seen : Raw → Bool
seen method = false
seen (wrap A e t) = seen e
seen (bare e t) = live-or (P.nf t) (seen e)

stable : ∀ {x y} → x ~ y → seen x ≡ seen y
stable id = refl
stable (inv p) = sym (stable p)
stable (seq p q) = trans (stable p) (stable q)
stable (inside _ h _) = stable h
stable (under-bare h t) rewrite P.sound t | stable h = refl
stable beta = refl
stable point-law = refl

-- Append a block of wrapped calls to arbitrary earlier evidence.
on : Out → Raw → Raw
on (D.arg _) e = e
on (D.call A b t) e = wrap A (on b e) t

on-id : ∀ x {e f} → e ~ f → on x e ~ on x f
on-id (D.arg _) h = h
on-id (D.call _ x _) h = inside P.same (on-id x h) P.same

on-eq : ∀ {x y e f} → x D.≃ y → e ~ f → on x e ~ on y f
on-eq (D.rid {x}) h = on-id x h
on-eq (D.rev p) h = inv (on-eq p (inv h))
on-eq (D.via p q) h = seq (on-eq p h) (on-eq q id)
on-eq (D.inside a p t) h = inside a (on-eq p h) t
on-eq (D.compute {b = b}) h = seq beta (on-id b h)

on-seen : ∀ x e → seen (on x e) ≡ seen e
on-seen (D.arg _) e = refl
on-seen (D.call _ b _) e = on-seen b e

flat-on : {a b : Term n} (h : a A.↝ b) (σ : Sub n 0) (e : Raw) →
          flatten (on (F.act h σ F.seed) e) ≡ F.act h σ (flatten e)
flat-on (A.cast _) σ e = refl
flat-on (A.use _ _) σ e = refl
flat-on (A.then-do h g) σ e = aux g (F.act h σ F.seed) _ (flat-on h σ e)
  where
  aux : ∀ {a b} (g : a A.↝ b) x y → flatten (on x e) ≡ y →
        flatten (on (F.act g σ x) e) ≡ F.act g σ y
  aux (A.cast _) x y q = q
  aux (A.use B t) x y q rewrite q = refl
  aux (A.then-do f g) x y q = aux g _ _ (aux f x y q)

infixr 5 _>>_
data Program {n : Nat} : Term n → Term n → Set where
  block : ∀ {a b} → a A.↝ b → Program a b
  direct : (t : Term n) → Program star t
  _>>_ : ∀ {a b c} → Program a b → Program b c → Program a c

forget : {a b : Term n} → Program a b → a A.↝ b
forget (block h) = h
forget (direct t) = A.forward t
forget (h >> g) = A.then-do (forget h) (forget g)

run : {a b : Term n} → Program a b → Sub n 0 → Raw → Raw
run (block h) σ e = on (F.act h σ F.seed) e
run (direct t) σ e = bare e (E.index (sub σ t))
run (h >> g) σ e = run g σ (run h σ e)

erase : {a b : Term n} (p : Program a b) (σ : Sub n 0) (e : Raw) →
        flatten (run p σ e) ≡ F.act (forget p) σ (flatten e)
erase (block h) σ e = flat-on h σ e
erase (direct t) σ e = refl
erase (h >> g) σ e rewrite erase g σ (run h σ e) | erase h σ e = refl

-- The pivot can carry either head. The two lists cannot.
pivot : Bool → Raw → Raw
pivot false e = wrap slot e (P.v tt)
pivot true e = bare e (P.v tt)

stack : Bool → Word → Raw → Raw
stack s [] e = e
stack s (t ∷ w) e = wrap (at s) (stack s w e) (E.index (raw t))

present : Bool → Marked → Raw
present d (mark a b) = stack true b (pivot d (stack false a method))

private
  stack-flat : ∀ s w e → flatten (stack s w e) ≡ F.layer s w (flatten e)
  stack-flat s [] e = refl
  stack-flat s (t ∷ w) e rewrite stack-flat s w e = refl

  stack-seen : ∀ s w e → seen (stack s w e) ≡ seen e
  stack-seen s [] e = refl
  stack-seen s (t ∷ w) e = stack-seen s w e

expanded : ∀ d p → flatten (present d p) ≡ show p
expanded false (mark a b) rewrite stack-flat true b (pivot false (stack false a method))
                                | stack-flat false a method = refl
expanded true (mark a b) rewrite stack-flat true b (pivot true (stack false a method))
                               | stack-flat false a method = refl

head-of : ∀ d p → seen (present d p) ≡ d
head-of false (mark a b) = trans (stack-seen true b (pivot false (stack false a method))) (stack-seen false a method)
head-of true (mark a b) = stack-seen true b (pivot true (stack false a method))

head-eq : ∀ {d f p q} → present d p ~ present f q → d ≡ f
head-eq {d} {f} {p} {q} h = trans (sym (head-of d p)) (trans (stable h) (head-of f q))

word-eq : ∀ {d f p q} → present d p ~ present f q → p ≡ q
word-eq {d} {f} {p} {q} h = W.unique {p = p} {q = q}
  (D.via (D.rev (cast-out (expanded d p))) (D.via (flat h) (cast-out (expanded f q))))

private
  data Plan (n : Nat) : Bool → Bool → Set where
    stay : (s : Bool) → List (Term n) → Plan n s s
    move : Bool → List (Term n) → List (Term n) → Plan n false true

  view : Plan n i j → Sub n 0 → Raw → Raw
  view (stay s a) σ e = stack s (scan σ a) e
  view (move d a b) σ e = stack true (scan σ b) (pivot d (stack false (scan σ a) e))

  follow : Plan n i j → Plan n j o → Plan n i o
  follow (stay s a) (stay .s b) = stay s (b ++ a)
  follow (stay false a) (move d b c) = move d (b ++ a) c
  follow (move d a b) (stay true c) = move d a (c ++ b)

  stacks : ∀ s u v e → stack s u (stack s v e) ≡ stack s (u ++ v) e
  stacks s [] v e = refl
  stacks s (t ∷ u) v e rewrite stacks s u v e = refl

  followed : (p : Plan n i j) (q : Plan n j o) (σ : Sub n 0) (e : Raw) →
    view q σ (view p σ e) ≡ view (follow p q) σ e
  followed (stay s a) (stay .s b) σ e rewrite scan-append σ b a = stacks s (scan σ b) (scan σ a) e
  followed (stay false a) (move d b c) σ e rewrite scan-append σ b a
    | stacks false (scan σ b) (scan σ a) e = refl
  followed (move d a b) (stay true c) σ e rewrite scan-append σ c b = stacks true (scan σ c) (scan σ b) (pivot d (stack false (scan σ a) e))

  tagged : F.Span n i j → Plan n i j
  tagged (F.still s a) = stay s a
  tagged (F.cross a b) = move false a b

  on-layer : ∀ s a b e → on (F.layer s a b) e ≡ stack s a (on b e)
  on-layer s [] b e = refl
  on-layer s (t ∷ a) b e rewrite on-layer s a b e = refl

  on-view : (p : F.Span n i j) (σ : Sub n 0) (e : Raw) →
            on (F.view p σ F.seed) e ≡ view (tagged p) σ e
  on-view (F.still s x) σ e = on-layer s (scan σ x) F.seed e
  on-view (F.cross a b) σ e rewrite on-layer true (scan σ b) (F.core (F.layer false (scan σ a) F.seed)) e
                                 | on-layer false (scan σ a) F.seed e = refl

  by-eq : ∀ {e f} → e ≡ f → e ~ f
  by-eq refl = id

  record Account {a b : Term n} (p : Program a b) (i j : Bool) : Set where
    constructor explain
    field
      layout : Plan n i j
      eq : (σ : Sub n 0) → image σ ≈ z → ∀ {e f} → e ~ f → run p σ e ~ view layout σ f

  account : {a b : Term n} (p : Program a b) → a ≈ F.index-at i → b ≈ F.index-at j →
            Account p i j
  account {i = i} {j = j} (block h) p q with F.interval {i = i} {j = j} h p q
  ... | F.explain plan _ proof = explain (tagged plan) λ σ v {e} {f} h →
    seq (on-eq (proof σ v D.rid) h) (by-eq (on-view plan σ f))
  account {i = true} (direct t) p q with sound p
  ... | ()
  account {i = false} {j = false} (direct t) p q = explain (stay false []) λ σ v h →
    seq (under-bare h (E.preserve (along σ q))) point-law
  account {i = false} {j = true} (direct t) p q = explain (move true [] []) λ σ v h →
    under-bare h (E.preserve (join (along σ q) v))
  account {i = i} {j = j} (h >> g) p q with F.previous {j = j} (forget g) q
  ... | s , y with account {i = i} {j = s} h p y | account {i = s} {j = j} g y q
  ...   | explain a x | explain b z′ = explain (follow a b) λ σ v {e} {f} r →
    seq (z′ σ v (x σ v r)) (by-eq (followed a b σ f))

Open : Nat → Set
Open n = Program (star {n}) z

record Format (p : Open n) : Set where
  constructor format
  field
    tag : Bool
    earlier later : List (Term n)
    result : (σ : Sub n 0) → image σ ≈ z →
             run p σ method ~ present tag (mark (scan σ earlier) (scan σ later))
open Format public

classify : (p : Open n) → Format p
classify p with account {i = false} {j = true} p same same
... | explain (move d a b) eq = format d a b (λ σ v → eq σ v id)

fixed : (p : Open n) (σ : Sub n 0) → image σ ≈ z → seen (run p σ method) ≡ tag (classify p)
fixed p σ v = trans (stable (result (classify p) σ v))
  (head-of (tag (classify p)) (mark (scan σ (earlier (classify p))) (scan σ (later (classify p)))))

to-wrapped : (p : Open n) (σ : Sub n 0) → flatten (run p σ method) ≡ W.out (forget p) σ
to-wrapped p σ = trans (erase p σ method) (sym (F.real (forget p) σ))

-- These two observations jointly reflect equality on the image.
recover : (p : Open n) (σ : Sub n 0) → image σ ≈ z → ∀ {d w} →
          seen (run p σ method) ≡ d → W.out (forget p) σ D.≃ show w →
          run p σ method ~ present d w
recover p σ v {d} {w} head reply = seq eq (by-eq compare)
  where
  c = classify p
  row = mark (scan σ (earlier c)) (scan σ (later c))
  eq = result c σ v
  first : tag c ≡ d
  first = trans (sym (fixed p σ v)) head
  second : row ≡ w
  second = W.unique {p = row} {q = w}
    (D.via (D.rev (cast-out (expanded (tag c) row))) (D.via (D.rev (flat eq))
      (D.via (cast-out (to-wrapped p σ)) reply)))
  compare : present (tag c) row ≡ present d w
  compare = trans (cong (λ t → present t row) first) (cong (present d) second)

build : Bool → List (Term n) → List (Term n) → Open n
build false a b = block (W.layout a b)
build true a b = block (L.prefix a) >> direct z >> block (L.suffix b)

built : ∀ d (a b : List (Term n)) (σ : Sub n 0) → image σ ≈ z →
  seen (run (build d a b) σ method) ≡ d
built false a b σ v = on-seen (F.act (W.layout a b) σ F.seed) method
built true a b σ v = trans (on-seen (F.act (L.suffix b) σ F.seed)
                           (bare (run (block (L.prefix a)) σ method) (E.index (image σ)))) yes
  where
  yes : seen (bare (run (block (L.prefix a)) σ method) (E.index (image σ))) ≡ true
  yes rewrite P.sound (E.preserve v) = refl

module Menu (w : Fin (suc m) → Marked) (kinds : Fin (suc m) → Bool) where
  module M = O.Menu w
  module Min = O.Minimum w

  record Reader (n : Nat) : Set where
    field
      program : Open n
      input : Fin (suc m) → Sub n 0
      fresh : ∀ i → image (input i) ≈ z
      correct : ∀ i → run program (input i) method ~ present (kinds i) (w i)
  open Reader

  uniform : (r : Reader n) → ∀ i j → kinds i ≡ kinds j
  uniform r i j = trans (same-tag i) (sym (same-tag j))
    where
    same-tag : ∀ i → kinds i ≡ tag (classify (program r))
    same-tag i = trans (sym (head-of (kinds i) (w i)))
      (trans (sym (stable (correct r i))) (fixed (program r) (input r i) (fresh r i)))

  lower : Reader n → M.Reader n
  M.Reader.program (lower r) = forget (program r)
  M.Reader.input (lower r) = input r
  M.Reader.fresh (lower r) = fresh r
  M.Reader.correct (lower r) i = D.via (D.rev (cast-out (to-wrapped (program r) (input r i))))
    (D.via (flat (correct r i)) (cast-out (expanded (kinds i) (w i))))

  cost : Reader n → Nat
  cost r = slots (forget (program r))

  least : (r : Reader n) → Min.Rmax + suc Min.L ≤ cost r
  least r = Min.least (lower r)

  bits : Injective w → (r : Reader k) → (∀ i → G.Guarded (input r i)) → suc m ≤ Wall1.BitRequests.power k
  bits distinct r h = M.bits distinct (lower r) h

  module With (d : Bool) (agree : ∀ i → d ≡ kinds i) (capacity : suc m ≤ Wall1.BitRequests.power k) where
    module B = Min.With {k = k} capacity
    a = B.pre-list
    b = B.post-list
    assignments = M.Reader.input B.reader
    live = M.Reader.fresh B.reader

    row : ∀ i → W.out (forget (build d a b)) (assignments i) D.≃ show (w i)
    row i = D.via (cast-out (cong (λ h → W.out h (assignments i)) forget-build))
                  (M.Reader.correct B.reader i)
      where
      forget-build : forget (build d a b) ≡ W.layout a b
      forget-build = eq d
        where
        eq : ∀ t → forget (build t a b) ≡ W.layout a b
        eq true = refl
        eq false = refl

    reader : Reader k
    program reader = build d a b
    input reader = assignments
    fresh reader = live
    correct reader i = recover (build d a b) (assignments i) (live i) {w = w i}
      (trans (built d a b (assignments i) (live i)) (agree i)) (row i)

    guarded : ∀ i → G.Guarded (input reader i)
    guarded = B.guards

    exact : cost reader ≡ Min.Rmax + suc Min.L
    exact = trans (eq d) B.exact
      where
      eq : ∀ t → slots (forget (build t a b)) ≡ slots (W.layout a b)
      eq true = refl
      eq false = refl

-- The two heads agree at the constructor, including after an arbitrary
-- assignment of the auxiliary operations. Only the fresh test sees them.
pin : Raw → Raw
pin method = method
pin (wrap A e t) = wrap (P.plug (D.lift (λ _ → P.pt)) A) (pin e) (P.plug (λ _ → P.pt) t)
pin (bare e t) = bare (pin e) (P.plug (λ _ → P.pt) t)

private
  close : (t : T) → P.plug (λ _ → P.pt) t P.≈ (P.pt {Agda.Builtin.Unit.⊤})
  close (P.v _) = P.same
  close P.pt = P.same
  close (P.rec a b) = P.chain (P.both (close a) (close b)) (P.beta _)

at-point : (e : Raw) → pin e ~ method
at-point method = id
at-point (wrap A e t) = seq (inside P.same (at-point e) (close t)) beta
at-point (bare e t) = seq (under-bare (at-point e) (close t)) point-law


module Two where
  open import LawV2.SelfContainmentGenerativity using (fzero; fsuc; ¬_)

  heads : Fin 2 → Bool
  heads fzero = false
  heads (fsuc fzero) = true

  module Both = Menu (λ _ → mark [] []) heads

  impossible : ¬ Both.Reader n
  impossible r with Both.uniform r fzero (fsuc fzero)
  ... | ()
