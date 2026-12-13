{-# OPTIONS --safe --without-K #-}

module Wall1.Resistance where

-- A two-site model. Admission reads only a private cell and the common
-- head. The old public tape is retained for accountability. Each post
-- is one atomic delivery, with no clock, scheduler or network failures.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; Fin; fzero; fsuc; fin-inj-le
        ; iso; Iso; Injective; iso-to-inj)
open import Wall1.Marginal using (Dec)
open import Wall1.Commitment using (System; Strict; Recoding; module Reach; module Observation; module Requests; module Past)
open System
open Reach using (Steps; stop; step; persist; distinct)
open Iso

data Site : Set where L R : Site

other : Site → Site
other L = R
other R = L

data Cell : Set where
  free : Cell
  locked : Bool → Cell

data Message : Set where
  write : Bool → Message
  endorse : Message

data Move : Set where
  choose : Bool → Move
  send : Message → Move

record Event : Set where
  constructor entry
  field
    source : Site
    body   : Message

Tape = List Event

signal : Tape → Bool
signal [] = false
signal (entry _ (write b) ∷ _) = b
signal (entry _ endorse ∷ xs) = signal xs

record World : Set where
  constructor world
  field left right : Cell
        tape : Tape
open World

cell : World → Site → Cell
cell h L = left h
cell h R = right h

-- The active view can be bounded independently of the length of the
-- tape. The full readable local record additionally includes the tape.
read : World → Site → Cell × Tape
read h i = cell h i , tape h

view : World → Site → Cell × Bool
view h i = cell h i , signal (tape h)

permit : Cell × Bool → Move → Set
permit (free , _) (choose _) = ⊤
permit (free , _) (send _) = ⊥
permit (locked _ , _) (choose _) = ⊥
permit (locked _ , _) (send (write _)) = ⊤
permit (locked b , v) (send endorse) = b ≡ v

check : ∀ v m → Dec (permit v m)
check (free , _) (choose _) = inl tt
check (free , _) (send _) = inr (λ x → x)
check (locked _ , _) (choose _) = inr (λ x → x)
check (locked _ , _) (send (write _)) = inl tt
check (locked false , false) (send endorse) = inl refl
check (locked true , true) (send endorse) = inl refl
check (locked false , true) (send endorse) = inr (λ ())
check (locked true , false) (send endorse) = inr (λ ())

apply : World → Site → Move → World
apply (world a b t) i (send m) = world a b (entry i m ∷ t)
apply (world a b t) L (choose x) = world (locked x) b t
apply (world a b t) R (choose x) = world a (locked x) t

-- Public facts identify the exact record, including its predecessors.
data Seen (u : Tape) : Tape → Set where
  now : Seen u u
  older : ∀ {t e} → Seen u t → Seen u (e ∷ t)

data FactAt : Set where
  secret : Site → Bool → FactAt
  public-entry : Event → Tape → FactAt

present : World → FactAt → Set
present h (secret i b) = cell h i ≡ locked b
present h (public-entry e u) = Seen (e ∷ u) (tape h)

retain : ∀ h i m → permit (view h i) m → ∀ f → present h f → present (apply h i m) f
retain h i (send m) _ (secret L _) p = p
retain h i (send m) _ (secret R _) p = p
retain h i (send m) _ (public-entry _ _) p = older p
retain h L (choose x) _ (public-entry _ _) p = p
retain h R (choose x) _ (public-entry _ _) p = p
retain h L (choose x) _ (secret R _) p = p
retain h R (choose x) _ (secret L _) p = p
retain (world free _ _) L (choose x) _ (secret L _) ()
retain (world (locked _) _ _) L (choose x) () (secret L _) _
retain (world _ free _) R (choose x) _ (secret R _) ()
retain (world _ (locked _) _) R (choose x) () (secret R _) _

arena : System
H arena = World
Offer arena _ = Site × Move
Legal arena h (i , m) = permit (view h i) m
decide arena h (i , m) = check (view h i) m
I arena h ((i , m) , _) = apply h i m
Fact arena = FactAt
Holds arena = present
keep arena h ((i , m) , p) = retain h i m p

module Obs = Observation arena

len : Tape → Nat
len [] = zero
len (_ ∷ t) = suc (len t)

private
  weaken : ∀ {m n} → m ≤ n → m ≤ suc n
  weaken z≤n = z≤n
  weaken (s≤s p) = s≤s (weaken p)

  shorter : ∀ {u t} → Seen u t → len u ≤ len t
  shorter now = ≤-refl
  shorter (older p) = weaken (shorter p)

fresh : ∀ e t → ¬ Seen (e ∷ t) t
fresh e t p = Obs.impossible (shorter p)

strict : Strict arena
strict h ((i , send m) , _) =
  public-entry (entry i m) (tape h) , now , fresh (entry i m) (tape h)
strict (world free _ _) ((L , choose b) , _) = secret L b , refl , (λ ())
strict (world _ free _) ((R , choose b) , _) = secret R b , refl , (λ ())
strict (world (locked _) _ _) ((L , choose b) , ())
strict (world _ (locked _) _) ((R , choose b) , ())

initial : World
initial = world free free []

none : Obs.Finite initial
Obs.Finite.count none = 0
Obs.Finite.mark none ()
Obs.Finite.separate none {()}
Obs.Finite.present none ()
Obs.Finite.covers none (secret L _) ()
Obs.Finite.covers none (secret R _) ()
Obs.Finite.covers none (public-entry _ _) ()

no-reset : ∀ {n h} → Steps arena (suc n) initial h →
           (r : Recoding arena arena) → ¬ (to (Recoding.state r) h ≡ initial)
no-reset t = Obs.no-return strict t none

-- This particular system has a well-founded past at EVERY world.
-- A nonempty commitment trace cannot be mistaken for a passive change
-- of presentation even when a recoding renames all the facts as well.
module Rank where
  open Past arena

  height : World → Nat
  height (world free free t) = len t
  height (world free (locked _) t) = suc (len t)
  height (world (locked _) free t) = suc (len t)
  height (world (locked _) (locked _) t) = suc (suc (len t))

  rise : ∀ h a → height (I arena h a) ≡ suc (height h)
  rise (world free free _) ((i , send _) , _) = refl
  rise (world (locked _) free _) ((i , send _) , _) = refl
  rise (world free (locked _) _) ((i , send _) , _) = refl
  rise (world (locked _) (locked _) _) ((i , send _) , _) = refl
  rise (world free free _) ((L , choose _) , _) = refl
  rise (world free free _) ((R , choose _) , _) = refl
  rise (world free (locked _) _) ((L , choose _) , _) = refl
  rise (world (locked _) free _) ((R , choose _) , _) = refl
  rise (world (locked _) _ _) ((L , choose _) , ())
  rise (world _ (locked _) _) ((R , choose _) , ())

  lower : ∀ {n k h} → Steps arena n k h → height k ≤ height h
  lower stop = ≤-refl
  lower {k = k} (step a t) =
    ≤-trans (subst (height k ≤_) (sym (rise k a)) (weaken ≤-refl)) (lower t)

  earlier : ∀ {n k h} → Steps arena (suc n) k h → suc (height k) ≤ height h
  earlier {k = k} {h} (step a t) = subst (_≤ height h) (rise k a) (lower t)

  smaller : ∀ {n m} → suc n ≤ suc m → n ≤ m
  smaller (s≤s p) = p

  bounded : ∀ n h → height h ≤ n → Founded h
  bounded zero h p = prior (λ k m t → ⊥-elim (absurd (≤-trans (earlier t) p)))
    where
    absurd : ∀ {a} → suc a ≤ zero → ⊥
    absurd ()
  bounded (suc n) h p = prior (λ k m t →
    bounded n k (smaller (≤-trans (earlier t) p)))

  always : ∀ {h k n} → Steps arena (suc n) h k →
           (r : Recoding arena arena) → ¬ (to (Recoding.state r) k ≡ h)
  always {h} = no-return (bounded (height h) h ≤-refl)

prepared : Bool → Bool → World
prepared x y = world (locked x) (locked y) []

prepare : ∀ x y → Steps arena 2 initial (prepared x y)
prepare x y = step ((L , choose x) , tt) (step ((R , choose y) , tt) stop)

-- Neither site needs to read the other's choice to act. Once both
-- have committed, either can keep publishing for any finite horizon.
progress : ∀ i h → Σ Move (permit (view h i))
progress i h with view h i
... | free , _ = choose false , tt
... | locked _ , _ = send (write false) , tt

extend : ∀ i h n → Σ World (Steps arena n h)
extend i h zero = h , stop
extend i h (suc n) with progress i h
... | m , p with extend (other i) (apply h i m) n
... | k , t = k , step ((i , m) , p) t

------------------------------------------------------------------------
-- Causal tests: change only the sender's choice at one fixed world.
-- Every effect below is measured by the receiver's own admissibility.
Can : World → Site → Move → Set
Can h i = permit (view h i)

Cone : World → Site → Set
Cone h i = Σ Move (Can h i)

post : World → Site → Bool → World
post h i b = apply h i (send (write b))

clients : ∀ x y t → World
clients x y t = world (locked x) (locked y) t

ready : ∀ x y t i b → Can (clients x y t) i (send (write b))
ready _ _ _ L _ = tt
ready _ _ _ R _ = tt

-- The losing branch admits no later reconciliation preserving both
-- exact prefixes. Serializing both writes is a DIFFERENT commitment.
exclusive : ∀ {t s a b u} → Seen (a ∷ t) u → Seen (b ∷ s) u → t ≡ s → a ≡ b
exclusive now now _ = refl
exclusive {t} {b = b} now (older q) refl = ⊥-elim (fresh b t q)
exclusive {t} {a = a} (older p) now refl = ⊥-elim (fresh a t p)
exclusive (older p) (older q) eq = exclusive p q eq

conflict : ∀ h i {n m k} → Steps arena n (post h i false) k →
           Steps arena m (post h i true) k → ⊥
conflict h i f g = apart (exclusive
  (persist f (public-entry (entry i (write false)) (tape h)) now)
  (persist g (public-entry (entry i (write true)) (tape h)) now) refl)
  where
  apart : ¬ (entry i (write false) ≡ entry i (write true))
  apart ()

-- Distinguish the sizes of the legal cones even under an arbitrary
-- relabeling of the executable alternatives and of their evidence.
Options : Bool → Bool → Set
Options b x = Σ Move (permit (locked b , x))

three : ∀ b → Fin 3 → Options b b
three b fzero = send endorse , refl
three b (fsuc fzero) = send (write false) , tt
three b (fsuc (fsuc fzero)) = send (write true) , tt

label : Move → Fin 3
label (send (write false)) = fsuc fzero
label (send (write true)) = fsuc (fsuc fzero)
label _ = fzero

recover : ∀ b x → label (fst (three b x)) ≡ x
recover b fzero = refl
recover b (fsuc fzero) = refl
recover b (fsuc (fsuc fzero)) = refl

two : ∀ {b x} → ¬ (b ≡ x) → Options b x → Fin 2
two ne (send endorse , eq) = ⊥-elim (ne eq)
two _ (send (write false) , _) = fzero
two _ (send (write true) , _) = fsuc fzero

embed-two : ∀ {b x} → Fin 2 → Options b x
embed-two fzero = send (write false) , tt
embed-two (fsuc fzero) = send (write true) , tt

small : ∀ {b x} (ne : ¬ (b ≡ x)) (a : Options b x) → embed-two (two ne a) ≡ a
small ne (send endorse , eq) = ⊥-elim (ne eq)
small ne (send (write false) , _) = refl
small ne (send (write true) , _) = refl

gap : ∀ b {c x} → ¬ (c ≡ x) → Iso (Options b b) (Options c x) → ⊥
gap b ne e = Obs.impossible (fin-inj-le f inj)
  where
  f : Fin 3 → Fin 2
  f i = two ne (to e (three b i))
  inj : Injective f
  inj {i} {j} eq = trans (sym (recover b i)) (trans
    (cong (λ a → label (fst a)) (iso-to-inj e
      (trans (sym (small ne _)) (trans (cong embed-two eq) (small ne _))))) (recover b j))

-- Interventions include two legal alternatives, a common probe and a
-- proof that even arbitrary renaming cannot erase their difference.
record Affects (h : World) (i j : Site) : Set where
  field
    yes no : Bool
    allowed : ∀ b → Can h i (send (write b))
    opens : Can (post h i yes) j (send endorse)
    shuts : ¬ Can (post h i no) j (send endorse)
    changes : Iso (Cone (post h i yes) j) (Cone (post h i no) j) → ⊥

flip : Bool → Bool
flip false = true
flip true = false

unequal : ∀ b → ¬ (b ≡ flip b)
unequal true ()
unequal false ()

-- In BOTH directions, for every inherited tape and both secret choices.
reciprocal : ∀ x y t i → Affects (clients x y t) i (other i)
reciprocal x y t L = record { yes = y ; no = flip y ; allowed = ready x y t L
                            ; opens = refl ; shuts = unequal y ; changes = gap y (unequal y) }
reciprocal x y t R = record { yes = x ; no = flip x ; allowed = ready x y t R
                            ; opens = refl ; shuts = unequal x ; changes = gap x (unequal x) }

-- An actual feedback trace in addition to the counterfactual pairs.
-- Initially both have three choices. L writes true, R loses endorsement.
-- R can still act and restores L's endorsement by writing false.
h₀ = prepared false false
h₁ = post h₀ L true
h₂ = post h₁ R false

trace : Steps arena 2 h₀ h₂
trace = step ((L , send (write true)) , tt) (step ((R , send (write false)) , tt) stop)

lost : Can h₀ R (send endorse) × ¬ Can h₁ R (send endorse)
lost = refl , (λ ())

gained : ¬ Can h₁ L (send endorse) × Can h₂ L (send endorse)
gained = (λ ()) , refl

restored-signal : signal (tape h₀) ≡ signal (tape h₂)
restored-signal = refl

changed-history : ¬ (h₀ ≡ h₂)
changed-history = distinct strict trace

-- No one unmarked choice space can serve both roles here.
different : ¬ Iso (Cone (prepared false true) L) (Cone (prepared false true) R)
different = gap false (λ ())

-- Nor can either site's private view, even given the COMPLETE public
-- tape, suffice to predict the other's cone up to arbitrary bijection.
-- Both pairs of worlds used in the proof are reachable by prepare.
record Predict (i : Site) : Set₁ where
  field
    answer : Cell × Tape → Set
    correct : ∀ x y → Iso (Cone (prepared x y) (other i))
                           (answer (read (prepared x y) i))

join : ∀ {X Y Z} → Iso X Z → Iso Y Z → Iso X Y
join a b = iso (λ x → from b (to a x)) (λ y → from a (to b y))
  (λ y → trans (cong (from b) (to-from a (to b y))) (from-to b y))
  (λ x → trans (cong (from a) (to-from b (to a x))) (from-to a x))

private-information : ∀ i → Predict i → ⊥
private-information L p = gap false (λ ()) (join (Predict.correct p false false)
                                                  (Predict.correct p false true))
private-information R p = gap false (λ ()) (join (Predict.correct p false false)
                                                  (Predict.correct p true false))

------------------------------------------------------------------------
-- Swapping the owners, their private cells and all public signatures
-- gives a recoding of the entire system (not an exchange of cells in
-- an ongoing history). It preserves the original test and its answer.
module Rename where
  twice : ∀ i → other (other i) ≡ i
  twice L = refl
  twice R = refl

  swap : Event → Event
  swap (entry i m) = entry (other i) m

  mirror : Tape → Tape
  mirror [] = []
  mirror (e ∷ t) = swap e ∷ mirror t

  back : ∀ t → mirror (mirror t) ≡ t
  back [] = refl
  back (entry L m ∷ t) = cong (entry L m ∷_) (back t)
  back (entry R m ∷ t) = cong (entry R m ∷_) (back t)

  current : ∀ t → signal (mirror t) ≡ signal t
  current [] = refl
  current (entry i (write b) ∷ t) = refl
  current (entry i endorse ∷ t) = current t

  flipWorld : World → World
  flipWorld (world a b t) = world b a (mirror t)

  undo : ∀ h → flipWorld (flipWorld h) ≡ h
  undo (world a b t) = cong (world a b) (back t)

  sameView : ∀ h i → view h i ≡ view (flipWorld h) (other i)
  sameView h L = cong (λ v → left h , v) (sym (current (tape h)))
  sameView h R = cong (λ v → right h , v) (sym (current (tape h)))

  localIso : ∀ {v w} → v ≡ w → (m : Move) → Iso (permit v m) (permit w m)
  localIso refl m = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

  module At (h : World) where
    gate : ∀ i m → Iso (Can h i m) (Can (flipWorld h) (other i) m)
    gate i = localIso (sameView h i)

    go : A arena h → A arena (flipWorld h)
    go ((i , m) , p) = (other i , m) , to (gate i m) p

    reverse : A arena (flipWorld h) → A arena h
    reverse ((L , m) , p) = (R , m) , from (gate R m) p
    reverse ((R , m) , p) = (L , m) , from (gate L m) p

    rightInv : ∀ a → go (reverse a) ≡ a
    rightInv ((L , m) , p) = cong (λ q → (L , m) , q) (to-from (gate R m) p)
    rightInv ((R , m) , p) = cong (λ q → (R , m) , q) (to-from (gate L m) p)

    leftInv : ∀ a → reverse (go a) ≡ a
    leftInv ((L , m) , p) = cong (λ q → (L , m) , q) (from-to (gate L m) p)
    leftInv ((R , m) , p) = cong (λ q → (R , m) , q) (from-to (gate R m) p)

  mark : FactAt → FactAt
  mark (secret i b) = secret (other i) b
  mark (public-entry e t) = public-entry (swap e) (mirror t)

  undoMark : ∀ f → mark (mark f) ≡ f
  undoMark (secret L _) = refl
  undoMark (secret R _) = refl
  undoMark (public-entry (entry L m) t) = cong (public-entry (entry L m)) (back t)
  undoMark (public-entry (entry R m) t) = cong (public-entry (entry R m)) (back t)

  mirrorSeen : ∀ {s t} → Seen s t → Seen (mirror s) (mirror t)
  mirrorSeen now = now
  mirrorSeen (older p) = older (mirrorSeen p)

  carry : ∀ h f → present h f → present (flipWorld h) (mark f)
  carry h (secret L b) p = p
  carry h (secret R b) p = p
  carry h (public-entry e t) p = mirrorSeen p

  symmetry : Recoding arena arena
  Recoding.state symmetry = iso flipWorld flipWorld undo undo
  Recoding.act symmetry h = iso (At.go h) (At.reverse h) (At.rightInv h) (At.leftInv h)
  Recoding.square symmetry h ((i , send m) , p) = refl
  Recoding.square symmetry h ((L , choose b) , p) = refl
  Recoding.square symmetry h ((R , choose b) , p) = refl
  Recoding.facts symmetry = iso mark mark undoMark undoMark
  Recoding.preserve symmetry = carry
  Recoding.reflect symmetry h f p =
    subst (λ g → present g f) (undo h)
      (subst (present (flipWorld (flipWorld h))) (undoMark f)
             (carry (flipWorld h) (mark f) p))

  flipOffer : Site × Move → Site × Move
  flipOffer (i , m) = other i , m

  undoOffer : ∀ a → flipOffer (flipOffer a) ≡ a
  undoOffer (i , m) = cong (λ j → j , m) (twice i)

  -- This covers rejected offers as well as integrated acts.
  module Raw = Requests symmetry (λ h → iso flipOffer flipOffer undoOffer undoOffer)
                       (λ h a → refl)
  open Raw public using (same-answer)

------------------------------------------------------------------------
-- Arbitrarily many relays, two channel names between any two sites.
-- No equations identify routes. Trivial loop action is a theorem about
-- the values, not an assumption that there is only one path.
data Route (i : Site) : Site → Set where
  here : Route i i
  hop : ∀ {j} (k : Site) (channel : Bool) → Route i j → Route i k

direct alternate : Route L R
direct = hop R false here
alternate = hop R true here

circuit : Route L L
circuit = hop L true direct

module Frames (X : Set) (F : Site → Set) (frame : ∀ i → Iso X (F i)) where
  put : ∀ i → X → F i
  put i = to (frame i)

  get : ∀ i → F i → X
  get i = from (frame i)

  relay : ∀ {i j} → Route i j → F i → F j
  relay here x = x
  relay (hop {j} k _ w) x = put k (get j (relay w x))

  transfer : ∀ {i j} (w : Route i j) x → relay w (put i x) ≡ put j x
  transfer here x = refl
  transfer (hop {j} k _ w) x = cong (put k)
    (trans (cong (get j) (transfer w x)) (from-to (frame j) x))

  normalized : ∀ {i j} (w : Route i j) x → relay w x ≡ put j (get i x)
  normalized {i} w x = trans (cong (relay w) (sym (to-from (frame i) x)))
                              (transfer w (get i x))

  flat : ∀ {i} (w : Route i i) x → relay w x ≡ x
  flat {i} w x = trans (normalized w x) (to-from (frame i) x)

  perform : (X → X) → ∀ i → F i → F i
  perform f i x = put i (f (get i x))

  -- Any common public update commutes, including non-invertible ones.
  square : ∀ {i j} (w : Route i j) (f : X → X) x →
    relay w (perform f i x) ≡ perform f j (relay w x)
  square {i} {j} w f x = trans (transfer w (f (get i x)))
    (cong (λ y → put j (f y)) (sym (trans (cong (get j) (normalized w x))
                                           (from-to (frame j) (get i x)))))

-- The overlapping record is exactly the tape. Local cells are kept by
-- their owners. There is a unique compatible global world given any
-- pair of views with matching public parts.
module Overlap where
  glue : Cell → Cell → Tape → World
  glue = world

  unique : ∀ a b t h → read h L ≡ (a , t) → read h R ≡ (b , t) → h ≡ glue a b t
  unique a b t (world .a c .t) refl q = cong (λ x → world a x t) (cong _×_.proj₁ q)

  module Public (F : Site → Set) (frame : ∀ i → Iso Tape (F i)) where
    open Frames Tape F frame public

    -- Decoding a message's full updated log at either site reproduces
    -- the actual new overlap. The only information transmitted need be
    -- the event itself when both sites already hold the old log.
    deliver : ∀ {i j} (h : World) (w : Route i j) (m : Message) →
      Can h i (send m) →
      relay w (put i (tape (apply h i (send m)))) ≡
      perform (entry i m ∷_) j (put j (tape h))
    deliver {i} {j} h w m _ = trans (transfer w (entry i m ∷ tape h))
      (cong (λ u → put j (entry i m ∷ u)) (sym (from-to (frame j) (tape h))))

    decide-at : ∀ j → Cell → F j → Move → Set
    decide-at j c x m = permit (c , signal (get j x)) m

    received : ∀ {i j} (w : Route i j) (h : World) (m : Move) →
      Iso (decide-at j (cell h j) (relay w (put i (tape h))) m) (Can h j m)
    received {i} {j} w h m = Rename.localIso
      (cong (λ u → cell h j , signal u)
        (trans (cong (get j) (transfer w (tape h))) (from-to (frame j) (tape h)))) m

  -- At R the raw spelling reverses all owners in the event stream.
  -- A channel can change the wire value even though every loop is idle.
  coding : ∀ (i : Site) → Iso Tape Tape
  coding L = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  coding R = iso Rename.mirror Rename.mirror Rename.back Rename.back

  module Wire = Public (λ _ → Tape) coding

  raw-change : ¬ (Wire.relay direct (tape h₁) ≡ tape h₁)
  raw-change ()

  -- One reachable history witnesses all three conditions simultaneously.
  record Witness (h : World) : Set where
    field
      reachable : Steps arena 2 initial h
      affects : ∀ i → Affects h i (other i)
      no-merge : ¬ Iso (Cone h L) (Cone h R)
      trivial : ∀ (i : Site) (w : Route i i) x → Wire.relay w x ≡ x

  counterexample : Witness (prepared false true)
  counterexample = record { reachable = prepare false true
                          ; affects = reciprocal false true []
                          ; no-merge = different
                          ; trivial = λ i → Wire.flat }
