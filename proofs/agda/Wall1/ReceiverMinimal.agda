{-# OPTIONS --safe --without-K #-}

module Wall1.ReceiverMinimal where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊥-elim; ⊤; tt; _×_; _,_; sym; trans; cong; subst
        ; Injective; Iso; iso; iso-to-inj; c-iface; disp-underivable
        ; AcceptS0; accept-S0)
open _×_ using (proj₁; proj₂)
open Iso using (to)
open import Wall1.Marginal using (Prime; here)
open import Wall1.TwoRegimes using (Agenda; Proposal; Survey; Cone; module Select)
import Wall1.OccupiedSlots as Slots
import Wall1.EssentialUse as Essential

-- A local interface model. The supplied active use is to form the
-- original argument for a client after retiring its source. Before that
-- retirement the two readings (x,y) and (y,z) coexist. Afterwards the
-- basis at the receiving site has (y,z) and all functions on that pair.
-- A paid clause can retain one more reading while both sources are
-- present. Its result is public to the client on the enlarged interface.
-- This is a test of what follows from a use, not its autonomous creation.

module Case (X Y Z : Set) (a b : X) (apart : ¬ (a ≡ b)) (y : Y) (z : Z) where
  module J = Slots.Joint X Y Z
  Row = J.Three
  View = Y × Z

  -- The missing input is x. With y already available it suffices to
  -- pose any old client at (x,y), including a dependent one.
  record Poses {R : Set} (send : Row → R) : Set where
    constructor poses
    field
      arg : R → X
      exact : ∀ w → arg (send w) ≡ proj₁ w
  open Poses

  no-pair : ¬ Poses J.right
  no-pair p = apart (J.occupied y z (arg p) (λ x → exact p (x , (y , z))) a b)

  -- This exclusion even admits arbitrary preprocessing of the receiver.
  no-recode : {R : Set} (f : View → R) → ¬ Poses (λ w → f (J.right w))
  no-recode f p = no-pair (poses (λ v → arg p (f v)) (exact p))

  -- No bound on the storage type. Once both requirements hold,
  -- arbitrary dependent clients can use the received data alone.
  module Restore {R : Set} (write : Row → R) (receive : R → View)
                 (covers : ∀ w → receive (write w) ≡ J.right w)
                 (d : Poses write) where
    input : R → X × Y
    input t = arg d t , proj₁ (receive t)

    correct : ∀ w → input (write w) ≡ J.left w
    correct w = trans (cong (λ x → x , proj₁ (receive (write w))) (exact d w))
      (cong (λ v → proj₁ w , proj₁ v) (covers w))

    module Client (P : X × Y → Set) (ask : ∀ xy → P xy) where
      run : (t : R) → P (input t)
      run t = ask (input t)

      replay : ∀ w → subst P (correct w) (run (write w)) ≡ ask (J.left w)
      replay w = transport (correct w)
        where
          transport : ∀ {s t} (e : s ≡ t) → subst P e (ask s) ≡ ask t
          transport refl = refl

    module Storage = J.Storage input receive (λ _ → refl) write correct covers

    -- A split surjection excludes unreachable states. Together with
    -- input formation it forces exactly the three readings up to Iso.
    minimal : ((t : R) → Σ Row (λ w → write w ≡ t)) → Iso Row R
    minimal onto = iso write Storage.U.both inverse Storage.recover
      where
        inverse : ∀ t → write (Storage.U.both t) ≡ t
        inverse t with onto t
        ... | w , e = trans (cong (λ s → write (Storage.U.both s)) (sym e))
                            (trans (cong write (Storage.recover w)) e)

  -- Deletion is transported with the public task. All invertible
  -- recodings of the remaining view and requested argument are spellings
  -- of that task. Survives tests input formation, before client evaluation.
  Spelling = Iso View View × Iso X X
  Survives : Spelling → Set
  Survives (v , x) =
    Σ (View → X) (λ d → ∀ w → d (to v (J.right w)) ≡ to x (proj₁ w))

  module Erase = Essential.Orbit {Spelling} (λ _ _ → ⊤)
    (λ _ → tt) (λ _ → tt) (λ _ _ → tt) Survives

  essential : ∀ s → Erase.Must s
  essential _ (v , x) _ (d , ok) =
    apart (iso-to-inj x (trans (sym (ok (a , (y , z)))) (ok (b , (y , z)))))

  -- Candidates may choose ANY X-valued encoder. The old pair is fixed
  -- by pre-existing observations. Its preservation is definitional.
  data Plan : Set where
    omit : Plan
    add : (Row → X) → Plan

  Payload : Plan → Set
  Payload omit = View
  Payload (add _) = X × View

  send : (p : Plan) → Row → Payload p
  send omit = J.right
  send (add f) w = f w , J.right w

  pair : (p : Plan) → Payload p → View
  pair omit v = v
  pair (add _) t = proj₂ t

  keeps : ∀ p w → pair p (send p w) ≡ J.right w
  keeps omit _ = refl
  keeps (add _) _ = refl

  -- No dead states. The model's constitutive check also requires the
  -- above erasure test for every paid access. No full CL1–CL5 checker
  -- or automatic contextual polarity assignment is assumed here.
  Paid : Plan → Set
  Paid omit = ⊥
  Paid (add _) = ⊤

  Admissible : Plan → Set
  Admissible p =
    ((t : Payload p) → Σ Row (λ w → send p w ≡ t)) ×
    (Paid p → ∀ s → Erase.Must s)

  -- Every successful input former actually depends on the extra
  -- reading. Two reachable inputs differ there alone and its results
  -- differ. Do not assume that every paid clause is automatically used.
  Uses : (p : Plan) → Poses (send p) → Set
  Uses omit _ = ⊥
  Uses (add f) d =
    let u = a , (y , z)
        v = b , (y , z)
    in ¬ (f u ≡ f v) × ¬ (arg d (send (add f) u) ≡ arg d (send (add f) v))

  depends : ∀ f (d : Poses (send (add f))) → Uses (add f) d
  depends f d =
    (λ eq → differs (cong (λ x → arg d (x , (y , z))) eq)) , differs
    where
      u : Row
      u = a , (y , z)
      v : Row
      v = b , (y , z)
      differs : ¬ (arg d (send (add f) u) ≡ arg d (send (add f) v))
      differs eq = apart (trans (sym (exact d u)) (trans eq (exact d v)))

  conservative : ∀ p (d : Poses (send p)) →
                 ((k : ⊤) → Uses p d → ¬ Paid p) → Poses J.right
  conservative omit d _ = d
  conservative (add f) d avoid = ⊥-elim (avoid tt (depends f d) tt)

  agenda : Agenda
  agenda = record
    { Question = ⊤ ; kind = λ _ → c-iface
    ; Old = λ _ → Poses J.right ; Missing = λ _ → ¬ Poses J.right
    ; exclusive = λ _ d miss → miss d }

  survey : Survey agenda
  survey = record
    { listed = tt ∷ [] ; report = λ _ → disp-underivable no-pair }

  offer : Plan → Proposal agenda
  offer p = record
    { Clause = ⊤ ; Paid = λ _ → Paid p ; Admissible = Admissible p
    ; Fills = λ _ → Poses (send p) ; Uses = λ d _ → Uses p d
    ; unpaid = conservative p }

  -- Strict loss of information on actual inputs. Includes the only
  -- literal proper deletion of the selected single clause and also
  -- arbitrary partial encodings that merge previously distinct inputs.
  Part : Plan → Plan → Set
  Part p q =
    (∀ u v → send q u ≡ send q v → send p u ≡ send p v) ×
    Σ Row (λ u → Σ Row (λ v → (send p u ≡ send p v) × ¬ (send q u ≡ send q v)))

  cost : Plan → Nat
  cost omit = 0
  cost (add _) = 1

  cone : Cone agenda
  cone = record
    { X = Plan ; offer = offer ; Part = Part ; Test = ⊤
    ; before = λ _ → Poses J.right ; after = λ p _ → Poses (send p)
    ; weakening = λ p _ d → poses (λ t → arg d (pair p t))
        (λ w → trans (cong (arg d) (keeps p w)) (exact d w))
    ; burden = cost ; Critical = λ _ _ → ⊤ }

  module S = Select survey cone

  -- Any sufficient proposal has to encode the whole triple injectively.
  -- Hence even a different, strictly coarser encoding cannot suffice.
  faithful : ∀ p → S.Enough p → Injective (send p)
  faithful p (S.extend clear _ _) = ⊥-elim (no-pair (clear tt))
  faithful p (S.settle _ _ fill) = R.Storage.faithful
    where
      module R = Restore (send p) (pair p) (keeps p) (fill tt no-pair)

  exact-size : ∀ p → S.Enough p → Iso Row (Payload p)
  exact-size p (S.extend clear _ _) = ⊥-elim (no-pair (clear tt))
  exact-size p (S.settle _ admissible fill) = R.minimal (proj₁ admissible)
    where
      module R = Restore (send p) (pair p) (keeps p) (fill tt no-pair)

  prime : ∀ q → Prime Part S.Enough q
  prime q p (_ , (u , (v , (same , diff)))) good =
    diff (cong (send q) (faithful p good same))

  retain : Plan
  retain = add proj₁

  proper : Part omit retain
  proper = (λ _ _ → cong proj₂) ,
    ((a , (y , z)) , ((b , (y , z)) , (refl , λ e → apart (cong proj₁ e))))

  realize : Poses (send retain)
  realize = poses proj₁ (λ _ → refl)

  active : AcceptS0 (Cone.G cone retain)
  active = accept-S0 tt no-pair ((λ t → t , refl) , (λ _ → essential))
    (λ _ _ → realize) (λ _ _ → tt , (no-pair , depends proj₁ realize))

  eligible : S.Eligible retain
  eligible = S.advance-debt ((λ _ → here) , (λ _ → tt)) active (prime retain)

  -- One model with a genuine proper component, a guarded prime step,
  -- and no decoder on the predesignated receiving positions.
  separation : Part omit retain × S.Eligible retain × ¬ Poses J.right
  separation = proper , (eligible , no-pair)

-- Two input values suffice. Here the fixed legacy interface literally
-- reads (y,y). Its second answer is prescribed by the contract, with
-- no independent z and no additional information in the unit factor.
-- If replacement by (y,x) is allowed, this fixed-view test does not
-- rule it out. Minimality concerns information, not serialized length.
module Diagonal (X : Set) (a b : X) (apart : ¬ (a ≡ b)) where
  module C = Case X X ⊤ a b apart a tt

  write : X × X → C.Row
  write (x , y) = x , (y , tt)

  two-inputs : Iso (X × X) C.Row
  two-inputs = iso write C.J.left (λ _ → refl) (λ _ → refl)

  duplicate : C.View → X × X
  duplicate (y , _) = y , y

  legacy : X × X → X × X
  legacy xy = duplicate (C.pair C.retain (C.send C.retain (write xy)))

  fixed : ∀ x y → legacy (x , y) ≡ (y , y)
  fixed _ _ = refl

  PairDecoder : Set
  PairDecoder = Σ (X × X → X) (λ read → ∀ xy → read (legacy xy) ≡ proj₁ xy)

  no-legacy : ¬ PairDecoder
  no-legacy (read , ok) = C.no-recode duplicate (C.poses read (λ w → ok (C.J.left w)))

  retained : ∀ xy → C.J.left (C.send C.retain (write xy)) ≡ xy
  retained _ = refl

  separation : C.Part C.omit C.retain × C.S.Eligible C.retain × ¬ PairDecoder
  separation = C.proper , (C.eligible , no-legacy)

  -- Now leave the second answer unspecified. Two *readings* of the
  -- very same eligible state preserve the shared value and the old
  -- caller's whole input. The projection to be tested is extra data.
  -- If a public equation already fixes that projection, changing it
  -- is a change of contract, not a change of spelling.
  module Open where
    local : C.Row → X × X
    local (x , (y , _)) = y , x

    via : C.Row → X × X
    via w = duplicate (C.pair C.retain w)

    same-shared : ∀ w → proj₁ (local w) ≡ proj₁ (via w)
    same-shared w = refl

    Owes : (C.Row → X × X) → Set
    Owes f = Σ (X × X → X) (λ d → ∀ w → d (f w) ≡ proj₁ w)

    works : Owes local
    works = proj₂ , λ _ → refl

    fails : ¬ Owes via
    fails (d , ok) = no-legacy (d , λ xy → ok (write xy))

    -- The local pair encodes exactly as much information as the full
    -- state. Repacking into it need not be a strict loss of information.
    repack : Iso C.Row (X × X)
    repack = iso local (λ p → write (proj₂ p , proj₁ p)) (λ _ → refl) (λ _ → refl)

false≠true : ¬ (false ≡ true)
false≠true ()

module Bits = Case Bool Bool Bool false true false≠true false true
module TwoBits = Diagonal Bool false true false≠true
