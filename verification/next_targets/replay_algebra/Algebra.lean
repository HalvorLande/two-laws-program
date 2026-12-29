import Capacity
import Bounded

/- Exact deterministic replay cost for a fixed pair of calls. -/
open TurnOrders
namespace Algebra

abbrev Bits := Nat → Bool
abbrev Order := Nat → Bool
abbrev Signal (m : Nat) := State → Fin m
abbrev History (m : Nat) := Nat → Option (Fin m × Bool)
abbrev Decode (m : Nat) := Nat → History m → Fin m → Capacity.Pair

variable {X : Type} {m n : Nat}

def Fair (s : Order) := ∀ w N, ∃ t, N ≤ t ∧ s t = w

def past (s : Order) (w : Bool) (E : Signal m) (f : Bits) (t : Nat) : History m :=
  fun i => if i < t ∧ s i = w then some (E (path f i), f i) else none

def Exact (s : Order) (E : Signal m) (D : Decode m) :=
  ∀ f t, D t (past s (s t) E f t) (E (path f t)) = Capacity.quotes f t

def Same (s : Order) (w : Bool) (E : Signal m) (f g : Bits) (M : Nat) :=
  ∀ t, t ≤ M → s t = w → E (path f t) = E (path g t) ∧ f t = g t

def Replays (counted : Bool) (s : Order) (E : Signal m) (A B : X → X) :=
  ∀ (w : Bool) (f : Bits) (i k : Nat), ∃ M, ∀ g, Same s w E f g M →
    (counted = true → tally g i k = tally f i k) →
    ∀ x, batch A B g i k x = batch A B f i k x

def CapacityFor (counted : Bool) (m : Nat) (A B : X → X) :=
  ∀ s, Fair s → ∃ (E : Signal m) (D : Decode m), Exact s E D ∧ Replays counted s E A B

def Commutes (A B : X → X) := ∀ x, A (B x) = B (A x)

-- Encode at a larger alphabet without changing the information.
theorem widen {c : Bool} {A B : X → X} (le : m ≤ n)
    (h : CapacityFor c m A B) : CapacityFor c n A B := by
  intro s fair
  obtain ⟨E,D,q,r⟩ := h s fair
  let put : Fin m → Fin n := fun i => ⟨i.val, by omega⟩
  let get : Fin n → Fin m := fun j => if a : j.val < m then ⟨j.val,a⟩ else E (path (fun _ => false) 0)
  have inv (i : Fin m) : get (put i) = i := by simp [get,put]
  let E' : Signal n := fun x => put (E x)
  let unpack : History n → History m := fun H i => (H i).map (fun p => (get p.1,p.2))
  refine ⟨E',fun t H y => D t (unpack H) (get y),?_,?_⟩
  · intro f t
    have eq : unpack (past s (s t) E' f t) = past s (s t) E f t := by
      funext i
      unfold unpack past
      split <;> simp [E',inv]
    change D t (unpack _) (get (put _)) = _
    rw [eq,inv,q]
  · intro w f i k
    obtain ⟨M,b⟩ := r w f i k
    refine ⟨M,fun g a => b g ?_⟩
    intro t lt ht
    obtain ⟨u,v⟩ := a t lt ht
    exact ⟨by simpa [E',inv] using congrArg get u,v⟩

theorem floor_four {c : Bool} {A B : X → X}
    (h : CapacityFor c m A B) : 4 ≤ m := by
  by_cases bound : m ≤ 3
  · have fair : Fair Bounded.start := by
      intro w N
      obtain ⟨_,a⟩ := Bounded.start_gap w
      obtain ⟨t,lo,_,ht⟩ := a N
      exact ⟨t,lo,ht⟩
    obtain ⟨E,D,q,_⟩ := widen bound h _ fair
    exfalso
    apply Bounded.need_four (fun f => E (path f 4)) (D 4 (fun _ => none))
    intro f
    have eq : past Bounded.start (Bounded.start 4) E f 4 = fun _ => none := by
      funext i
      unfold past
      split
      · next a => have u := Bounded.first.2 i a.1; rw [Bounded.first.1] at a; simp [u] at a
      · rfl
    have a := q f 4
    rw [eq] at a
    exact a
  · omega

-- The previous own writes are all false on the two adversarial histories.
theorem locked_pair {E : Signal 7} {D : Decode 7} (q : Exact Capacity.sparse E D) :
    ∃ f g, f 0 = false ∧ f 1 = true ∧ g 0 = true ∧ g 1 = false ∧
      ∀ M, Same Capacity.sparse true E f g M := by
  let U : Capacity.Code := fun f t => E (path f t)
  let V : Capacity.Decoder := fun t z => D t (fun i => (z i).map (fun a => (a,false)))
  have ok : Capacity.WithMemory U V := by
    intro f zero t ht
    have eq : past Capacity.sparse (Capacity.sparse t) E f t =
        fun i => (Capacity.prefixOf (U f) t i).map (fun a => (a,false)) := by
      funext i
      unfold past Capacity.prefixOf
      rw [ht]
      split
      · next a => simp [U,zero i a.2]
      · rfl
    have a := q f t
    rw [eq] at a
    exact a
  let p := Capacity.targets V
  refine ⟨Capacity.world p false,Capacity.world p true,rfl,rfl,rfl,rfl,?_⟩
  intro M t _ ht
  exact ⟨(Capacity.locked U V ok false t ht).trans (Capacity.locked U V ok true t ht).symm,
    (Capacity.force p false t ht).2.trans (Capacity.force p true t ht).2.symm⟩

theorem must_commute {A B : X → X} (le : m ≤ 7)
    (h : CapacityFor true m A B) : Commutes A B := by
  obtain ⟨_,_,q,r⟩ := widen le h Capacity.sparse Capacity.fair
  obtain ⟨f,g,f0,f1,g0,g1,a⟩ := locked_pair q
  obtain ⟨M,b⟩ := r true f 0 2
  have same := b g (a M) (fun _ => by simp [tally,f0,f1,g0,g1])
  simpa [Commutes,batch,f0,f1,g0,g1] using same

theorem must_equal {A B : X → X} (le : m ≤ 7)
    (h : CapacityFor false m A B) : A = B := by
  obtain ⟨_,_,q,r⟩ := widen le h Capacity.sparse Capacity.fair
  obtain ⟨f,g,f0,_,g0,_,a⟩ := locked_pair q
  obtain ⟨M,b⟩ := r true f 0 1
  funext x
  simpa [batch,f0,g0] using (b g (a M) (by simp) x).symm
end Algebra

namespace Algebra
open TurnOrders
variable {X : Type}

def iter (A : X → X) : Nat → X → X
  | 0, x => x
  | n+1,x => iter A n (A x)

theorem iter_move {A B : X → X} (h : Commutes A B) (n : Nat) (x : X) :
    B (iter A n x) = iter A n (B x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iter,ih,← h]; rfl

theorem bounded (f : Bits) (i k : Nat) : tally f i k ≤ k := by
  induction k generalizing i with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := ih (i+1)
    rw [tally]
    split <;> omega

-- Normal form determined by the length and one total.
theorem normal {A B : X → X} (h : Commutes A B) (f : Bits) (i k : Nat) (x : X) :
    batch A B f i k x = iter B (tally f i k) (iter A (k - tally f i k) x) := by
  induction k generalizing i x with
  | zero => rfl
  | succ k ih =>
    rw [batch,ih,tally]
    have u := bounded f (i+1) k
    cases f i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [show k+1 - tally f (i+1) k = k - tally f (i+1) k + 1 by omega]; rfl
    | true =>
      simp only [↓reduceIte]
      rw [Nat.add_comm 1, Nat.add_sub_add_right,← iter_move h]; rfl

def encode : Bool × Bool → Fin 4
  | (false,false) => 0
  | (false,true) => 1
  | (true,false) => 2
  | (true,true) => 3

def decode (u : Fin 4) : Bool × Bool := (decide (u.val ≥ 2),decide (u.val % 2 = 1))

theorem inv (p : Bool × Bool) : decode (encode p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem four_suffices {A B : X → X} (c : Bool) (pc : if c then Commutes A B else A = B) :
    CapacityFor c 4 A B := by
  intro _ _
  refine ⟨fun x => encode (hd x.log, hd x.cursor),fun _ _ a => decode a,?_,?_⟩
  · intro f t
    simp only [path_eq,inv,Capacity.quotes]
  · intro w f i k
    refine ⟨0,fun g _ agree x => ?_⟩
    cases c with
    | true =>
      change Commutes A B at pc
      rw [normal pc,normal pc,agree rfl]
    | false =>
      change A = B at pc
      subst B
      clear agree
      induction k generalizing i x with
      | zero => rfl
      | succ k ih => simp only [batch,ite_self]; exact ih _ _

abbrev Triple := (Bool × Bool) × Bool

def pack (v : Triple) : Fin 8 :=
  ⟨2*(encode v.1).val + (if v.2 then 1 else 0),by split <;> omega⟩

def unpack (i : Fin 8) : Triple :=
  (decode ⟨i.val/2,by omega⟩,decide (i.val%2 = 1))

theorem recover (v : Triple) : unpack (pack v) = v := by
  rcases v with ⟨⟨a,b⟩,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem eight (c : Bool) (A B : X → X) : CapacityFor c 8 A B := by
  intro s fair
  let E : Signal 8 := fun x => pack (Sight.triple s x)
  refine ⟨E,fun _ _ a => ((unpack a).1.1,(unpack a).2),?_,?_⟩
  · intro f t
    simp only [E,recover,Sight.triple_quotes,path_eq,Capacity.quotes]
  · intro w f i k
    have know (j : Nat) : ∃ M, ∀ g, Same s w E f g M → g j = f j := by
      obtain ⟨M,z⟩ := Sight.triple_informed s w (fair w) j
      refine ⟨M,fun g a => (z f g ?_).symm⟩
      intro t le e
      simpa only [E,recover] using congrArg unpack (a t le e).1
    have all (b : Nat) : ∃ M, ∀ g, Same s w E f g M → ∀ j, j < b → g j = f j := by
      induction b with
      | zero => exact ⟨0,fun _ _ _ impossible => (Nat.not_lt_zero _ impossible).elim⟩
      | succ b ih =>
        obtain ⟨M,hm⟩ := ih
        obtain ⟨N,hn⟩ := know b
        refine ⟨M+N,fun g a j lt => ?_⟩
        by_cases e : j = b
        · subst j; exact hn g (fun t l => a t (by omega))
        · exact hm g (fun t l => a t (by omega)) j (by omega)
    obtain ⟨M,z⟩ := all (i+k)
    exact ⟨M,fun g a _ => batch_congr A B f g k i fun j _ l => z g a j l⟩

theorem with_tally (m : Nat) (A B : X → X) :
    CapacityFor true m A B ↔ 4 ≤ m ∧ (8 ≤ m ∨ Commutes A B) := by
  constructor
  · intro h
    refine ⟨floor_four h,?_⟩
    by_cases e : 8 ≤ m
    · exact Or.inl e
    · exact Or.inr (must_commute (by omega) h)
  · rintro ⟨a,b | b⟩
    · exact widen b (eight true A B)
    · exact widen a (four_suffices true b)

theorem without_tally (m : Nat) (A B : X → X) :
    CapacityFor false m A B ↔ 4 ≤ m ∧ (8 ≤ m ∨ A = B) := by
  constructor
  · intro h
    refine ⟨floor_four h,?_⟩
    by_cases e : 8 ≤ m
    · exact Or.inl e
    · exact Or.inr (must_equal (by omega) h)
  · rintro ⟨a,b | b⟩
    · exact widen b (eight false A B)
    · exact widen a (four_suffices false b)
end Algebra
#print axioms Algebra.with_tally
#print axioms Algebra.without_tally

namespace Algebra
-- Commuting unequal pair. The tally changes the threshold.
theorem tally_matters :
    CapacityFor true 4 (id : Bool → Bool) Bool.not ∧
    ¬ CapacityFor false 7 (id : Bool → Bool) Bool.not := by
  constructor
  · exact (with_tally ..).mpr ⟨by decide, Or.inr (fun _ => rfl)⟩
  · intro h
    have eq := must_equal (by decide) h
    exact Bool.false_ne_true (congrFun eq false)

-- Two self-inverse maps on ordered pairs of bits.
def flip (x : Bool × Bool) := (!x.1,x.2)
def swap (x : Bool × Bool) := (x.2,x.1)

theorem reversible_control :
    (∀ x, flip (flip x) = x ∧ swap (swap x) = x) ∧
    ¬ CapacityFor true 7 flip swap ∧ CapacityFor false 8 flip swap := by
  refine ⟨fun x => by simp [flip,swap],?_,eight false flip swap⟩
  intro h
  exact Ne.symm Bool.false_ne_true (congrArg Prod.fst (must_commute (by decide) h (false,false)))
end Algebra
#print axioms Algebra.tally_matters
#print axioms Algebra.reversible_control
