import Sight
open TurnOrders
namespace Windows

/-- b+1 recent bits, most recent first, and the published compulsory cursor. -/
def window (b : Nat) (x : State) : (Fin (b+1) → Bool) × Bool :=
  (fun i => hd (x.log.drop i.val), hd x.cursor)

theorem quotes (b : Nat) (x : State) :
    ((window b x).1 0, (window b x).2) = (hd x.log,hd x.cursor) := rfl

theorem recent (b : Nat) (f : Nat → Bool) (t : Nat) (i : Fin (b+1)) (late : b < t) :
    (window b (path f t)).1 i = f (t-i.val-1) := by
  have lt := i.isLt
  simp only [window,path_eq]
  have eq := Sight.suffix f (t-i.val) t (by omega)
  rw [show t-(t-i.val) = i.val by omega] at eq
  rw [eq]
  cases h : t-i.val with
  | zero => omega
  | succ n => rfl

/-- At a common turn, realize every possible active sight on some history. -/
theorem full (b N : Nat) : ∃ t, N ≤ t ∧
    ∀ (u : Fin (b+1) → Bool) (v : Bool), ∃ f, window b (path f t) = (u,v) := by
  let j := N+b+5
  have big : j < 2^j := Nat.lt_two_pow_self
  let t := 2^j-3
  have late : b+1 < t := by unfold t; omega
  have old : pos t = 1 := (audit_iff t 0).mpr ⟨by omega,j,by unfold t; omega⟩
  refine ⟨t,by unfold t; omega,fun u v => ?_⟩
  let f := fun k => if k = 0 then v else
    if h : t-k-1 < b+1 then u ⟨t-k-1,h⟩ else false
  refine ⟨f,Prod.ext ?_ ?_⟩
  · funext i
    rw [recent b f t i (by omega)]
    have lt := i.isLt
    simp [f,show t-i.val-1 ≠ 0 by omega,show t-(t-i.val-1)-1=i.val by omega]
  · simp [window,path_eq,old,hist,hd,f]

/-- A one-bit difference at i cannot appear until the old cursor visits it. -/
theorem blind (b i t : Nat) (late : b+i+1 < t) (skip : pos t ≠ i+1) :
    window b (path (fun _ => false) t) = window b (path (one i) t) := by
  apply Prod.ext
  · funext j
    have hj := j.isLt
    rw [recent b _ t j (by omega),recent b _ t j (by omega)]
    simp [one,show t-j.val-1 ≠ i by omega]
  · simp only [window,path_eq]
    exact hd_hist _ _ _ (fun j _ => by simp [one,show j ≠ i by omega])

theorem hidden (b t : Nat) (late : b+2 < t) :
    ∃ (f g : Nat → Bool) (k : Nat), t ≤ k ∧
    window b (path f t) = window b (path g t) ∧ (∀ j, t ≤ j → f j = g j) ∧
    hd (path f k).cursor ≠ hd (path g k).cursor := by
  let i := if pos t = 1 then 1 else 0
  have small : i ≤ 1 := by unfold i; split <;> omega
  have skip : pos t ≠ i+1 := by unfold i; split <;> omega
  let m := t+i+4
  have big : m < 2^m := Nat.lt_two_pow_self
  let k := 2^m-(i+3)
  have e : pos k = i+1 := (audit_iff k i).mpr ⟨by unfold k; omega,m,by unfold k; omega⟩
  refine ⟨fun _ => false, one i,k,by unfold k; omega,blind b i t (by omega) skip,?_,?_⟩
  · intro j h; simp [one,show j ≠ i by omega]
  · simp [path_eq,e,hist,hd,one]
end Windows
#print axioms Windows.quotes
#print axioms Windows.full
#print axioms Windows.hidden

namespace Windows
/-- Give one lab only late turns when the compulsory cursor quotes event 2. -/
def turns (b t : Nat) := decide (b+2 < t ∧ pos t = 3)

theorem fair (b : Nat) (w : Bool) (N : Nat) : ∃ t, N ≤ t ∧ turns b t = w := by
  let j := b+N+8
  have big : j < 2^j := Nat.lt_two_pow_self
  let t := 2^j - 5
  have eq : pos t = 3 := (audit_iff t 2).mpr ⟨by unfold t; omega,j,by unfold t; omega⟩
  cases w with
  | true => exact ⟨t,by unfold t; omega,by simp [turns,eq]; unfold t; omega⟩
  | false => exact ⟨t+1,by unfold t; omega, by simp [turns,pos,eq]⟩

/-- No finite width here suffices uniformly. Compare histories 10 and 01. -/
theorem ambiguous (b : Nat) :
    (∀ t, turns b t = true →
       window b (path (one 0) t) = window b (path (one 1) t) ∧ one 0 t = one 1 t) ∧
    tally (one 0) 0 2 = tally (one 1) 0 2 ∧
    (∀ (Site : Type) (A B : Site → Site) x,
       A (B x) ≠ B (A x) → batch A B (one 0) 0 2 x ≠ batch A B (one 1) 0 2 x) := by
  refine ⟨?_, rfl, fun _ _ _ _ h => h⟩
  intro t h
  simp only [turns,decide_eq_true_eq] at h
  exact ⟨(blind b 0 t (by omega) (by omega)).symm.trans
         (blind b 1 t (by omega) (by omega)),
         by unfold one; rw [beq_false_of_ne (show t ≠ 0 by omega),beq_false_of_ne (show t ≠ 1 by omega)]⟩
end Windows
#print axioms Windows.fair
#print axioms Windows.ambiguous
namespace Windows

/-- A transcript can depend on the whole window stream on this lab's turns.
    Even impredicative postprocessing of that stream cannot separate the witness. -/
def BasedOn {Y : Type} (b : Nat) (E : (Nat → Bool) → Y) : Prop :=
  ∀ f g, (∀ t, turns b t = true →
    window b (path f t) = window b (path g t) ∧ f t = g t) → E f = E g

theorem necessary {Y Site : Type} (b : Nat) (E : (Nat → Bool) → Y) (access : BasedOn b E)
    (A B : Site → Site)
    (replay : ∀ f g, E f = E g → tally f 0 2 = tally g 0 2 →
      ∀ x, batch A B f 0 2 x = batch A B g 0 2 x) (x : Site) :
    A (B x) = B (A x) := by
  obtain ⟨same,eq,_⟩ := ambiguous b
  exact replay (one 0) (one 1) (access _ _ same) eq x
end Windows
#print axioms Windows.necessary
