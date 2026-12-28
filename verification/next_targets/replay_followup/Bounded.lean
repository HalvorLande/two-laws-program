import Local
open TurnOrders LocalAudit
namespace Bounded
variable {L : Type} [DecidableEq L]
def Often (P : Nat → Prop) := ∀ N, ∃ t, N ≤ t ∧ P t
def Gap (s : Nat → L) (w : L) := ∃ B, ∀ N, ∃ t, N ≤ t ∧ t ≤ N+B ∧ s t = w

omit [DecidableEq L] in
theorem some_cell (s : Nat → L) (w : L) (B : Nat)
    (h : Often (fun t => s t = w ∧ pos t ≤ B)) :
    ∃ k, Often (fun t => s t = w ∧ pos t = k) := by
  induction B with
  | zero =>
    refine ⟨0,fun N => ?_⟩
    obtain ⟨t,a,b,c⟩ := h N
    exact ⟨t,a,b,by omega⟩
  | succ B ih =>
    by_cases a : Often (fun t => s t = w ∧ pos t = B+1)
    · exact ⟨_,a⟩
    unfold Often at a
    obtain ⟨K,no⟩ := Classical.not_forall.mp a
    apply ih
    intro N
    obtain ⟨t,lt,e,b⟩ := h (N+K)
    have ne : pos t ≠ B+1 := fun g => no ⟨t,by omega,e,g⟩
    exact ⟨t,by omega,e,by omega⟩

def slot (s : Nat → L) (w : L) (t : Nat) : Bool :=
  decide (s t = w) && (List.range t).any (fun i => decide (s i = w ∧ pos i = pos t))

theorem spec (s : Nat → L) (w : L) (t : Nat) :
    slot s w t = true ↔ s t = w ∧ ∃ i, i < t ∧ s i = w ∧ pos i = pos t := by
  simp [slot,List.any_eq_true]

theorem free (s : Nat → L) (w : L) (gap : Gap s w) :
    Often (fun t => slot s w t = true) := by
  obtain ⟨B,g⟩ := gap
  have close : Often (fun t => s t = w ∧ pos t ≤ B+1) := by
    intro N
    let m := N+2*B+5
    have big : m < 2^m := Nat.lt_two_pow_self
    obtain ⟨t,lo,hi,e⟩ := g (2^m-(B+3))
    have eq : pos t = (2^m-t-3)+1 := (audit_iff t _).mpr ⟨by omega,m,by omega⟩
    exact ⟨t,by omega,e,by omega⟩
  obtain ⟨k,r⟩ := some_cell s w _ close
  obtain ⟨i,_,ei,a⟩ := r 0
  intro N
  obtain ⟨t,lt,et,b⟩ := r (N+i+1)
  exact ⟨t,by omega,(spec s w t).mpr ⟨et,i,by omega,ei,a.trans b.symm⟩⟩

def addr (s : Nat → L) (w : L) (t : Nat) :=
  if slot s w t then audit (slot s w) t + 1 else pos t

theorem legalAddr (s : Nat → L) (w : L) (t : Nat) : addr s w t ≤ t := by
  unfold addr
  split
  · next h =>
    obtain ⟨_,i,lt,_,_⟩ := (spec s w t).mp h
    have miss : slot s w 0 = false := by simp [slot]
    have bound (j : Nat) : visits (slot s w) true (j+1) ≤ j := by
      induction j with
      | zero => simp [visits,miss]
      | succ j ih => rw [visits]; split <;> omega
    unfold audit
    rw [h]
    cases t with
    | zero => omega
    | succ j => exact Nat.succ_le_succ (bound j)
  · obtain ⟨k,e,b⟩ := pos_inv t
    rw [Nat.pow_succ] at e
    omega

-- The second bit at the first occurrence is the quote, retrievable thereafter.
theorem stored (s : Nat → L) (w : L) (t : Nat) (h : s t = w) :
    ∃ i, i ≤ t ∧ s i = w ∧ addr s w i = pos t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : slot s w t = true
    · obtain ⟨_,j,lt,hj,e⟩ := (spec s w t).mp a
      obtain ⟨i,b,c,d⟩ := ih j lt hj
      exact ⟨i,by omega,c,d.trans e⟩
    · exact ⟨t,by omega,h,by simp [addr,a]⟩

def sight (s : Nat → L) (w : L) (f : Nat → Bool) (t : Nat) :=
  (hd (hist f t),hd (hist f (addr s w t)))

theorem delivers (s : Nat → L) (w : L) (g : Gap s w) (n : Nat) :
    ∃ M, ∀ f q : Nat → Bool,
    (∀ t, t ≤ M → s t = w → sight s w f t = sight s w q t) → f n = q n := by
  obtain ⟨m,h,v⟩ := hit (slot s w) true (free s w g) n
  have e : addr s w m = n+1 := by simp [addr,h,audit,v]
  refine ⟨m,fun f q a => ?_⟩
  have eq := congrArg Prod.snd (a m (by omega) ((spec s w m).mp h).1)
  unfold sight at eq
  rw [e] at eq
  exact eq
end Bounded
#print axioms Bounded.stored
#print axioms Bounded.legalAddr
#print axioms Bounded.delivers

namespace Bounded
def start (t : Nat) := decide (4 ≤ t ∧ t % 2 = 0)
theorem start_gap (b : Bool) : Gap start b := by
  refine ⟨5,fun N => ?_⟩
  cases b with
  | false => exact ⟨2*(N/2)+3,by omega,by omega,by simp [start]⟩
  | true => exact ⟨2*(N/2)+4,by omega,by omega,by simp [start]⟩

theorem first : start 4 = true ∧ ∀ t, t < 4 → start t = false := by
  exact ⟨by decide,fun t h => by simp [start,show ¬4 ≤ t by omega]⟩

theorem need_four (E : (Nat → Bool) → Fin 3) (D : Fin 3 → Bool × Bool)
    (h : ∀ f, D (E f) = (hd (hist f 4),hd (hist f (pos 4)))) : False := by
  let f := fun a b : Bool => fun j : Nat => if j = 3 then a else b
  have e (a b : Bool) : D (E (f a b)) = (a,b) := h _
  have ne (a b c d : Bool) (diff : (a,b) ≠ (c,d)) : E (f a b) ≠ E (f c d) :=
    fun eq => diff ((e a b).symm.trans ((congrArg D eq).trans (e c d)))
  have a := ne false false false true (by decide)
  have b := ne false false true false (by decide)
  have c := ne false false true true (by decide)
  have d := ne false true true false (by decide)
  have i := ne false true true true (by decide)
  have j := ne true false true true (by decide)
  omega
end Bounded
#print axioms Bounded.need_four
#print axioms Bounded.start_gap
