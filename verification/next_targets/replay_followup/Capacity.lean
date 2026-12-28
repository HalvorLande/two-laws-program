import Sight
open TurnOrders
namespace Capacity
abbrev Pair := Bool × Bool
def count (d : Fin 7 → Pair) (p : Pair) (l : List (Fin 7)) :=
  (l.filter (fun i => d i == p)).length

theorem total (d : Fin 7 → Pair) (l : List (Fin 7)) :
    count d (false,false) l + count d (false,true) l +
    count d (true,false) l + count d (true,true) l = l.length := by
  unfold count
  induction l with
  | nil => rfl
  | cons i l ih =>
    rcases e : d i with ⟨a,b⟩
    cases a <;> cases b <;> simp [e] <;> omega

theorem thin (d : Fin 7 → Pair) :
    ∃ p, ∀ i j, d i = p → d j = p → i = j := by
  let l := List.finRange 7
  have small : ∃ p, count d p l ≤ 1 := by
    have h := total d l
    have len : l.length = 7 := by decide
    by_cases a : count d (false,false) l ≤ 1
    · exact ⟨_,a⟩
    by_cases b : count d (false,true) l ≤ 1
    · exact ⟨_,b⟩
    by_cases c : count d (true,false) l ≤ 1
    · exact ⟨_,c⟩
    exact ⟨(true,true),by omega⟩
  obtain ⟨p,h⟩ := small
  refine ⟨p, fun i j a b => ?_⟩
  have all : ∀ x : Fin 7, x ∈ l := by decide
  have mem (x : Fin 7) (e : d x = p) : x ∈ l.filter (fun y => d y == p) :=
    List.mem_filter.mpr ⟨all x,by simp [e]⟩
  have u := mem i a
  have v := mem j b
  unfold count at h
  cases e : l.filter (fun y => d y == p) with
  | nil => simp [e] at u
  | cons z zs => cases zs <;> simp [e] at h u v; exact u.trans v.symm

def sparse (t : Nat) : Bool :=
  decide (24 ≤ t ∧ t % 8 = 0 ∧ 3 * (pos t + 2) = t)

theorem fair (w : Bool) (N : Nat) : ∃ t, N ≤ t ∧ sparse t = w := by
  cases w with
  | false => exact ⟨8*N+1, by omega, by simp [sparse]⟩
  | true =>
    let m := N+3
    let a := 2^m
    have big : m < a := Nat.lt_two_pow_self
    have mul : a = 2^N * 8 := Nat.pow_add ..
    have h : pos (3*a) = a-3+1 := by
      apply (audit_iff _ _).mpr
      refine ⟨by omega,m+2,?_⟩
      have e : 2^(m+2) = a*4 := Nat.pow_add ..
      omega
    exact ⟨3*a,by omega,by simp only [sparse,decide_eq_true_eq,h]; omega⟩

def quotes (f : Nat → Bool) (t : Nat) : Pair :=
  (hd (hist f t), hd (hist f (pos t)))

-- The sparse mover writes at residue 0, sees the tip at 7 and the audit at 5.
def world (p : Nat → Pair) (b : Bool) (j : Nat) : Bool :=
  if j = 0 then b else if j = 1 then !b else
  if j % 8 = 7 then (p (j+1)).1 else
  if j % 8 = 5 then (p (3*(j+3))).2 else false

theorem force (p : Nat → Pair) (b : Bool) (t : Nat) (h : sparse t = true) :
    quotes (world p b) t = p t ∧ world p b t = false := by
  simp only [sparse,decide_eq_true_eq] at h
  have tip : hd (hist (world p b) t) = (p t).1 := by
    cases t with
    | zero => omega
    | succ j =>
      change world p b j = _
      simp [world,show j ≠ 0 by omega,show j ≠ 1 by omega,show j % 8 = 7 by omega]
  have old : hd (hist (world p b) (pos t)) = (p t).2 := by
    cases e : pos t with
    | zero => omega
    | succ j =>
      change world p b j = _
      simp [world,show j ≠ 0 by omega,show j ≠ 1 by omega,
        show j % 8 = 5 by omega,show 3*(j+3)=t by omega]
  exact ⟨by rw [quotes,tip,old], by simp [world,show t ≠ 0 by omega,
    show t ≠ 1 by omega,show t % 8 ≠ 7 by omega,show t % 8 ≠ 5 by omega]⟩

abbrev Code := (Nat → Bool) → Nat → Fin 7

def replay (E : Code) : Prop :=
  ∀ (f : Nat → Bool) (n k : Nat), ∃ M, ∀ g : Nat → Bool,
    (∀ t, t ≤ M → sparse t = true → E f t = E g t ∧ f t = g t) →
    tally g n k = tally f n k →
    batch (fun _ => false) (fun _ => true) g n k false =
    batch (fun _ => false) (fun _ => true) f n k false

theorem impossible (E : Code) (D : Nat → Fin 7 → Pair)
    (exactQ : ∀ f t, sparse t = true → D t (E f t) = quotes f t) : ¬ replay E := by
  let p := fun t => Classical.choose (thin (D t))
  intro hr
  obtain ⟨M,hm⟩ := hr (world p false) 0 2
  have same (t : Nat) (_ : t ≤ M) (h : sparse t = true) :
      E (world p false) t = E (world p true) t ∧ world p false t = world p true t := by
    have f := force p false t h
    have g := force p true t h
    exact ⟨Classical.choose_spec (thin (D t)) _ _
      ((exactQ _ _ h).trans f.1) ((exactQ _ _ h).trans g.1), f.2.trans g.2.symm⟩
  have bad := hm (world p true) same (by rfl)
  exact Bool.false_ne_true bad
end Capacity
#print axioms Capacity.fair
#print axioms Capacity.impossible

namespace Capacity
-- A decoder can use the entire previous on-turn transcript.
-- Both constructed runs have constant false own writes. Off-turn input is blank.
abbrev Past := Nat → Option (Fin 7)
abbrev Decoder := Nat → Past → Fin 7 → Pair

def prefixOf (z : Nat → Fin 7) (t : Nat) : Past :=
  fun j => if j < t ∧ sparse j = true then some (z j) else none

noncomputable def narrow (d : Fin 7 → Pair) := Classical.choose (thin d)
noncomputable def representative (d : Fin 7 → Pair) : Fin 7 := by
  classical
  exact if h : ∃ i, d i = narrow d then Classical.choose h else 0

theorem forced (d : Fin 7 → Pair) (i : Fin 7) (e : d i = narrow d) :
    i = representative d := by
  unfold representative
  have h : ∃ i, d i = narrow d := ⟨i,e⟩
  rw [dif_pos h]
  exact Classical.choose_spec (thin d) _ _ e (Classical.choose_spec h)

noncomputable def transcript (D : Decoder) (t : Nat) : Fin 7 :=
  representative (D t (fun j => if _h : j < t ∧ sparse j = true then
    some (transcript D j) else none))
termination_by t
decreasing_by exact _h.1

theorem unfoldTranscript (D : Decoder) (t : Nat) :
    transcript D t = representative (D t (prefixOf (transcript D) t)) := by
  rw [transcript]
  unfold prefixOf; simp

def WithMemory (E : Code) (D : Decoder) :=
  ∀ f : Nat → Bool, (∀ j, sparse j = true → f j = false) →
  ∀ t, sparse t = true → D t (prefixOf (E f) t) (E f t) = quotes f t

noncomputable def targets (D : Decoder) (t : Nat) :=
  narrow (D t (prefixOf (transcript D) t))

theorem locked (E : Code) (D : Decoder) (ok : WithMemory E D) (b : Bool)
    (t : Nat) (h : sparse t = true) : E (world (targets D) b) t = transcript D t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    let f := world (targets D) b
    have hx : prefixOf (E f) t = prefixOf (transcript D) t := by
      funext j
      unfold prefixOf
      split
      · next a => exact congrArg some (ih j a.1 a.2)
      · rfl
    have eq := ok f (fun j hj => (force (targets D) b j hj).2) t h
    rw [hx] at eq
    rw [unfoldTranscript D t]
    exact forced _ _ (eq.trans (force (targets D) b t h).1)

theorem memory_impossible (E : Code) (D : Decoder) (ok : WithMemory E D) :
    ¬ replay E := by
  intro hr
  obtain ⟨M,hm⟩ := hr (world (targets D) false) 0 2
  apply Bool.false_ne_true
  apply hm (world (targets D) true) _ (by rfl)
  intro t _ h
  exact ⟨(locked E D ok false t h).trans (locked E D ok true t h).symm,
    (force _ false t h).2.trans (force _ true t h).2.symm⟩
end Capacity
#print axioms Capacity.memory_impossible
