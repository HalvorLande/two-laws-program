import TurnOrders
open TurnOrders
namespace LocalAudit
variable {L : Type} [DecidableEq L]

def visits (s : Nat → L) (w : L) : Nat → Nat
| 0 => 0
| t+1 => visits s w t + if s t = w then 1 else 0

def audit (s : Nat → L) (t : Nat) := visits s (s t) t

theorem valid (s : Nat → L) (t : Nat) : audit s t ≤ t := by
  have bound (w : L) (k : Nat) : visits s w k ≤ k := by
    induction k with
    | zero => simp [visits]
    | succ k ih => rw [visits]; split <;> omega
  exact bound _ _

theorem hit (s : Nat → L) (w : L) (fair : ∀ N, ∃ t, N ≤ t ∧ s t = w)
    (k : Nat) : ∃ t, s t = w ∧ visits s w t = k := by
  have next (j : Nat) : ∃ u, s u = w ∧ visits s w u = visits s w j := by
    obtain ⟨b,jb,hb⟩ := fair j
    induction b using Nat.strongRecOn with
    | ind b ih =>
      by_cases ex : ∃ u, j ≤ u ∧ u < b ∧ s u = w
      · obtain ⟨u,ju,ub,e⟩ := ex; exact ih u ub ju e
      · have z (i : Nat) (lo : j ≤ i) (hi : i ≤ b) : visits s w i = visits s w j := by
          induction lo with
          | refl => rfl
          | @step i lo rec =>
            have ne : s i ≠ w := fun e => ex ⟨i,lo,by omega,e⟩
            simp [visits,ne,rec (by omega)]
        exact ⟨b,hb,z b jb (by omega)⟩
  induction k with
  | zero => exact next 0
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := ih
    simpa [visits,ht,h] using next (t+1)

def cursor (s : Nat → L) (t : Nat) := pos (audit s t)

theorem standing (s : Nat → L) (w : L) (fair : ∀ N, ∃ t, N ≤ t ∧ s t = w)
    (n N : Nat) : ∃ t, N ≤ t ∧ s t = w ∧ cursor s t = n+1 := by
  let m := N + 2*n + 4
  have big : m < 2^m := Nat.lt_two_pow_self
  obtain ⟨t,ht,h⟩ := hit s w fair (2^m - (n+3))
  have e : audit s t = 2^m - (n+3) := by simp [audit,ht,h]
  have v := valid s t
  refine ⟨t, by omega, ht, ?_⟩
  rw [cursor,audit_iff]
  refine ⟨?_,m,?_⟩ <;> omega

theorem delivers (s : Nat → L) (w : L) (fair : ∀ N, ∃ t, N ≤ t ∧ s t = w) :
    Informed (cursor s) s w := by
  rw [informed_iff]
  intro n
  obtain ⟨t,_,ht,h⟩ := standing s w fair n 0
  exact ⟨t,ht,Or.inr (Or.inr h)⟩

theorem legal (s : Nat → L) (t : Nat) : cursor s t ≤ t := by
  have v := valid s t
  cases e : cursor s t with
  | zero => omega
  | succ n =>
    have q := ((audit_iff (audit s t) n).mp e).1
    omega

theorem replay (s : Nat → L) (w : L) (fair : ∀ N, ∃ t, N ≤ t ∧ s t = w) :
    ∀ (Site : Type) (A B : Site → Site), Replays (cursor s) s w A B := by
  rw [replays_iff]
  intro i j hi _
  exact (hi ((informed_iff _ _ _).mp (delivers s w fair) i)).elim
end LocalAudit
#print axioms LocalAudit.legal
#print axioms LocalAudit.standing
#print axioms LocalAudit.replay
