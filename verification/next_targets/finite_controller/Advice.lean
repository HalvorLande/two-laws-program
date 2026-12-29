import Menu
open TurnOrders
namespace Controller

-- One state suffices if the schedule is a free parameter of the output rule.
def advised (s : Bits) : Machine 2 where
  init := fun _ => 0
  tick := fun _ _ _ _ => 0
  out := fun f t _ =>
    let x := LocalAudit.audit s t
    if x = 0 then 0 else if f (x-1) then 1 else 0

theorem fit_one (s : Bits) : Fits (advised s) (fun _ => 1) := by
  intro f r t
  cases t <;> exact Nat.lt_succ_self 0

theorem free_order {X : Type} (s : Bits) (fair : Fair s) (c : Bool) (A B : X → X) :
    OnOrder (advised s) s c A B := by
  intro f i k
  let M := advised s
  let Seen := fun (g : Bits) (t : Nat) => s t = true →
    message M f t (state M f s t) = message M g t (state M g s t)
  have know (n : Nat) : ∃ t, ∀ g, Seen g t → g n = f n := by
    obtain ⟨t,w,h⟩ := LocalAudit.hit s true (fair true) (n+1)
    have e : LocalAudit.audit s t = n+1 := by rw [LocalAudit.audit,w,h]
    refine ⟨t,fun g z => ?_⟩
    have eq := congrArg Prod.fst (z w)
    simp only [message,M,advised,e,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at eq
    cases u : f n <;> cases v : g n <;> simp [u,v] at eq ⊢
  have all (b : Nat) : ∃ D, ∀ g, (∀ t, t ≤ D → Seen g t) → ∀ j, j < b → g j = f j := by
    induction b with
    | zero => exact ⟨0,fun _ _ _ lt => by omega⟩
    | succ b ih =>
      obtain ⟨d,hd⟩ := ih
      obtain ⟨p,hp⟩ := know b
      refine ⟨max d p,fun g h j lt => ?_⟩
      by_cases e : j = b
      · subst j; exact hp g (h p (by omega))
      · exact hd g (fun t l => h t (by omega)) j (by omega)
  obtain ⟨D,z⟩ := all (i+k)
  exact ⟨D,fun g h _ => batch_congr A B g f k i fun j _ l => (z g h j l).symm⟩
end Controller
#print axioms Controller.fit_one
#print axioms Controller.free_order
#print axioms LocalAudit.valid
