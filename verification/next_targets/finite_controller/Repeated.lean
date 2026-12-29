import Growth
open TurnOrders
namespace Controller

variable (q : Nat → Nat)
def cycle : Machine 2 where
  init := fun _ => 0
  tick := fun _ => step q
  out := fun f _ x => if hd (hist f (pos x)) then 1 else 0

theorem cycle_state (f s : Bits) (t : Nat) : state (cycle q) f s t = a q s t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [state,ih,next_a]; rfl

theorem cycle_past (s : Bits) (t : Nat) : pos (a q s t) ≤ t := by
  have h := past q s t
  cases e : pos (a q s t) with
  | zero => omega
  | succ n => have := ((audit_iff _ _).mp e).1; omega

theorem repeated (grow : Grows q) (s : Bits) (fair : Fair s) (n N : Nat) :
    ∃ t, N ≤ t ∧ s t = true ∧ pos (a q s t) = n+1 ∧
      ∀ f, (cycle q).out f t (state (cycle q) f s t) = (if f n then 1 else 0) := by
  let m := N+2*n+5
  have big : m < 2^m := Nat.lt_two_pow_self
  obtain ⟨t,w,e⟩ := visit q grow s fair (2^m-(n+4))
  have x := past q s t
  have z : pos (a q s t) = n+1 :=
    (audit_iff _ _).mpr ⟨by unfold m at *; omega,m,by unfold m at *; omega⟩
  refine ⟨t,by unfold m at *; omega,w,z,fun f => ?_⟩
  rw [cycle_state]
  simp only [cycle,z,hist,hd]

-- Require extraction of an old bit on one arbitrarily late visit.
-- Even a decoder allowed the full active message cannot do this below the threshold.
def Recurrent {m : Nat} (M : Machine m) :=
  ∀ s, Fair s → ∀ n N : Nat, ∃ t, N ≤ t ∧ s t = true ∧
    ∀ f g, message M f t (state M f s t) = message M g t (state M g s t) → f n = g n

theorem recurring_iff (posq : ∀ t, 0 < q t) :
    (∃ m, ∃ M : Machine m, Fits M q ∧ Recurrent M) ↔ Grows q := by
  constructor
  · rintro ⟨m,M,h,r⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,j,s,l,fair,same⟩ := defeat M h bad
    obtain ⟨t,_,w,d⟩ := r s fair (2*i) 0
    obtain ⟨a,_,b,_⟩ := block i j l
    have := d _ _ (same t w)
    simp [a,b] at this
  · intro grow
    refine ⟨2,cycle q,?_,?_⟩
    · intro f s t
      rw [cycle_state]
      exact fit q posq (fun _ => false) s t
    intro s fair n N
    obtain ⟨t,l,w,_,sig⟩ := repeated q grow s fair n N
    refine ⟨t,l,w,fun f g e => ?_⟩
    have eq := congrArg Prod.fst e
    simp only [message,sig] at eq
    cases u : f n <;> cases v : g n <;> simp [u,v] at eq ⊢
end Controller
#print axioms Controller.cycle_past
#print axioms Controller.repeated
#print axioms Controller.recurring_iff
