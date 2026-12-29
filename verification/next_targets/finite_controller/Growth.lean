import Controller
open TurnOrders
namespace Controller
variable (q : Nat → Nat)

def step (t : Nat) (w : Bool) (x : Nat) :=
  let y := x + if w then 1 else 0
  if y < q (t+1) then y else 0

def cursor : Machine 2 where
  init := fun _ => 0
  tick := fun _ => step q
  out := fun f _ x => if x = 0 then 0 else if f (x-1) then 1 else 0

theorem fit (posq : ∀ t, 0 < q t) : Fits (cursor q) q := by
  intro f s t
  cases t with
  | zero => exact posq 0
  | succ t =>
    simp only [state, cursor, step]
    cases s t <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split <;> first | assumption | exact posq _

def a (s : Bits) := state (cursor q) (fun _ => false) s

theorem independent (f s : Bits) (t : Nat) : state (cursor q) f s t = a q s t := by
  unfold a
  induction t with
  | zero => rfl
  | succ t ih => rw [state,state,ih]; rfl

theorem next_a (s : Bits) (t : Nat) :
    a q s (t+1) = step q t (s t) (a q s t) := by rfl

theorem past (s : Bits) (t : Nat) : a q s t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    rw [next_a,step]
    cases s t <;> simp <;> split <;> omega

theorem visit (grow : Grows q) (s : Bits) (fair : Fair s) (n : Nat) :
    ∃ t, s t = true ∧ a q s t = n+1 := by
  apply Classical.byContradiction
  intro miss
  have bound (t : Nat) : a q s t ≤ n+1 := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have notboth : s t = true → a q s t ≠ n+1 := fun h e => miss ⟨t,h,e⟩
      rw [next_a,step]
      cases h : s t <;> simp [h] at notboth ⊢ <;> split <;> omega
  obtain ⟨N,hN⟩ := grow (n+2)
  have add (t : Nat) (ht : N ≤ t) :
      a q s (t+1) = a q s t + (if s t then 1 else 0) := by
    rw [next_a,step]
    have := hN (t+1) (by omega)
    have := bound t
    split <;> simp <;> omega
  have mono {i j : Nat} (hi : N ≤ i) (h : i ≤ j) : a q s i ≤ a q s j := by
    induction h with
    | refl => exact Nat.le_refl _
    | @step j h ih => rw [add j (Nat.le_trans hi h)]; omega
  have reach (k : Nat) : ∃ t, N ≤ t ∧ k ≤ a q s t := by
    induction k with
    | zero => exact ⟨N,Nat.le_refl _,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨t,l,b⟩ := ih
      obtain ⟨u,e,h⟩ := fair true t
      have := mono l e
      refine ⟨u+1,by omega,?_⟩
      rw [add u (by omega),if_pos h]
      omega
  obtain ⟨t,_,h⟩ := reach (n+2)
  have := bound t
  omega

variable {X : Type}
theorem suffices_growth (grow : Grows q) (c : Bool) (A B : X → X) :
    Replay (cursor q) c A B := by
  intro s fair f i k
  let Seen := fun (g : Bits) (t : Nat) => s t = true →
    message (cursor q) f t (state (cursor q) f s t) =
    message (cursor q) g t (state (cursor q) g s t)
  have know (n : Nat) : ∃ t, ∀ g, Seen g t → g n = f n := by
    obtain ⟨t,w,a'⟩ := visit q grow s fair n
    refine ⟨t,fun g h => ?_⟩
    have eq := congrArg Prod.fst (h w)
    rw [independent,independent,a'] at eq
    simp only [message,cursor,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at eq
    cases e : f n <;> cases d : g n <;> simp [e,d] at eq ⊢
  have all (b : Nat) : ∃ D, ∀ g, (∀ t, t ≤ D → Seen g t) → ∀ j, j < b → g j = f j := by
    induction b with
    | zero => exact ⟨0,fun _ _ _ lt => by omega⟩
    | succ b ih =>
      obtain ⟨M,hm⟩ := ih
      obtain ⟨N,hn⟩ := know b
      refine ⟨max M N,fun g h j lt => ?_⟩
      by_cases e : j = b
      · subst j; exact hn g (h N (by omega))
      · exact hm g (fun t l => h t (by omega)) j (by omega)
  obtain ⟨D,z⟩ := all (i+k)
  exact ⟨D,fun g h _ => batch_congr A B g f k i fun j _ l => (z g h j l).symm⟩

def Possible (c : Bool) (A B : X → X) :=
  ∃ m, ∃ M : Machine m, Fits M q ∧ Replay M c A B

theorem classification (posq : ∀ t, 0 < q t) (c : Bool) (A B : X → X) :
    Possible q c A B ↔ Grows q ∨ (if c then Algebra.Commutes A B else A = B) := by
  constructor
  · rintro ⟨_,M,h,r⟩
    by_cases grow : Grows q
    · exact Or.inl grow
    right
    cases c with
    | true => exact (exact_count M h grow A B).mp r
    | false => exact (no_count M h grow A B).mp r
  · intro condition
    refine ⟨2,cursor q,fit q posq,?_⟩
    by_cases grow : Grows q
    · exact suffices_growth q grow c A B
    have h := condition.resolve_left grow
    cases c with
    | true => exact (exact_count _ (fit q posq) grow A B).mpr h
    | false => exact (no_count _ (fit q posq) grow A B).mpr h
end Controller
#print axioms Controller.past
#print axioms Controller.visit
#print axioms Controller.classification
