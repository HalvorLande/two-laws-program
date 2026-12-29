import Growth
open Thin TurnOrders
namespace Controller

-- Preserve any finite initial segment, then thin the rest.
theorem extend_twins {C : Type} (c : FiniteColor C) (P : Large) (n : Nat)
    (F : Nat → Nat → Nat → C) :
    ∃ Q : Large, Sub Q.set P.set ∧ ∃ i j, i < j ∧
      ∀ u v, (u < n ∨ Q.set u) → (v < n ∨ Q.set v) → u < v →
        F i u v = F j u v := by
  obtain ⟨i,j,Q,l,sub,eq⟩ := twins
    (prod c (prod (tab (n:=n) c) (tab (n:=n) (tab (n:=n) c)))) P
    (fun i u v => (F i u v,fun x => F i x.val u,fun x y => F i x.val y.val))
  refine ⟨Q,sub,i,j,l,?_⟩
  intro u v hu hv lt
  rcases hv with a | a
  · obtain ⟨r,_,hr⟩ := Q.big 0
    obtain ⟨s,b,hs⟩ := Q.big (r+1)
    exact congrFun (congrFun (congrArg (fun z => z.2.2) (eq r s hr hs b))
      ⟨u,by omega⟩) ⟨v,a⟩
  rcases hu with h | h
  · obtain ⟨s,b,hs⟩ := Q.big (v+1)
    exact congrFun (congrArg (fun z => z.2.1) (eq v s a hs b)) ⟨u,h⟩
  exact congrArg Prod.fst (eq u v h a lt)

-- A single order for any countable list, allowing different finite alphabets and bounds.
theorem shared {m : Nat → Nat} (M : ∀ i, Machine (m i)) (b : Nat → Nat) (P : Large)
    (other : Big (fun t => ¬ P.set t))
    (bd : ∀ i f s t, P.set t → state (M i) f s t ≤ b i) :
    ∃ s, Fair s ∧ ∀ k, ∃ i j, i < j ∧ Same (M k) s (tape i) (tape j) := by
  have step (k : Nat) (R : Large) : ∃ Q : Large,
      (∀ t, Q.set t → R.set t ∧ point R < t) ∧ ∃ i j, i < j ∧
      ∀ u v, (u ≤ point R ∨ Q.set u) → (v ≤ point R ∨ Q.set v) → u < v →
        tableAt (M k) (b k) (tape i) u v = tableAt (M k) (b k) (tape j) u v := by
    have h : Big (fun t => R.set t ∧ point R < t) := by
      intro n
      obtain ⟨t,l,a⟩ := R.big (n+point R+1)
      exact ⟨t,by omega,a,by omega⟩
    obtain ⟨Q,sub,i,j,lt,e⟩ := extend_twins
      (prod (fin (b k+1)) (prod (tab (prod (fin (m k)) (prod boolFinite
        (prod boolFinite boolFinite)))) (tab (fin (b k+1)))))
      ⟨_,h⟩ (point R+1) (fun i => tableAt (M k) (b k) (tape i))
    exact ⟨Q,sub,i,j,lt,fun u v a d => e u v (a.imp_left (by omega)) (d.imp_left (by omega))⟩
  let next := fun k R => Classical.choose (step k R)
  let r : Nat → Large := Nat.rec P next
  have spec (k) := Classical.choose_spec (step k (r k))
  have sub {i j : Nat} (le : i ≤ j) : Sub (r j).set (r i).set := by
    induction le with
    | refl => exact fun _ h => h
    | @step j _ ih => exact fun x h => ih x (((spec j).1 x h).1)
  let x := fun i => point (r i)
  have inc {i j : Nat} (l : i < j) : x i < x j :=
    ((spec i).1 _ (sub (i:=i+1) l _ (mem _))).2
  have lo (i : Nat) : i ≤ x i := by
    induction i with
    | zero => omega
    | succ i ih => have := inc (i:=i) (j:=i+1) (by omega); omega
  let Q : Large := ⟨fun t => ∃ i, x i = t,fun n => ⟨x n,lo n,n,rfl⟩⟩
  have inside : Sub Q.set P.set := by
    rintro _ ⟨j,rfl⟩
    exact sub (Nat.zero_le j) _ (mem _)
  refine ⟨order Q,fairOrder Q ?_,?_⟩
  · intro N
    obtain ⟨t,l,a⟩ := other N
    exact ⟨t,l,fun h => a (inside t h)⟩
  intro k
  obtain ⟨i,j,lt,e⟩ := (spec k).2
  have keep (t : Nat) (h : Q.set t) : t ≤ x k ∨ (r (k+1)).set t := by
    obtain ⟨u,rfl⟩ := h
    rcases Nat.lt_trichotomy u k with l|l|l
    · exact Or.inl (Nat.le_of_lt (inc l))
    · subst u; exact Or.inl (Nat.le_refl _)
    · exact Or.inr (sub (i:=k+1) l _ (mem _))
  exact ⟨i,j,lt,witness _ Q (b:=b k) (fun f s t h => bd k f s t (inside t h))
    (fun u v a d => e u v (keep u a) (keep v d))⟩

theorem menu {m : Nat → Nat} (M : ∀ i, Machine (m i)) (b : Nat → Nat)
    (fits : ∀ i, Fits (M i) (fun _ => b i)) :
    ∃ s, Fair s ∧ ∀ k, ∀ {X : Type} (A B : X → X),
      (OnOrder (M k) s true A B → Algebra.Commutes A B) ∧
      (OnOrder (M k) s false A B → A = B) := by
  have slow : ¬ Grows (fun _ => 1) := by
    intro h
    obtain ⟨N,z⟩ := h 1
    exact Nat.lt_irrefl 1 (z N (Nat.le_refl _))
  obtain ⟨_,P,_,other⟩ := slow_times _ slow
  obtain ⟨s,fair,h⟩ := shared M b P other (fun k f s t _ => Nat.le_of_lt (fits k f s t))
  refine ⟨s,fair,?_⟩
  intro k X A B
  obtain ⟨i,j,lt,same⟩ := h k
  obtain ⟨a,b',c,d⟩ := block i j lt
  constructor
  · intro r
    obtain ⟨_,check⟩ := r (tape i) (2*i) 2
    have u := check (tape j) (fun t _ => same t) (fun _ => by simp [tally,a,b',c,d])
    simpa [batch,a,b',c,d,Algebra.Commutes] using u
  · intro r
    obtain ⟨_,check⟩ := r (tape i) (2*i) 1
    funext x
    simpa [batch,a,c] using (check (tape j) (fun t _ => same t) (by simp) x).symm
end Controller
#print axioms Controller.shared
#print axioms Controller.menu
