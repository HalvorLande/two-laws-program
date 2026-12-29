namespace Thin
abbrev Pool := Nat → Prop
def Big (P : Pool) := ∀ N, ∃ i, N ≤ i ∧ P i
def Sub (P Q : Pool) := ∀ i, P i → Q i
def FiniteColor (C : Type) :=
  ∀ (P : Pool), Big P → ∀ f : Nat → C, ∃ c, Big (fun i => P i ∧ f i = c)

variable {C D : Type}
theorem natBound (k : Nat) (P : Pool) (big : Big P) (f : Nat → Nat)
    (bd : ∀ i, P i → f i < k) : ∃ c, Big (fun i => P i ∧ f i = c) := by
  induction k generalizing P with
  | zero =>
    obtain ⟨i,_,p⟩ := big 0
    have := bd i p
    omega
  | succ k ih =>
    by_cases h : Big (fun i => P i ∧ f i = k)
    · exact ⟨k,h⟩
    unfold Big at h
    obtain ⟨N,hN⟩ := Classical.not_forall.mp h
    have hb : Big (fun i => N ≤ i ∧ P i) := by
      intro m
      obtain ⟨i,a,b⟩ := big (N+m)
      exact ⟨i,by omega,by omega,b⟩
    obtain ⟨c,hc⟩ := ih _ hb (by
      intro i hi
      have ne : f i ≠ k := fun e => hN ⟨i,hi.1,hi.2,e⟩
      have := bd i hi.2
      omega)
    refine ⟨c,fun n => ?_⟩
    obtain ⟨i,l,⟨_,p⟩,e⟩ := hc n
    exact ⟨i,l,p,e⟩

theorem fin (n : Nat) : FiniteColor (Fin n) := by
  intro P b f
  obtain ⟨c,h⟩ := natBound n P b (fun i => (f i).val) (fun i _ => (f i).isLt)
  obtain ⟨j,_,_,e⟩ := h 0
  refine ⟨f j, fun N => ?_⟩
  obtain ⟨i,l,p,a⟩ := h N
  exact ⟨i,l,p,Fin.ext (a.trans e.symm)⟩

theorem prod (a : FiniteColor C) (b : FiniteColor D) : FiniteColor (C × D) := by
  intro P bp f
  obtain ⟨c,h⟩ := a P bp (fun i => (f i).1)
  obtain ⟨d,k⟩ := b _ h (fun i => (f i).2)
  refine ⟨(c,d),fun N => ?_⟩
  obtain ⟨i,l,⟨p,x⟩,y⟩ := k N
  exact ⟨i,l,p,Prod.ext x y⟩

theorem tab {n : Nat} (b : FiniteColor D) : FiniteColor (Fin n → D) := by
  intro P bp f
  have part (k : Nat) : ∃ Q, Big Q ∧ Sub Q P ∧
      ∀ i j, Q i → Q j → ∀ x : Fin n, x.val < k → f i x = f j x := by
    induction k with
    | zero => exact ⟨P,bp,fun _ a => a,fun _ _ _ _ _ lt => by omega⟩
    | succ k ih =>
      obtain ⟨Q,h,s,u⟩ := ih
      by_cases klt : k < n
      · obtain ⟨_,hc⟩ := b Q h (fun i => f i ⟨k,klt⟩)
        refine ⟨_,hc,fun i a => s i a.1,?_⟩
        intro i j hi hj x hx
        by_cases e : x.val = k
        · rw [show x = ⟨k,klt⟩ from Fin.ext e]
          exact hi.2.trans hj.2.symm
        exact u i j hi.1 hj.1 x (by omega)
      exact ⟨Q,h,s,fun i j hi hj x _ => u i j hi hj x (by omega)⟩
  obtain ⟨Q,h,s,u⟩ := part n
  obtain ⟨i,_,hi⟩ := h 0
  refine ⟨f i,fun N => ?_⟩
  obtain ⟨j,l,hj⟩ := h N
  exact ⟨j,l,s j hj,funext (fun x => u j i hj hi x x.isLt)⟩

structure Large where
  set : Pool
  big : Big set

noncomputable def point (P : Large) := Classical.choose (P.big 0)
theorem mem (P : Large) : P.set (point P) := (Classical.choose_spec (P.big 0)).2

noncomputable def nest (f : Large → Large) (P : Large) : Nat → Large
| 0 => P
| i+1 => f (nest f P i)

theorem nested (f : Large → Large) (P : Large) (sub : ∀ Q, Sub (f Q).set Q.set)
    {i j : Nat} (le : i ≤ j) : Sub (nest f P j).set (nest f P i).set := by
  induction le with
  | refl => exact fun _ h => h
  | step _ ih => exact fun x h => ih x (sub _ x h)

-- Infinite Ramsey for pairs, via decreasing pools and a constant row color.
theorem ramsey (c : FiniteColor C) (P : Large) (F : Nat → Nat → C) :
    ∃ (Q : Large) (a : C), Sub Q.set P.set ∧
      ∀ i j, Q.set i → Q.set j → i < j → F i j = a := by
  have step (R : Large) : ∃ (Q : Large) (a : C), Sub Q.set R.set ∧
      ∀ i, Q.set i → point R < i ∧ F (point R) i = a := by
    have h : Big (fun i => R.set i ∧ point R < i) := by
      intro N
      obtain ⟨i,l,m⟩ := R.big (N+point R+1)
      exact ⟨i,by omega,m,by omega⟩
    obtain ⟨a,b⟩ := c _ h (F (point R))
    exact ⟨⟨_,b⟩,a,fun _ h => h.1.1,fun _ h => ⟨h.1.2,h.2⟩⟩
  let f := fun R => Classical.choose (step R)
  let col := fun R => Classical.choose (Classical.choose_spec (step R))
  have spec (R) : Sub (f R).set R.set ∧
      ∀ i, (f R).set i → point R < i ∧ F (point R) i = col R :=
    Classical.choose_spec (Classical.choose_spec (step R))
  let x := fun i => point (nest f P i)
  have pair (i j : Nat) (lt : i < j) : x i < x j ∧ F (x i) (x j) = col (nest f P i) :=
    (spec _).2 _ (nested f P (fun R => (spec R).1) (i:=i+1) lt _ (mem (nest f P j)))
  have lo (i : Nat) : i ≤ x i := by
    induction i with
    | zero => omega
    | succ i ih => have := (pair i (i+1) (by omega)).1; omega
  obtain ⟨a,h⟩ := c (fun _ => True) (fun N => ⟨N,by omega,trivial⟩) (fun i => col (nest f P i))
  let S := fun t => ∃ i, x i = t ∧ col (nest f P i) = a
  have bs : Big S := by
    intro N
    obtain ⟨i,l,_,e⟩ := h N
    exact ⟨x i, Nat.le_trans l (lo i),i,rfl,e⟩
  refine ⟨⟨S,bs⟩,a,?_,?_⟩
  · rintro _ ⟨i,rfl,_⟩
    exact nested f P (fun R => (spec R).1) (Nat.zero_le i) _ (mem _)
  · rintro _ _ ⟨i,rfl,e⟩ ⟨j,rfl,_⟩ lt
    have ij : i < j := by
      rcases Nat.lt_trichotomy i j with a | a | a
      · exact a
      · subst j; omega
      · have := (pair j i a).1; omega
    exact (pair i j ij).2.trans e

-- Find two histories with identical return tables on one common pool.
theorem twins (c : FiniteColor C) (P : Large) (F : Nat → Nat → Nat → C) :
    ∃ (i j : Nat) (Q : Large), i < j ∧ Sub Q.set P.set ∧
      ∀ u v, Q.set u → Q.set v → u < v → F i u v = F j u v := by
  let next := fun (i : Nat) (R : Large) => Classical.choose (ramsey c R (F i))
  let col := fun i R => Classical.choose (Classical.choose_spec (ramsey c R (F i)))
  have spec (i) (R : Large) : Sub (next i R).set R.set ∧
      ∀ u v, (next i R).set u → (next i R).set v → u < v → F i u v = col i R :=
    Classical.choose_spec (Classical.choose_spec (ramsey c R (F i)))
  let r : Nat → Large := Nat.rec P next
  have sub {i j : Nat} (le : i ≤ j) : Sub (r j).set (r i).set := by
    induction le with
    | refl => exact fun _ h => h
    | @step j _ ih => exact fun x h => ih x ((spec j (r j)).1 x h)
  obtain ⟨_,h⟩ := c (fun _ => True) (fun N => ⟨N,by omega,trivial⟩) (fun i => col i (r i))
  obtain ⟨i,_,_,a⟩ := h 0
  obtain ⟨j,lt,_,b⟩ := h (i+1)
  refine ⟨i,j,r (j+1),lt,sub (Nat.zero_le (j+1)),?_⟩
  intro u v x y z
  have smaller := sub (i:=i+1) (j:=j+1) (by omega)
  exact ((spec i (r i)).2 u v (smaller u x) (smaller v y) z).trans
    ((a.trans b.symm).trans ((spec j (r j)).2 u v x y z).symm)
end Thin
#print axioms Thin.twins
