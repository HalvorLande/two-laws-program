import TurnOrders
import Thin
import Algebra
open Thin TurnOrders
namespace Controller
abbrev Bits := Nat → Bool
variable {m : Nat}

-- A natural number encodes the controller state, bounded separately at each time. The bit stream and
-- time may be used freely. Even access to the entire future bit stream is allowed.
structure Machine (m : Nat) where
  init : Bits → Nat
  tick : Bits → Nat → Bool → Nat → Nat
  out : Bits → Nat → Nat → Fin m

variable (M : Machine m)

def state (f s : Bits) : Nat → Nat
  | 0 => M.init f
  | t+1 => M.tick f t (s t) (state f s t)

-- State before v if the most recent true turn was u, with pre-turn state x.
def bridge (f : Bits) (u : Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => if t = u then M.tick f t true x else M.tick f t false (bridge f u x t)

theorem boolFinite : FiniteColor Bool := by
  intro P a f
  obtain ⟨k,h⟩ := natBound 2 P a (fun i => if f i then 1 else 0)
    (by intro i _; dsimp; split <;> omega)
  refine ⟨decide (k=1), fun n => ?_⟩
  obtain ⟨i,l,p,e⟩ := h n
  exact ⟨i,l,p,by rw [← e]; cases f i <;> rfl⟩

def message (f : Bits) (u : Nat) (x : Nat) :=
  (M.out f u x,view pos f u)

def Fits (cap : Nat → Nat) := ∀ f s t, state M f s t < cap t
def Grows (cap : Nat → Nat) := ∀ k, ∃ N, ∀ t, N ≤ t → k < cap t

def cut (b x : Nat) : Fin (b+1) := ⟨min x b,by omega⟩

def tableAt (b : Nat) (f : Bits) (u v : Nat) :=
  (cut b (state M f (fun _ => false) u),
   fun x : Fin (b+1) => message M f u x.val,
   fun x : Fin (b+1) => cut b (bridge M f u x.val v))

theorem slow_times (cap : Nat → Nat) (h : ¬ Grows cap) :
    ∃ (b : Nat) (P : Large), (∀ t, P.set t → cap t ≤ b) ∧ Big (fun t => ¬ P.set t) := by
  unfold Grows at h
  obtain ⟨b,hb⟩ := Classical.not_forall.mp h
  have big : Big (fun t => cap t ≤ b) := by
    intro N
    apply Classical.byContradiction
    intro z
    exact hb ⟨N,fun t h => Nat.lt_of_not_ge (fun e => z ⟨t,h,e⟩)⟩
  obtain ⟨d,p⟩ := boolFinite _ big (fun t => decide (t%2=0))
  refine ⟨b,⟨_,p⟩,fun t a => a.1,fun N => ?_⟩
  cases d with
  | false =>
    refine ⟨2*N,by omega,fun a => ?_⟩
    have := a.2
    simp at this
  | true =>
    refine ⟨2*N+1,by omega,fun a => ?_⟩
    have := a.2
    simp at this

theorem initial (f s : Bits) (v : Nat) (a : ∀ t, t < v → s t = false) :
    state M f s v = state M f (fun _ => false) v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [state,state,a v (by omega),ih (fun j l => a j (by omega))]

theorem between (f s : Bits) (u v : Nat) (hu : s u = true) (lt : u < v)
    (a : ∀ t, u < t → t < v → s t = false) :
    state M f s v = bridge M f u (state M f s u) v := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases e : v = u
    · subst v; rw [state,bridge,if_pos rfl,hu]
    · rw [state,bridge,if_neg e,a v (by omega) (by omega),
          ih (by omega) (fun j l k => a j l (by omega))]

theorem prev (s : Bits) (v : Nat) :
    (∀ t, t < v → s t = false) ∨
    ∃ u, s u = true ∧ u < v ∧ ∀ t, u < t → t < v → s t = false := by
  induction v with
  | zero => exact Or.inl (fun _ lt => by omega)
  | succ v ih =>
    cases e : s v with
    | true => exact Or.inr ⟨v,e,by omega,fun _ a b => by omega⟩
    | false =>
      rcases ih with h | ⟨u,hu,l,h⟩
      · left; intro t lt; by_cases z : t = v
        · exact z.symm ▸ e
        · exact h t (by omega)
      · right; refine ⟨u,hu,by omega,?_⟩; intro t a b; by_cases z : t = v
        · exact z.symm ▸ e
        · exact h t a (by omega)

def tape (i : Nat) (j : Nat) : Bool :=
  if j = 2*i then true else if j = 2*i+1 then false else decide (j%2 = 1)

def Fair (s : Bits) := ∀ w N, ∃ t, N ≤ t ∧ s t = w
def Same (s f g : Bits) :=
  ∀ t, s t = true → message M f t (state M f s t) = message M g t (state M g s t)

noncomputable def order (Q : Large) : Bits := by
  classical
  exact fun t => decide (Q.set t)

theorem fairOrder (Q : Large) (other : Big (fun t => ¬ Q.set t)) : Fair (order Q) := by
  intro w N
  cases w with
  | false =>
    obtain ⟨v,l,nv⟩ := other N
    exact ⟨v,l,by simp [order,nv]⟩
  | true =>
    obtain ⟨v,l,h⟩ := Q.big N
    exact ⟨v,l,by simp [order,h]⟩

theorem witness {i j b : Nat} (Q : Large)
    (bd : ∀ f s t, Q.set t → state M f s t ≤ b)
    (matchT : ∀ u v, Q.set u → Q.set v → u < v →
      tableAt M b (tape i) u v = tableAt M b (tape j) u v) :
    Same M (order Q) (tape i) (tape j) := by
  let s := order Q
  have iffQ (t : Nat) : s t = true ↔ Q.set t := by simp [s,order]
  · have bound := bd
    have equal (t : Nat) (e : Q.set t) : state M (tape i) s t = state M (tape j) s t := by
      induction t using Nat.strongRecOn with
      | ind t ih =>
        suffices hh : cut b (state M (tape i) s t) = cut b (state M (tape j) s t) by
          have z := congrArg Fin.val hh
          simpa only [cut,Nat.min_eq_left (bound _ _ t e)] using z
        rcases prev s t with a | ⟨u,h,l,gap⟩
        · obtain ⟨v,b,c⟩ := Q.big (t+1)
          rw [initial M _ s t a,initial M _ s t a]
          exact congrArg Prod.fst (matchT t v e c b)
        · have d := (iffQ u).mp h
          rw [between M _ s u t h l gap,between M _ s u t h l gap,ih u l d]
          exact congrFun (congrArg (fun z => z.2.2) (matchT u t d e l)) ⟨_,Nat.lt_succ_of_le (bound (tape j) s u d)⟩
    intro t ht
    have e := (iffQ t).mp ht
    obtain ⟨v,b,c⟩ := Q.big (t+1)
    rw [equal t e]
    exact congrFun (congrArg (fun z => z.2.1) (matchT t v e c b)) ⟨_,Nat.lt_succ_of_le (bound (tape j) s t e)⟩

theorem defeat {cap : Nat → Nat} (fits : Fits M cap) (slow : ¬ Grows cap) :
    ∃ (i j : Nat) (s : Bits), i < j ∧ Fair s ∧ Same M s (tape i) (tape j) := by
  classical
  obtain ⟨b,P,capP,other⟩ := slow_times cap slow
  obtain ⟨i,j,Q,lt,even,matchT⟩ :=
    twins (prod (fin (b+1)) (prod (tab (prod (fin m) (prod boolFinite (prod boolFinite boolFinite)))) (tab (fin (b+1))))) P (fun i => tableAt M b (tape i))
  refine ⟨i,j,order Q,lt,fairOrder Q ?_,witness M Q ?_ matchT⟩
  · intro N
    obtain ⟨v,l,nv⟩ := other N
    exact ⟨v,l,fun a => nv (even _ a)⟩
  · intro f s t h
    exact Nat.le_trans (Nat.le_of_lt (fits f s t)) (capP t (even t h))

variable {X : Type}
-- Repeat the experiment for both lab names by letting the signal depend on
-- the current mover. The impossibility already follows for the true lab.
def OnOrder (s : Bits) (counted : Bool) (A B : X → X) :=
  ∀ (f : Bits) (n k : Nat), ∃ deadline, ∀ (g : Bits),
    (∀ t, t ≤ deadline → s t = true →
      message M f t (state M f s t) = message M g t (state M g s t)) →
    (counted = true → tally f n k = tally g n k) →
    ∀ x, batch A B f n k x = batch A B g n k x

def Replay (counted : Bool) (A B : X → X) :=
  ∀ s, Fair s → OnOrder M s counted A B

theorem block (i j : Nat) (lt : i < j) :
    tape i (2*i) = true ∧ tape i (2*i+1) = false ∧
    tape j (2*i) = false ∧ tape j (2*i+1) = true := by
  simp [tape,show 2*i ≠ 2*j by omega,show 2*i ≠ 2*j+1 by omega,
    show 2*i+1 ≠ 2*j by omega]

theorem exact_count {cap : Nat → Nat} (fits : Fits M cap) (slow : ¬ Grows cap) (A B : X → X) : Replay M true A B ↔ Algebra.Commutes A B := by
  constructor
  · intro h
    obtain ⟨i,j,s,lt,fair,same⟩ := defeat M fits slow
    obtain ⟨_,check⟩ := h s fair (tape i) (2*i) 2
    obtain ⟨a,b,c,d⟩ := block i j lt
    have u := check (tape j) (fun t _ => same t) (fun _ => by simp [tally,a,b,c,d])
    simpa [batch,a,b,c,d,Algebra.Commutes] using u
  · intro h _ _ f n k
    exact ⟨n+k,fun g _ tallyEq x => by rw [Algebra.normal h,Algebra.normal h,tallyEq rfl]⟩

theorem no_count {cap : Nat → Nat} (fits : Fits M cap) (slow : ¬ Grows cap) (A B : X → X) : Replay M false A B ↔ A = B := by
  constructor
  · intro h
    obtain ⟨i,j,s,lt,fair,same⟩ := defeat M fits slow
    obtain ⟨_,check⟩ := h s fair (tape i) (2*i) 1
    obtain ⟨a,_,c,_⟩ := block i j lt
    funext x
    simpa [batch,a,c] using (check (tape j) (fun t _ => same t) (by simp) x).symm
  · rintro rfl _ _ f n k
    refine ⟨n+k,fun g _ _ x => ?_⟩
    have all (i k : Nat) (y : X) : batch A A f i k y = batch A A g i k y := by
      induction k generalizing i y with
      | zero => rfl
      | succ k ih => simp only [batch,ite_self,ih]
    exact all n k x
end Controller
#print axioms Controller.exact_count
#print axioms Controller.no_count
