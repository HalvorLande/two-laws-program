import Algebra
open TurnOrders
namespace Algebra
variable {X : Type} {m : Nat} {A B : X → X}

def ParityReplay (s : Order) (E : Signal m) (A B : X → X) :=
  ∀ (w : Bool) (f : Bits) (i k : Nat), ∃ M, ∀ g, Same s w E f g M →
    tally g i k % 2 = tally f i k % 2 →
    ∀ x, batch A B g i k x = batch A B f i k x

def ParityCap (m : Nat) (A B : X → X) :=
  ∀ s, Fair s → ∃ (E : Signal m) (D : Decode m), Exact s E D ∧ ParityReplay s E A B

def EqualSquares (A B : X → X) := ∀ x, A (A x) = B (B x)

theorem normal_mod2 (h : Commutes A B) (e : EqualSquares A B)
    (f : Bits) (i k : Nat) (x : X) :
    batch A B f i (k+1) x =
    iter A k (if tally f i (k+1) % 2 = 0 then A x else B x) := by
  induction k generalizing i x with
  | zero => cases hf : f i <;> simp [batch,tally,iter,hf]
  | succ k ih =>
    have r : tally f i (k+1+1) = (if f i then 1 else 0) + tally f (i+1) (k+1) := rfl
    rw [batch,ih,iter,r]
    cases hf : f i <;> simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add]
    · split
      · rfl
      · rw [h]
    · by_cases z : tally f (i+1) (k+1) % 2 = 0
      · rw [if_pos z,if_neg (show (1+tally f (i+1) (k+1)) % 2 ≠ 0 by omega)]
      · rw [if_neg z,if_pos (show (1+tally f (i+1) (k+1)) % 2 = 0 by omega),e]

-- The sparse mover never sees event 1 as its own write, tip or audit.
def toggle (f : Bits) (i : Nat) := if i = 1 then !(f i) else f i

theorem unseen (f : Bits) (t : Nat) (a : Capacity.sparse t = true) :
    toggle f t = f t ∧ Capacity.quotes (toggle f) t = Capacity.quotes f t := by
  simp only [Capacity.sparse,decide_eq_true_eq] at a
  have h (j : Nat) (e : j ≠ 1) : toggle f j = f j := by simp [toggle,e]
  exact ⟨h _ (by omega),Prod.ext (hd_hist _ _ _ (fun j _ => h j (by omega)))
    (hd_hist _ _ _ (fun j _ => h j (by omega)))⟩

-- Present a modified history to the encoder. The decoder is unchanged.
theorem locked_even {E : Signal 7} {D : Decode 7} (q : Exact Capacity.sparse E D) :
    ∃ f g, f 0 = false ∧ f 1 = false ∧ g 0 = true ∧ g 1 = true ∧
      ∀ M, Same Capacity.sparse true E f g M := by
  let U : Capacity.Code := fun f t => E (path (toggle f) t)
  let V : Capacity.Decoder := fun t z => D t (fun i => (z i).map (fun a => (a,false)))
  have ok : Capacity.WithMemory U V := by
    intro f zero t ht
    have eq : past Capacity.sparse (Capacity.sparse t) E (toggle f) t =
        fun i => (Capacity.prefixOf (U f) t i).map (fun a => (a,false)) := by
      funext i
      unfold past Capacity.prefixOf
      rw [ht]
      split
      · next a => simp [U,(unseen f i a.2).1,zero i a.2]
      · rfl
    have a := q (toggle f) t
    rw [eq] at a
    exact a.trans (unseen f t ht).2
  let p := Capacity.targets V
  refine ⟨toggle (Capacity.world p false),toggle (Capacity.world p true),rfl,rfl,rfl,rfl,?_⟩
  intro M t _ ht
  refine ⟨(Capacity.locked U V ok false t ht).trans (Capacity.locked U V ok true t ht).symm,?_⟩
  rw [(unseen _ t ht).1,(unseen _ t ht).1,(Capacity.force p false t ht).2,
    (Capacity.force p true t ht).2]

theorem square_necessary (h : ParityCap 7 A B) : EqualSquares A B := by
  obtain ⟨_,_,q,r⟩ := h Capacity.sparse Capacity.fair
  obtain ⟨f,g,f0,f1,g0,g1,a⟩ := locked_even q
  obtain ⟨M,b⟩ := r true f 0 2
  have same := b g (a M) (by simp [tally,f0,f1,g0,g1])
  intro x
  simpa [batch,f0,f1,g0,g1] using (same x).symm
end Algebra

namespace Algebra
variable {X : Type} {m n : Nat} {A B : X → X}
theorem parity_widen {A B : X → X} (le : m ≤ n)
    (h : ParityCap m A B) : ParityCap n A B := by
  intro s fair
  obtain ⟨E,D,q,r⟩ := h s fair
  let put : Fin m → Fin n := fun i => ⟨i.val, by omega⟩
  let get : Fin n → Fin m := fun j => if a : j.val < m then ⟨j.val,a⟩ else E (path (fun _ => false) 0)
  have inv (i : Fin m) : get (put i) = i := by simp [get,put]
  let E' : Signal n := fun x => put (E x)
  let unpack : History n → History m := fun H i => (H i).map (fun p => (get p.1,p.2))
  refine ⟨E',fun t H y => D t (unpack H) (get y),?_,?_⟩
  · intro f t
    have eq : unpack (past s (s t) E' f t) = past s (s t) E f t := by
      funext i
      unfold unpack past
      split <;> simp [E',inv]
    change D t (unpack _) (get (put _)) = _
    rw [eq,inv,q]
  · intro w f i k
    obtain ⟨M,b⟩ := r w f i k
    refine ⟨M,fun g a => b g ?_⟩
    intro t lt ht
    obtain ⟨u,v⟩ := a t lt ht
    exact ⟨by simpa [E',inv] using congrArg get u,v⟩

theorem parity (m : Nat) (A B : X → X) :
    ParityCap m A B ↔ 4 ≤ m ∧ (8 ≤ m ∨ Commutes A B ∧ EqualSquares A B) := by
  constructor
  · intro h
    have u : CapacityFor true m A B := by
      intro s fair
      obtain ⟨E,D,q,r⟩ := h s fair
      refine ⟨E,D,q,?_⟩
      intro w f i k
      obtain ⟨M,ok⟩ := r w f i k
      exact ⟨M,fun g a t => ok g a (by rw [t rfl])⟩
    refine ⟨floor_four u, ?_⟩
    by_cases big : 8 ≤ m
    · exact Or.inl big
    · exact Or.inr ⟨must_commute (by omega) u,square_necessary (parity_widen (by omega) h)⟩
  · rintro ⟨a,b | ⟨b,d⟩⟩
    · intro s fair
      obtain ⟨E,D,q,r⟩ := widen b (eight false A B) s fair
      refine ⟨E,D,q,?_⟩
      intro w f i k
      obtain ⟨M,ok⟩ := r w f i k
      exact ⟨M,fun g z _ => ok g z (by simp)⟩
    · intro s fair
      obtain ⟨E,D,q,_⟩ := widen a (four_suffices (A:=A) (B:=B) true b) s fair
      refine ⟨E,D,q,?_⟩
      intro w f i k
      refine ⟨0,fun g _ t x => ?_⟩
      cases k with
      | zero => rfl
      | succ j => rw [normal_mod2 b d,normal_mod2 b d,t]
end Algebra
#print axioms Algebra.parity
