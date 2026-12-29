import Algebra
open TurnOrders Algebra LocalAudit
namespace Minimal

variable {X Y : Type} {s : Order} {E : State → Y} {A B : X → X}

-- All times strictly before t. Own writes are remembered, other labs are silent.
def Prior (s : Order) (E : State → Y) (f g : Bits) (t : Nat) : Prop :=
  ∀ i, i < t → s i = s t → E (path f i) = E (path g i) ∧ f i = g i

def NoExtra (s : Order) (E : State → Y) (t : Nat) : Prop :=
  ∀ f g, Prior s E f g t → Capacity.quotes f t = Capacity.quotes g t →
    E (path f t) = E (path g t)

def Recovers (s : Order) (E : State → Y) : Prop :=
  ∀ t f g, Prior s E f g t → E (path f t) = E (path g t) →
    Capacity.quotes f t = Capacity.quotes g t

def Replay (s : Order) (E : State → Y) (A B : X → X) : Prop :=
  ∀ (w : Bool) (f : Bits) (i k : Nat), ∃ M, ∀ g,
    (∀ t, t ≤ M → s t = w → E (path f t) = E (path g t) ∧ f t = g t) →
    tally g i k = tally f i k → ∀ x, batch A B g i k x = batch A B f i k x

def Eventually (s : Order) (E : State → Y) := ∃ N, ∀ t, N ≤ t → NoExtra s E t

theorem path_agree {f g : Bits} (t : Nat) (e : ∀ i, i < t → f i = g i) :
    path f t = path g t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [path,path,ih (fun i p => e i (by omega)),e t (by omega)]

-- On any fixed schedule, native transcript equality suffices after an
-- initial prefix of arbitrary additional distinctions, if the prefix agrees.
theorem transfer {f g : Bits} {w : Bool} {N M : Nat}
    (m : ∀ t, N ≤ t → NoExtra s E t) (initial : ∀ j, j < N → f j = g j)
    (old : Alike pos s w f g M) :
    ∀ t, t ≤ M → s t = w → E (path f t) = E (path g t) ∧ f t = g t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro le ht
    have eq := old t le ht
    simp only [view,Prod.mk.injEq] at eq
    refine ⟨?_,eq.2.2⟩
    by_cases h : N ≤ t
    · exact m t h f g (fun i a b => ih i a (by omega) (b.trans ht))
        (Prod.ext eq.1 eq.2.1)
    · exact congrArg E (path_agree t (fun i a => initial i (by omega)))

theorem fair_four : Fair four := by
  intro w N
  cases w with
  | false => exact ⟨8*N,by omega,by simp [four]⟩
  | true => exact ⟨8*N+1,by omega,by simp [four]⟩

theorem necessary (m : Eventually four E) (r : Replay four E A B) : Commutes A B := by
  obtain ⟨N,h⟩ := m
  let i := 8*N+1
  have miss : ¬ Learns pos four false i := four_misses N 1 (by decide) (by decide)
  have next : ¬ Learns pos four false (i+1) := four_misses N 2 (by decide) (by decide)
  have same (j : Nat) (a : j ≠ i) (b : j ≠ i+1) : one i j = one (i+1) j := by
    unfold one; rw [beq_false_of_ne a,beq_false_of_ne b]
  obtain ⟨M,ok⟩ := r false (one i) i 2
  have native : Alike pos four false (one i) (one (i+1)) M :=
    alike_of _ _ _ _ _ (fun j l => same j (fun e => miss (e ▸ l)) (fun e => next (e ▸ l))) M
  have al := transfer h (fun j p => same j (by unfold i; omega) (by unfold i; omega)) native
  have z := ok (one (i+1)) al (by rw [tally_one,tally_one,if_pos (by omega),if_pos (by omega)])
  intro x
  simpa [batch,one] using (z x).symm

def bare (x : State) := (hd x.log,hd x.cursor)
theorem bare_ok (f : Bits) (t : Nat) : bare (path f t) = Capacity.quotes f t := by
  rw [bare,path_eq]; rfl

theorem sufficient (ab : Commutes A B) (s : Order) :
    Recovers s bare ∧ (∀ t, NoExtra s bare t) ∧ Replay s bare A B := by
  refine ⟨?_,?_,?_⟩
  · intro t f g _ eq; rwa [bare_ok,bare_ok] at eq
  · intro t f g _ eq; rwa [bare_ok,bare_ok]
  · intro w f i k
    exact ⟨0,fun g _ e x => by rw [normal ab,normal ab,e]⟩

theorem iff_commutes (A B : X → X) :
    (∀ s, Fair s → ∃ (Y : Type) (E : State → Y),
      Recovers s E ∧ Eventually s E ∧ Replay s E A B) ↔ Commutes A B := by
  constructor
  · intro h
    obtain ⟨_,_,_,m,r⟩ := h four fair_four
    exact necessary m r
  · intro ab s _
    obtain ⟨u,v,z⟩ := sufficient ab s
    exact ⟨_,bare,u,⟨0,fun t _ => v t⟩,z⟩
end Minimal
#print axioms Minimal.iff_commutes

namespace Minimal
open TurnOrders Algebra LocalAudit
variable {X : Type}

-- Any unbounded public set of extra slots on *local* turn counts, omitting 0.
def Unbounded (q : Nat → Bool) := ∀ N, ∃ k, N ≤ k ∧ q k = true
def tick (s : Order) (q : Nat → Bool) (w : Bool) (t : Nat) :=
  decide (s t = w) && q (visits s w t)

theorem frequent {s : Order} {q : Nat → Bool} (h : Fair s) (u : Unbounded q)
    (w : Bool) : Unbounded (tick s q w) := by
  intro N
  obtain ⟨k,le,e⟩ := u N
  obtain ⟨t,ht,a⟩ := hit s w (h w) k
  have b := valid s t
  unfold audit at b
  rw [ht,a] at b
  exact ⟨t,by omega,by simp [tick,ht,a,e]⟩

def pulse (s : Order) (q : Nat → Bool) (x : State) : Capacity.Pair × Bool :=
  let t := x.log.length
  let w := s t
  let on := tick s q w
  (bare x,if on t then Sight.readAt x.log (visits on true t+1) else false)

theorem eq_pulse (s : Order) (q : Nat → Bool) (f : Bits) (t : Nat) :
    pulse s q (path f t) =
    (Capacity.quotes f t,if tick s q (s t) t then
       Sight.readAt (hist f t) (visits (tick s q (s t)) true t+1) else false) := by
  simp only [pulse,path_eq,Sight.size,bare,Capacity.quotes]

theorem counted {on : Nat → Bool} (initial : on 0 = false) (t : Nat)
    (ht : on t = true) : visits on true t < t := by
  have b (m : Nat) : visits on true (m+1) ≤ m := by
    induction m with
    | zero => simp [visits,initial]
    | succ m ih => rw [visits]; split <;> omega
  cases t with
  | zero => simp [initial] at ht
  | succ m => exact Nat.lt_succ_of_le (b m)

theorem delivery {s : Order} {q : Nat → Bool} (h : Fair s) (u : Unbounded q)
    (z : q 0 = false) (w : Bool) (n : Nat) :
    ∃ t, s t = w ∧ ∀ f : Bits, (pulse s q (path f t)).2 = f n := by
  obtain ⟨t,ht,v⟩ := hit (tick s q w) true (frequent h u w) n
  have a : s t = w := by have := ht; simp [tick] at this; exact this.1
  have le : n + 1 ≤ t := by
    have lt := counted (on := tick s q w) (by simp [tick,visits,z]) t ht
    omega
  refine ⟨t,a,fun f => ?_⟩
  rw [eq_pulse,a,if_pos ht,v]
  simp only [Sight.readAt,Sight.size,Sight.suffix f _ _ le]
  rfl

theorem sparse_extras {s : Order} {q : Nat → Bool} (h : Fair s)
    (u : Unbounded q) (z : q 0 = false) (A B : X → X) :
    Recovers s (pulse s q) ∧
    (∀ t, q (audit s t) = false → NoExtra s (pulse s q) t) ∧
    Replay s (pulse s q) A B := by
  refine ⟨?_,?_,?_⟩
  · intro t f g _ e
    rw [eq_pulse,eq_pulse] at e
    exact congrArg Prod.fst e
  · intro t off f g _ e
    unfold audit at off
    rw [eq_pulse,eq_pulse,e]
    simp [tick,off]
  · intro w f i k
    have byThen (b : Nat) : ∃ M, ∀ g : Bits,
        (∀ t, t ≤ M → s t = w → pulse s q (path f t) = pulse s q (path g t) ∧ f t = g t) →
        ∀ j, j < b → g j = f j := by
      induction b with
      | zero => exact ⟨0,fun _ _ _ l => (Nat.not_lt_zero _ l).elim⟩
      | succ b ih =>
        obtain ⟨M,a⟩ := ih
        obtain ⟨t,ht,r⟩ := delivery h u z w b
        refine ⟨M+t,fun g hm j l => ?_⟩
        by_cases e : j = b
        · subst j
          exact (r g).symm.trans ((congrArg Prod.snd (hm t (by omega) ht).1.symm).trans (r f))
        · exact a g (fun k lk => hm k (by omega)) j (by omega)
    obtain ⟨M,b⟩ := byThen (i+k)
    exact ⟨M,fun g a _ => batch_congr A B f g k i fun j _ l => b g a j l⟩
end Minimal
#print axioms Minimal.sparse_extras

namespace Minimal
open TurnOrders Algebra LocalAudit

theorem visits_grow (s : Order) (w : Bool) {i t : Nat} (l : i ≤ t) :
    visits s w i ≤ visits s w t := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [visits]
    split <;> omega

theorem late_turns (s : Order) (h : Fair s) (k : Nat) :
    ∃ N, ∀ t, N ≤ t → k ≤ audit s t := by
  obtain ⟨a,_,u⟩ := hit s false (h false) k
  obtain ⟨b,_,v⟩ := hit s true (h true) k
  refine ⟨a+b,fun t l => ?_⟩
  unfold audit
  cases s t with
  | false => exact u ▸ visits_grow s false (i := a) (by omega)
  | true => exact v ▸ visits_grow s true (i := b) (by omega)

theorem dichotomy {X : Type} (q : Nat → Bool) (z : q 0 = false) (A B : X → X) :
    (∀ s, Fair s → ∃ (Y : Type) (E : State → Y), Recovers s E ∧
        (∀ t, q (audit s t) = false → NoExtra s E t) ∧ Replay s E A B)
    ↔ Commutes A B ∨ Unbounded q := by
  constructor
  · intro h
    by_cases u : Unbounded q
    · exact Or.inr u
    apply Or.inl
    obtain ⟨Y,E,_,a,r⟩ := h four fair_four
    apply necessary _ r
    obtain ⟨k,miss⟩ := Classical.not_forall.mp u
    obtain ⟨N,b⟩ := late_turns four fair_four k
    refine ⟨N,fun t l => a t ?_⟩
    cases e : q (audit four t) with
    | false => rfl
    | true => exact (miss ⟨_,b t l,e⟩).elim
  · rintro (c | u) s fair
    · obtain ⟨a,b,r⟩ := sufficient c s
      exact ⟨_,bare,a,fun t _ => b t,r⟩
    · exact ⟨_,pulse s q,sparse_extras fair u z A B⟩

end Minimal
#print axioms Minimal.dichotomy

namespace Minimal
open Algebra TurnOrders

-- Coarsen the on-turn observations at fixed local past, retaining recoverability.
def Coarser {Y Z : Type} (s : Order) (E : State → Y) (t : Nat) (F : State → Z) :=
  ∀ f g, Prior s E f g t → E (path f t) = E (path g t) → F (path f t) = F (path g t)

def Irreducible {Y : Type} (s : Order) (E : State → Y) (t : Nat) :=
  ∀ (Z : Type) (F : State → Z), Coarser s E t F →
    (∀ f g, Prior s E f g t → F (path f t) = F (path g t) →
       Capacity.quotes f t = Capacity.quotes g t) →
    ∀ f g, Prior s E f g t → F (path f t) = F (path g t) → E (path f t) = E (path g t)

theorem minimality {Y : Type} (s : Order) (E : State → Y) (t : Nat)
    (r : Recovers s E) : Irreducible s E t ↔ NoExtra s E t := by
  constructor
  · intro h
    have a : Coarser s E t bare := by
      intro f g p e
      rw [bare_ok,bare_ok]
      exact r t f g p e
    have b := h _ bare a (fun f g _ e => by rwa [bare_ok,bare_ok] at e)
    intro f g p e
    apply b f g p
    rwa [bare_ok,bare_ok]
  · exact fun h _ _ _ recov f g p e => h f g p (recov f g p e)
end Minimal
#print axioms Minimal.minimality

namespace Minimal
open Algebra
-- Public opportunities at local counts 1, 2, 4, ... .
noncomputable def sparseSlots (k : Nat) : Bool := by
  classical
  exact decide (∃ j : Nat, k = 2^j)

theorem test :
    ¬ Commutes flip swap ∧
    (∀ s, Fair s → Recovers s (pulse s sparseSlots) ∧
    (∀ t, sparseSlots (audit s t) = false → NoExtra s (pulse s sparseSlots) t) ∧
    Replay s (pulse s sparseSlots) flip swap) := by
  constructor
  classical
  · intro h
    exact Ne.symm Bool.false_ne_true (congrArg Prod.fst (h (false,false)))
  · intro s h
    apply sparse_extras h
    · intro N
      refine ⟨2^N,Nat.le_of_lt Nat.lt_two_pow_self,?_⟩
      exact decide_eq_true (show ∃ j : Nat, 2^N = 2^j from ⟨N,rfl⟩)
    · unfold sparseSlots
      apply decide_eq_false
      rintro ⟨j,e⟩
      have a : j < 2^j := Nat.lt_two_pow_self
      omega
end Minimal
#print axioms Minimal.test
