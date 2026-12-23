/-! Which orders of turns let a laboratory learn every event?
The model is that of `proofs/agda/Wall1/LawZeroReplay.agda` (section 4), for any type of laboratories.
Lean 4 without Mathlib. Every proof is complete. -/
namespace TurnOrders

/-! ### 1. The growing record and its cursor, copied from `FlatHistory.agda` -/

structure State where
  log : List Bool
  cursor : List Bool

def hd : List Bool → Bool
  | [] => false
  | b :: _ => b

def push (s : State) (x : Bool) : State :=
  match s.cursor with
  | [] => ⟨x :: s.log, x :: s.log⟩
  | _ :: c => ⟨x :: s.log, c⟩

def path (f : Nat → Bool) : Nat → State
  | 0 => ⟨[], []⟩
  | n + 1 => push (path f n) (f n)

/-- Length of the cursor: `n + 1` when event `n` is audited, `0` when nothing is. -/
def pos : Nat → Nat
  | 0 => 0
  | t + 1 => if pos t = 0 then t + 1 else pos t - 1

/-- The first `n` events, newest first. -/
def hist (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => f n :: hist f n

theorem path_eq (f : Nat → Bool) : ∀ t, path f t = ⟨hist f t, hist f (pos t)⟩
  | 0 => rfl
  | t + 1 => by
    rw [path, path_eq f t]
    cases h : pos t with
    | zero => simp [push, pos, h, hist]
    | succ k => simp [push, pos, h, hist]

/-- The closed form of the schedule, as an invariant. -/
theorem pos_inv : ∀ t, ∃ k, t + pos t + 2 = 2 ^ (k + 1) ∧ 2 ^ k ≤ t + 1
  | 0 => ⟨0, by simp [pos], by simp⟩
  | t + 1 => by
    obtain ⟨k, h1, h2⟩ := pos_inv t
    by_cases h : pos t = 0
    · refine ⟨k + 1, ?_, by omega⟩
      have : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := Nat.pow_succ ..
      simp only [pos, h, if_true]; omega
    · refine ⟨k, ?_, by omega⟩
      simp only [pos, h, if_false]; omega

/-- Event `n` is audited at time `t` exactly when `t > n` and `t + n + 3` is a power of two. -/
theorem audit_iff (t n : Nat) : pos t = n + 1 ↔ n < t ∧ ∃ k, t + n + 3 = 2 ^ k := by
  obtain ⟨k, h1, h2⟩ := pos_inv t
  have e : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
  constructor
  · intro h; exact ⟨by omega, k + 1, by omega⟩
  · rintro ⟨lt, j, hj⟩
    have e2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ ..
    have a : k < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega)
    have b : j < k + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega)
    have : j = k + 1 := by omega
    subst this; omega

/-! ### 2. Knowledge, for any schedule of audits -/

/-- What the mover sees and does at time `t`, if the cursor has length `p t`. -/
def view (p : Nat → Nat) (f : Nat → Bool) (t : Nat) : Bool × Bool × Bool :=
  (hd (hist f t), hd (hist f (p t)), f t)

/-- In the published world this is the last entry, the audited entry and the mover's own act. -/
theorem view_real (f : Nat → Bool) (t : Nat) :
    view pos f t = (hd (path f t).log, hd (path f t).cursor, f t) := by
  rw [path_eq]; rfl

variable {Lab : Type}

/-- `w` cannot tell the histories `f` and `g` apart up to time `M`, with perfect memory. -/
def Alike (p : Nat → Nat) (s : Nat → Lab) (w : Lab) (f g : Nat → Bool) (M : Nat) : Prop :=
  ∀ t, t ≤ M → s t = w → view p f t = view p g t

/-- At time `t` the mover meets event `n`: its own act, the last entry or the audited one. -/
def Meets (p : Nat → Nat) (n t : Nat) : Prop := t = n ∨ t = n + 1 ∨ p t = n + 1

def Learns (p : Nat → Nat) (s : Nat → Lab) (w : Lab) (n : Nat) : Prop := ∃ t, s t = w ∧ Meets p n t

def Informed (p : Nat → Nat) (s : Nat → Lab) (w : Lab) : Prop :=
  ∀ f n, ∃ M, ∀ g, Alike p s w f g M → g n = f n

theorem hd_hist (f g : Nat → Bool) (k : Nat) (h : ∀ n, k = n + 1 → f n = g n) :
    hd (hist f k) = hd (hist g k) := by
  cases k with
  | zero => rfl
  | succ n => exact h n rfl

theorem alike_of (p : Nat → Nat) (s : Nat → Lab) (w : Lab) (f g : Nat → Bool)
    (h : ∀ n, Learns p s w n → f n = g n) (M : Nat) : Alike p s w f g M := by
  intro t _ ht
  have a : hd (hist f t) = hd (hist g t) :=
    hd_hist f g t fun n e => h n ⟨t, ht, Or.inr (Or.inl e)⟩
  have b : hd (hist f (p t)) = hd (hist g (p t)) :=
    hd_hist f g (p t) fun n e => h n ⟨t, ht, Or.inr (Or.inr e)⟩
  have c : f t = g t := h t ⟨t, ht, Or.inl rfl⟩
  simp only [view, a, b, c]

theorem learned {p : Nat → Nat} {s : Nat → Lab} {w : Lab} {n t : Nat} (ht : s t = w) (m : Meets p n t)
    {f g : Nat → Bool} {M : Nat} (le : t ≤ M) (al : Alike p s w f g M) : g n = f n := by
  have e := al t le ht
  simp only [view, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  rcases m with h | h | h
  · subst h; exact e3.symm
  · subst h; exact e1.symm
  · rw [h] at e2; exact e2.symm

def one (i : Nat) : Nat → Bool := fun n => n == i

theorem informed_iff (p : Nat → Nat) (s : Nat → Lab) (w : Lab) :
    Informed p s w ↔ ∀ n, Learns p s w n := by
  constructor
  · intro h n
    apply Classical.byContradiction; intro no
    obtain ⟨M, hM⟩ := h (fun _ => false) n
    have := hM (one n) (alike_of p s w _ _ (fun i hi => by
      have : i ≠ n := fun e => no (e ▸ hi)
      simp [one, this]) M)
    simp [one] at this
  · intro h f n
    obtain ⟨t, ht, m⟩ := h n
    exact ⟨t, fun g al => learned ht m (Nat.le_refl t) al⟩

/-- **The criterion.** In the published world `w` learns every event iff for each `n` it moves at time
`n`, at time `n + 1`, or at some later time `t` with `t + n + 3` a power of two. -/
theorem criterion (s : Nat → Lab) (w : Lab) :
    Informed pos s w ↔ ∀ n, ∃ t, s t = w ∧ (t = n ∨ t = n + 1 ∨ (n < t ∧ ∃ k, t + n + 3 = 2 ^ k)) := by
  rw [informed_iff]
  simp only [Learns, Meets, audit_iff]

/-! ### 3. Replay, with and without the public tally -/

def batch {Site : Type} (A B : Site → Site) (f : Nat → Bool) : Nat → Nat → Site → Site
  | _, 0, x => x
  | n, k + 1, x => batch A B f (n + 1) k (if f n then B x else A x)

/-- How many of the `k` calls from `n` on are `B`. The rest are `A`. -/
def tally (f : Nat → Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | n, k + 1 => (if f n then 1 else 0) + tally f (n + 1) k

def ReplaysAlone (p : Nat → Nat) (s : Nat → Lab) (w : Lab) {Site : Type} (A B : Site → Site) : Prop :=
  ∀ f n k, ∃ M, ∀ g, Alike p s w f g M → ∀ x, batch A B g n k x = batch A B f n k x

def Replays (p : Nat → Nat) (s : Nat → Lab) (w : Lab) {Site : Type} (A B : Site → Site) : Prop :=
  ∀ f n k, ∃ M, ∀ g, Alike p s w f g M → tally g n k = tally f n k →
    ∀ x, batch A B g n k x = batch A B f n k x

theorem batch_congr {Site : Type} (A B : Site → Site) (f g : Nat → Bool) :
    ∀ k n, (∀ i, n ≤ i → i < n + k → g i = f i) → ∀ x, batch A B g n k x = batch A B f n k x
  | 0, _, _, _ => rfl
  | k + 1, n, h, x => by
    simp only [batch, h n (Nat.le_refl n) (by omega)]
    exact batch_congr A B f g k (n + 1) (fun i a b => h i (by omega) (by omega)) _

/-- One time by which `w` has met everything in the batch that it ever meets. -/
theorem by_then (p : Nat → Nat) (s : Nat → Lab) (w : Lab) (f : Nat → Bool) (n : Nat) :
    ∀ k, ∃ M, ∀ g, Alike p s w f g M → ∀ i, n ≤ i → i < n + k → Learns p s w i → g i = f i
  | 0 => ⟨0, fun _ _ i a b _ => by omega⟩
  | k + 1 => by
    obtain ⟨M, hM⟩ := by_then p s w f n k
    by_cases l : Learns p s w (n + k)
    · obtain ⟨t, ht, m⟩ := l
      refine ⟨M + t, fun g al i a b li => ?_⟩
      by_cases e : i = n + k
      · subst e; exact learned ht m (by omega) al
      · exact hM g (fun u hu => al u (by omega)) i a (by omega) li
    · refine ⟨M, fun g al i a b li => ?_⟩
      by_cases e : i = n + k
      · subst e; exact absurd li l
      · exact hM g al i a (by omega) li

/-- Without the tally a single pair of different calls already needs full information. -/
theorem alone_iff (p : Nat → Nat) (s : Nat → Lab) (w : Lab) {Site : Type} (A B : Site → Site)
    (x : Site) (ne : A x ≠ B x) : ReplaysAlone p s w A B ↔ Informed p s w := by
  constructor
  · intro h f n
    obtain ⟨M, hM⟩ := h f n 1
    refine ⟨M, fun g al => ?_⟩
    have := hM g al x
    simp only [batch] at this
    revert this
    cases g n <;> cases f n <;> simp [ne, Ne.symm ne]
  · intro h f n k
    obtain ⟨M, hM⟩ := by_then p s w f n k
    exact ⟨M, fun g al => batch_congr A B f g k n fun i a b => hM g al i a b ((informed_iff p s w).1 h i)⟩

theorem tally_congr (f g : Nat → Bool) :
    ∀ k n, (∀ i, n ≤ i → i < n + k → g i = f i) → tally g n k = tally f n k
  | 0, _, _ => rfl
  | k + 1, n, h => by
    simp only [tally, h n (Nat.le_refl n) (by omega)]
    rw [tally_congr f g k (n + 1) fun i a b => h i (by omega) (by omega)]

/-- If only one event is unknown, the tally supplies it. -/
theorem tally_fills (f g : Nat → Bool) (e : Nat) :
    ∀ k n, (∀ i, n ≤ i → i < n + k → i ≠ e → g i = f i) → tally g n k = tally f n k →
      ∀ i, n ≤ i → i < n + k → g i = f i
  | 0, _, _, _, i, a, b => by omega
  | k + 1, n, h, t, i, a, b => by
    simp only [tally] at t
    by_cases c : n = e
    · subst c
      have r := tally_congr f g k (n + 1) fun j a b => h j (by omega) (by omega) (by omega)
      by_cases d : i = n
      · subst d; revert t; rw [r]; cases g i <;> cases f i <;> simp
      · exact h i a b d
    · have q := h n (Nat.le_refl n) (by omega) c
      rw [q] at t
      by_cases d : i = n
      · subst d; exact q
      · exact tally_fills f g e k (n + 1) (fun j a b => h j (by omega) (by omega))
          (by omega) i (by omega) (by omega)

theorem tally_one (i : Nat) : ∀ k n, tally (one i) n k = if n ≤ i ∧ i < n + k then 1 else 0
  | 0, n => by simp only [tally]; split <;> omega
  | k + 1, n => by
    simp only [tally, tally_one i k (n + 1), one, beq_iff_eq]
    split <;> split <;> split <;> omega

theorem last_call (f : Nat → Bool) :
    ∀ k n x, batch (fun _ => false) (fun _ => true) f n (k + 1) x = f (n + k)
  | 0, n, x => by cases h : f n <;> simp [batch, h]
  | k + 1, n, x => by
    rw [batch, last_call f k (n + 1)]; congr 1; omega

/-- **With the tally**: all batches of all calls can be replayed iff at most one event is never learned. -/
theorem replays_iff (p : Nat → Nat) (s : Nat → Lab) (w : Lab) :
    (∀ (Site : Type) (A B : Site → Site), Replays p s w A B) ↔
      ∀ i j, ¬ Learns p s w i → ¬ Learns p s w j → i = j := by
  constructor
  · intro h
    have key : ∀ i j, i < j → ¬ Learns p s w i → ¬ Learns p s w j → False := by
      intro i j lt hi hj
      obtain ⟨M, hM⟩ := h Bool (fun _ => false) (fun _ => true) (one i) i (j - i + 1)
      have al : Alike p s w (one i) (one j) M := alike_of p s w _ _ (fun n hn => by
        have a : n ≠ i := fun e => hi (e ▸ hn)
        have b : n ≠ j := fun e => hj (e ▸ hn)
        show (n == _) = (n == _); rw [beq_false_of_ne a, beq_false_of_ne b]) M
      have := hM (one j) al (by
        rw [tally_one, tally_one, if_pos (by omega), if_pos (by omega)]) true
      rw [last_call, last_call, show i + (j - i) = j by omega] at this
      have ne : j ≠ i := by omega
      simp [one, ne] at this
    intro i j hi hj
    rcases Nat.lt_trichotomy i j with l | e | l
    · exact (key i j l hi hj).elim
    · exact e
    · exact (key j i l hj hi).elim
  · intro h Site A B f n k
    obtain ⟨M, hM⟩ := by_then p s w f n k
    refine ⟨M, fun g al t => batch_congr A B f g k n ?_⟩
    by_cases ex : ∃ e, ¬ Learns p s w e
    · obtain ⟨e, he⟩ := ex
      refine tally_fills f g e k n (fun i a b ne => hM g al i a b ?_) t
      exact Classical.byContradiction fun no => ne (h i e no he)
    · intro i a b
      exact hM g al i a b (Classical.byContradiction fun no => ex ⟨i, no⟩)

/-! ### 4. No schedule fixed in advance serves every fair order -/

/-- Let the schedule audit every event for ever, as Law 0 asks. Then some order in which both
laboratories move for ever keeps events 0 and 1 from the second one, so it can never replay the
batch of these two calls if their order matters, even when told the tally. -/
theorem no_fixed_schedule (p : Nat → Nat) (standing : ∀ n N, ∃ t, N ≤ t ∧ p t = n + 1) :
    ∃ s : Nat → Bool, (∀ v N, ∃ t, N ≤ t ∧ s t = v) ∧ ¬ Learns p s true 0 ∧ ¬ Learns p s true 1 ∧
      ∀ (Site : Type) (A B : Site → Site) x, A (B x) ≠ B (A x) → ¬ Replays p s true A B := by
  let s : Nat → Bool := fun t => !(decide (t ≤ 2) || p t == 1 || p t == 2)
  have h0 : ¬ Learns p s true 0 := by
    rintro ⟨t, ht, m⟩
    simp [s] at ht; rcases m with h | h | h <;> omega
  have h1 : ¬ Learns p s true 1 := by
    rintro ⟨t, ht, m⟩
    simp [s] at ht; rcases m with h | h | h <;> omega
  refine ⟨s, ?_, h0, h1, ?_⟩
  · intro v N
    cases v with
    | false => obtain ⟨t, a, b⟩ := standing 0 N; exact ⟨t, a, by simp [s, b]⟩
    | true =>
      obtain ⟨t, a, b⟩ := standing 2 (N + 3)
      exact ⟨t, by omega, by simp [s, b]; omega⟩
  · intro Site A B x ne h
    obtain ⟨M, hM⟩ := h (one 0) 0 2
    have al : Alike p s true (one 0) (one 1) M := alike_of p s true _ _ (fun n hn => by
      have a : n ≠ 0 := fun e => h0 (e ▸ hn)
      have b : n ≠ 1 := fun e => h1 (e ▸ hn)
      show (n == _) = (n == _); rw [beq_false_of_ne a, beq_false_of_ne b]) M
    have := hM (one 1) al (by simp [tally, one]) x
    simp [batch, one] at this
    exact ne this.symm

/-! ### 5. Checks on the published orders -/

def alternating (t : Nat) : Bool := t % 2 == 1
/-- `true` at times 1 to 4 of every eight, as `four` in the Agda. -/
def four (t : Nat) : Bool := decide (1 ≤ t % 8 ∧ t % 8 ≤ 4)

theorem alternating_informs (w : Bool) : Informed pos alternating w := by
  rw [criterion]; intro n
  by_cases h : alternating n = w
  · exact ⟨n, h, Or.inl rfl⟩
  · refine ⟨n + 1, ?_, Or.inr (Or.inl rfl)⟩
    revert h
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · have e' : (n + 1) % 2 = 1 := by omega
      cases w <;> simp [alternating, e, e']
    · have e' : (n + 1) % 2 = 0 := by omega
      cases w <;> simp [alternating, e, e']

/-- In the published order of four, THREE calls of each run stay unknown, not only two. -/
theorem four_misses (j i : Nat) (a : 1 ≤ i) (b : i ≤ 3) : ¬ Learns pos four false (8 * j + i) := by
  rintro ⟨t, ht, m⟩
  simp only [Meets, audit_iff] at m
  have no : ¬ (1 ≤ t % 8 ∧ t % 8 ≤ 4) := by simpa [four] using ht
  rcases m with h | h | ⟨lt, k, h⟩
  · omega
  · omega
  · match k, h with
    | 0, h => simp at h
    | 1, h => simp at h
    | 2, h => simp at h; omega
    | k + 3, h =>
      have : 2 ^ (k + 3) = 2 ^ k * 8 := Nat.pow_add ..
      omega

end TurnOrders

#print axioms TurnOrders.criterion
#print axioms TurnOrders.alone_iff
#print axioms TurnOrders.replays_iff
#print axioms TurnOrders.no_fixed_schedule
#print axioms TurnOrders.alternating_informs
#print axioms TurnOrders.four_misses
