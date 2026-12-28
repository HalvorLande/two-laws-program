import Local
open TurnOrders LocalAudit
namespace Sight
variable {L : Type} [DecidableEq L]

-- The state stores the log newest first. The second sight reads only this state.
def readAt (xs : List Bool) (k : Nat) := hd (xs.drop (xs.length - k))
def seen (s : Nat → L) (x : State) :=
  (hd x.log, readAt x.log (cursor s x.log.length))

theorem size (f : Nat → Bool) (t : Nat) : (hist f t).length = t := by
  induction t <;> simp_all [hist]

theorem suffix (f : Nat → Bool) (k t : Nat) (h : k ≤ t) :
    (hist f t).drop (t-k) = hist f k := by
  induction h with
  | refl => simp
  | @step t h ih =>
    have kt : k ≤ t := h
    rw [show t+1-k = (t-k)+1 by omega, hist]
    exact ih

theorem bridge (s : Nat → L) (f : Nat → Bool) (t : Nat) :
    seen s (path f t) = (hd (hist f t),hd (hist f (cursor s t))) := by
  simp only [seen, path_eq, readAt, size, suffix f _ t (legal s t)]

-- Even without remembering acts, equality of sights up to a finite time fixes n.
theorem informed (s : Nat → L) (w : L) (fair : ∀ N, ∃ t, N ≤ t ∧ s t = w)
    (n : Nat) : ∃ M, ∀ f g : Nat → Bool,
      (∀ t, t ≤ M → s t = w → seen s (path f t) = seen s (path g t)) → f n = g n := by
  obtain ⟨m,_,hm,e⟩ := standing s w fair n 0
  refine ⟨m, fun f g h => ?_⟩
  have eq := congrArg Prod.snd (h m (by omega) hm)
  rw [bridge,bridge,e] at eq
  exact eq

theorem joint (s : Nat → L) (f g : Nat → Bool)
    (h : ∀ t, seen s (path f t) = seen s (path g t)) : f = g := by
  funext n
  have eq := congrArg Prod.fst (h (n+1))
  rw [bridge,bridge] at eq
  exact eq

theorem sighted (s : Nat → L) (t : Nat) :
    seen s (path (fun _ => false) (t+1)) ≠ seen s (path (fun _ => true) (t+1)) := by
  rw [bridge, bridge]
  simp [hist, hd]

-- Equal current sights and equal future writes can hide a later forced quote.
theorem hidden (s : Nat → L) (t : Nat) (late : 3 ≤ t) :
    ∃ (f g : Nat → Bool) (k : Nat), t ≤ k ∧
    seen s (path f t) = seen s (path g t) ∧ (∀ j, t ≤ j → f j = g j) ∧
    hd (path f k).cursor ≠ hd (path g k).cursor := by
  let i := if cursor s t = 1 then 1 else 0
  have small : i ≤ 1 := by unfold i; split <;> omega
  have skip : cursor s t ≠ i+1 := by unfold i; split <;> omega
  let m := t+i+4
  have big : m < 2^m := Nat.lt_two_pow_self
  let k := 2^m-(i+3)
  have e : pos k = i+1 := (audit_iff k i).mpr ⟨by unfold k; omega,m,by unfold k; omega⟩
  have same (j : Nat) (ne : j ≠ i) : false = one i j := by simp [one,ne]
  refine ⟨fun _ => false, one i,k,by unfold k; omega,?_,fun j _ => same j (by omega),?_⟩
  · rw [bridge,bridge]
    exact Prod.ext (hd_hist _ _ _ (fun j _ => same j (by omega)))
      (hd_hist _ _ _ (fun j _ => same j (by omega)))
  · simp [path_eq,e,hist,hd,one]

-- The original quote stream still misses event 1 in the four-turn example.
theorem separation :
    (∃ M, ∀ f g : Nat → Bool,
      (∀ t, t ≤ M → four t = false → seen four (path f t) = seen four (path g t)) →
        f 1 = g 1) ∧ ¬ Learns pos four false 1 := by
  refine ⟨informed four false ?_ 1, four_misses 0 1 (by decide) (by decide)⟩
  intro N
  exact ⟨8*N, by omega, by simp [four]⟩
end Sight
#print axioms Sight.separation
#print axioms Sight.hidden
#print axioms Sight.joint
#print axioms Sight.sighted

-- At t=4 the current two cells alone do not determine the old quote.
theorem Sight.blind_quote :
    Sight.seen four (path (fun _ => false) 4) = Sight.seen four (path (one 1) 4) ∧
    hd (path (fun _ => false) 4).cursor ≠ hd (path (one 1) 4).cursor := by decide
#print axioms Sight.blind_quote

namespace Sight
variable {L : Type} [DecidableEq L]

def triple (s : Nat → L) (x : State) := (seen s x, hd x.cursor)

theorem triple_informed (s : Nat → L) (w : L) (fair : ∀ N, ∃ t, N ≤ t ∧ s t = w)
    (n : Nat) : ∃ M, ∀ f g : Nat → Bool,
      (∀ t, t ≤ M → s t = w → triple s (path f t) = triple s (path g t)) → f n = g n := by
  obtain ⟨m,e⟩ := informed s w fair n
  exact ⟨m, fun f g h => e f g (fun t le ht => congrArg Prod.fst (h t le ht))⟩

theorem triple_quotes (s : Nat → L) (x : State) :
    ((triple s x).1.1, (triple s x).2) = (hd x.log,hd x.cursor) := rfl

theorem triple_hidden (s : Nat → L) (t : Nat) (late : 4 ≤ t) :
    ∃ (f g : Nat → Bool) (k : Nat), t ≤ k ∧
    triple s (path f t) = triple s (path g t) ∧ (∀ j, t ≤ j → f j = g j) ∧
    hd (path f k).cursor ≠ hd (path g k).cursor := by
  have pick : ∃ i : Nat, i ≤ 2 ∧ cursor s t ≠ i+1 ∧ pos t ≠ i+1 := by
    by_cases a : cursor s t = 1 ∨ pos t = 1
    · by_cases b : cursor s t = 2 ∨ pos t = 2
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  obtain ⟨i,small,skip,other⟩ := pick
  let m := t+i+4
  have big : m < 2^m := Nat.lt_two_pow_self
  let k := 2^m-(i+3)
  have e : pos k = i+1 := (audit_iff k i).mpr ⟨by unfold k; omega,m,by unfold k; omega⟩
  have same (j : Nat) (ne : j ≠ i) : false = one i j := by simp [one,ne]
  refine ⟨fun _ => false, one i,k,by unfold k; omega,?_,fun j _ => same j (by omega),?_⟩
  · unfold triple
    rw [bridge,bridge,path_eq,path_eq]
    exact Prod.ext (Prod.ext (hd_hist _ _ _ (fun j _ => same j (by omega)))
      (hd_hist _ _ _ (fun j _ => same j (by omega))))
      (hd_hist _ _ _ (fun j _ => same j (by omega)))
  · simp [path_eq,e,hist,hd,one]
end Sight
#print axioms Sight.triple_hidden
#print axioms Sight.triple_informed
#print axioms Sight.triple_quotes
