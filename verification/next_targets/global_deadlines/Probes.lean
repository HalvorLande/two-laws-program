-- Three last-write probes. No imports needed.
namespace GlobalDeadline
variable {X : Type}
def power (A : X → X) : Nat → X → X
  | 0 => fun x => x
  | n+1 => fun x => A (power A n x)

theorem add (A : X → X) (m n : Nat) (x : X) :
    power A (m+n) x = power A n (power A m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg A ih

def Onto (A : X → X) := ∀ x, ∃ y, A y = x

theorem ontoPower (A : X → X) (h : Onto A) (m : Nat) : Onto (power A m) := by
  induction m with
  | zero => exact fun x => ⟨x,rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨y,rfl⟩ := h x
    obtain ⟨z,rfl⟩ := ih y
    exact ⟨z,rfl⟩

theorem shift (A : X → X) (n : Nat) (x : X) :
    A (power A n x) = power A n (A x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg A ih

-- Chronological words A W A^j B and B W A^j A.
def Probe (A B W : X → X) (j : Nat) :=
  ∀ x, B (power A j (W (A x))) = A (power A j (W (B x)))

theorem extract (A B W : X → X) (a : Onto A) (w : Onto W)
    (zero : Probe A B W 0) (j : Nat) (test : Probe A B W j) (x : X) :
    B (power A j x) = power A j (B x) := by
  obtain ⟨y,rfl⟩ := w x
  obtain ⟨z,rfl⟩ := a y
  have base : B (W (A z)) = A (W (B z)) := zero z
  rw [test z,base,shift A j]

theorem three (A B W : X → X) (a : Onto A) (w : Onto W) (G : Nat)
    (first : Probe A B W 0) (second : Probe A B W G)
    (third : Probe A B W (G+G+1)) (x : X) : B (A x) = A (B x) := by
  obtain ⟨y,rfl⟩ := ontoPower A a (G+G) x
  have h := extract A B W a w first G second
  have eq := extract A B W a w first (G+G+1) third y
  change B (A (power A (G+G) y)) = A (power A (G+G) (B y)) at eq
  rw [eq,add A G G (B y),add A G G y,h (power A G y),h y]

theorem timing (u G : Nat) (h : 2 ≤ G) :
    u + 1 + (G-2) < u + G ∧ u + 1 + (G-1) = u + G := by omega

end GlobalDeadline
#print axioms GlobalDeadline.three
#print axioms GlobalDeadline.timing
