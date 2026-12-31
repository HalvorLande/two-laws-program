import Controller
open Thin Controller LocalAudit TurnOrders
namespace Deadline
abbrev Word (n : Nat) := Fin n → Bool
variable {n q m d : Nat}

def takeN (n : Nat) (f : Bits) : Word n := fun i => f i.val
def fill (w : Word n) (i : Nat) : Bool := if h : i < n then w ⟨i,h⟩ else false
theorem back (w : Word n) : takeN n (fill w) = w := by
  funext i; simp [takeN,fill]

-- Prefix length n. Visits before n are free. At t = n the prefix is complete.
def afterN (n : Nat) (s : Bits) (t : Nat) : Bool := if n ≤ t then s t else false
def rank (n : Nat) (s : Bits) := visits (afterN n s) true

def Delivers (M : Machine m) (d : Nat) (R : Word n → Word n → Prop) :=
  ∀ s, Fair s → ∀ f g, (∀ t, s t = true → (t < n ∨ rank n s t < d) →
    message M f t (state M f s t) = message M g t (state M g s t)) →
    R (takeN n f) (takeN n g)

abbrev Autom (q m : Nat) :=
  Fin (q+1) × (Fin (q+1) → Fin m) × (Fin (q+1) → Fin (q+1))

def walk (a : Autom q m) : Nat → Fin (q+1)
| 0 => a.1
| k+1 => a.2.2 (walk a k)

def report (a : Autom q m) (k : Nat) : Fin m := a.2.1 (walk a k)
def Code (q m d : Nat) (R : Word n → Word n → Prop) :=
  ∃ e : Word n → Autom q m, ∀ x y, (∀ k, k < d → report (e x) k = report (e y) k) → R x y

-- Tables indexed by binary words are a finite palette.
theorem words {C : Type} (c : FiniteColor C) (n : Nat) : FiniteColor (Word n → C) := by
  induction n with
  | zero =>
    intro P b f
    obtain ⟨_,h⟩ := c P b (fun i => f i (fun _ => false))
    obtain ⟨i,_,_,hi⟩ := h 0
    refine ⟨f i,fun N => ?_⟩
    obtain ⟨j,l,p,e⟩ := h N
    refine ⟨j,l,p,?_⟩
    funext w
    rw [show w = fun _ => false by funext x; exact Fin.elim0 x]
    exact e.trans hi.symm
  | succ n ih =>
    intro P b f
    let extend := fun (a : Bool) (w : Word n) (j : Fin (n+1)) => (Fin.cases a w j : Bool)
    obtain ⟨_,h⟩ := prod ih ih P b (fun i =>
      (fun w => f i (extend false w),fun w => f i (extend true w)))
    obtain ⟨i,_,_,hi⟩ := h 0
    refine ⟨f i,fun N => ?_⟩
    obtain ⟨j,l,p,e⟩ := h N
    refine ⟨j,l,p,?_⟩
    funext w
    have eta : w = extend (w 0) (fun u => w u.succ) := by
      funext u; cases u using Fin.cases <;> rfl
    rw [eta]
    cases w 0 with
    | false => exact congrFun (congrArg Prod.fst (e.trans hi.symm)) _
    | true => exact congrFun (congrArg Prod.snd (e.trans hi.symm)) _

def profile (M : Machine m) (q : Nat) (u v : Nat) (w : Word n) : Autom q m :=
  (cut q (state M (fill w) (fun _ => false) u),
   fun x => M.out (fill w) u x.val,
   fun x => cut q (Controller.bridge M (fill w) u x.val v))

theorem hide (n : Nat) : Big (fun t => n < t ∧ pos t = n+1) := by
  intro N
  let k := N+2*n+4
  have big : k < 2^k := Nat.lt_two_pow_self
  refine ⟨2^k-(n+3),by omega,by omega,(audit_iff _ _).mpr ⟨by omega,k,by omega⟩⟩

theorem fixed_view (w : Word n) {t : Nat} (l : n < t) (e : pos t = n+1) :
    view pos (fill w) t = (false,false,false) := by
  cases t with
  | zero => omega
  | succ t =>
    simp [view,e,hd,hist,fill,show ¬t < n by omega,show ¬t+1 < n by omega]

theorem quiet (n : Nat) (s : Bits) (u v : Nat) (l : u ≤ v)
    (h : ∀ t, u ≤ t → t < v → s t = false) : rank n s v = rank n s u := by
  induction l with
  | refl => rfl
  | @step v l ih =>
    have hh : afterN n s v = false := by simp [afterN,h v l (by omega)]
    change visits _ _ (v+1) = _
    rw [visits]
    simpa [hh,rank] using ih (fun t a b => h t a (by omega))

theorem reduction (M : Machine m) (fit : Fits M (fun _ => q+1))
    (R : Word n → Word n → Prop) (service : Delivers M d R) : Code q m d R := by
  classical
  obtain ⟨Q,e,sub,h⟩ := ramsey (words (prod (fin (q+1))
      (prod (tab (fin m)) (tab (fin (q+1))))) n)
    ⟨_,hide n⟩ (profile M q)
  let s := order Q
  have turn (t : Nat) : s t = true ↔ Q.set t := by simp [s,order]
  have fair : Fair s := by
    apply fairOrder
    intro N
    obtain ⟨u,l,p⟩ := Q.big N
    refine ⟨u+1,by omega,fun b => ?_⟩
    have z : pos u = n+1 := (sub u p).2
    have z' : pos (u+1) = n+1 := (sub _ b).2
    simp [pos,z] at z'
  have state_walk (w : Word n) (t : Nat) (ht : Q.set t) :
      state M (fill w) s t = (walk (e w) (rank n s t)).val := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      have small := Nat.le_of_lt_succ (fit (fill w) s t)
      have unc : (cut q (state M (fill w) s t)).val = state M (fill w) s t :=
        Nat.min_eq_left small
      rcases prev s t with a | ⟨u,hu,l,gap⟩
      · obtain ⟨v,b,c⟩ := Q.big (t+1)
        have eq := congrArg Prod.fst (congrFun (h t v ht c b) w)
        have r : rank n s t = 0 := quiet n s 0 t (by omega) (fun j _ => a j)
        rw [r,walk,← eq,← unc,initial M _ s t a]
        rfl
      · have p := (turn u).mp hu
        have hu' : afterN n s u = true := by
          rw [afterN,if_pos (Nat.le_of_lt (sub u p).1),hu]
        have r : rank n s t = rank n s u + 1 := by
          rw [quiet n s (u+1) t l (fun j x => gap j x)]
          simp [rank,visits,hu']
        have eq := congrArg (fun z => z.2.2) (congrFun (h u t p ht l) w)
        dsimp only at eq
        rw [r,walk,← eq,← unc,between M _ s u t hu l gap,ih u l p]
        rfl
  have msg (w : Word n) (t : Nat) (p : Q.set t) :
      message M (fill w) t (state M (fill w) s t) =
        (report (e w) (rank n s t),false,false,false) := by
    obtain ⟨v,l,a⟩ := Q.big (t+1)
    have eq := congrArg (fun z => z.2.1) (congrFun (h t v p a l) w)
    dsimp only at eq
    rw [message,state_walk w t p,fixed_view w (sub t p).1 (sub t p).2,report,← eq]
    rfl
  refine ⟨e,fun x y same => ?_⟩
  have r := service s fair (fill x) (fill y)
  rw [back,back] at r
  apply r
  intro t ht k
  have p := (turn t).mp ht
  have l := (sub t p).1
  rw [msg x t p,msg y t p,same _ (by omega)]

-- Renumber states separately for each word so physical state 0 is always initial.
def swap (a x : Fin (q+1)) :=
  if x = 0 then a else if x = a then 0 else x

theorem swap_twice (a x : Fin (q+1)) : swap a (swap a x) = x := by
  by_cases e : x = 0
  · subst x; by_cases h : a = 0 <;> simp [swap,h]
  by_cases h : x = a
  · subst a; simp [swap,e]
  · simp [swap,e,h]

def send (e : Word n → Autom q m) : Machine m where
  init := fun _ => 0
  tick := fun f t w x =>
    if n ≤ t ∧ w = true then
      let a := e (takeN n f)
      (swap a.1 (a.2.2 (swap a.1 (cut q x)))).val
    else x
  out := fun f t x =>
    if n ≤ t then
      let a := e (takeN n f)
      a.2.1 (swap a.1 (cut q x))
    else (e (fun _ => false)).2.1 0

def PastOnly (M : Machine m) : Prop :=
  (∀ f g, M.init f = M.init g) ∧
  ∀ f g t, (∀ i, i < t → f i = g i) →
    M.out f t = M.out g t ∧ M.tick f t = M.tick g t

theorem causal (e : Word n → Autom q m) : PastOnly (send e) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro f g t h
  by_cases l : n ≤ t
  · have a : takeN n f = takeN n g := by
      funext i; exact h i.val (Nat.lt_of_lt_of_le i.isLt l)
    simp [send,l,a]
  · simp [send,l]

theorem cut_val (a : Fin (q+1)) : cut q a.val = a := by
  exact Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ a.isLt))

theorem follows (e : Word n → Autom q m) (f s : Bits) (t : Nat) :
    state (send e) f s t =
    (swap (e (takeN n f)).1 (walk (e (takeN n f)) (rank n s t))).val := by
  induction t with
  | zero =>
    change 0 = (swap (e (takeN n f)).1 (e (takeN n f)).1).val
    by_cases h : (e (takeN n f)).1 = 0 <;> simp [swap,h]
  | succ t ih =>
    rw [state,ih]
    by_cases l : n ≤ t
    · cases h : s t <;> simp [send,rank,visits,afterN,l,h,cut_val,swap_twice,walk]
    · simp [send,rank,visits,afterN,l]

theorem bounded (e : Word n → Autom q m) : Fits (send e) (fun _ => q+1) := by
  intro f s t
  rw [follows]
  exact Fin.isLt _

theorem emits (e : Word n → Autom q m) (f s : Bits) (t : Nat) (l : n ≤ t) :
    (send e).out f t (state (send e) f s t) = report (e (takeN n f)) (rank n s t) := by
  rw [follows]
  simp [send,l,report,cut_val,swap_twice]

theorem realizes (e : Word n → Autom q m) (R : Word n → Word n → Prop)
    (works : ∀ x y, (∀ k, k < d → report (e x) k = report (e y) k) → R x y) :
    Delivers (send e) d R := by
  intro s fair f g h
  apply works
  intro k l
  have often : ∀ N, ∃ t, N ≤ t ∧ afterN n s t = true := by
    intro N
    obtain ⟨t,b,u⟩ := fair true (N+n)
    exact ⟨t,by omega,by simp [afterN,show n ≤ t by omega,u]⟩
  obtain ⟨t,u,z⟩ := hit (afterN n s) true often k
  change rank n s t = k at z
  have lo : n ≤ t := by by_cases a : n ≤ t; exact a; simp [afterN,a] at u
  rw [afterN,if_pos lo] at u
  have eq := congrArg Prod.fst (h t u (Or.inr (by omega)))
  simp only [message,emits e f s t lo,emits e g s t lo,z] at eq
  exact eq

theorem exact (q m d : Nat) (R : Word n → Word n → Prop) :
    (∃ M : Machine m, Fits M (fun _ => q+1) ∧ PastOnly M ∧ Delivers M d R) ↔
    Code q m d R := by
  constructor
  · rintro ⟨M,h,_,a⟩
    exact reduction M h R a
  · rintro ⟨e,h⟩
    exact ⟨send e,bounded e,causal e,realizes e R h⟩
end Deadline
#print axioms Deadline.reduction
#print axioms Deadline.causal
#print axioms Deadline.exact

namespace Deadline
variable {q m d : Nat}

-- At q+1 states position q+1 must revisit one of positions 0 through q.
theorem collision (k : Nat) (f : Nat → Nat) (bd : ∀ i, i ≤ k → f i < k) :
    ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
  induction k generalizing f with
  | zero => have := bd 0 (by omega); omega
  | succ k ih =>
    by_cases c : ∃ i, i ≤ k ∧ f i = f (k+1)
    · obtain ⟨i,l,h⟩ := c
      exact ⟨i,k+1,by omega,by omega,h⟩
    have ne (i : Nat) (h : i ≤ k) : f i ≠ f (k+1) := fun e => c ⟨i,h,e⟩
    let g := fun i => if f i = k then f (k+1) else f i
    have b (i : Nat) (l : i ≤ k) : g i < k := by
      have := ne i l
      have := bd i (by omega)
      have := bd (k+1) (by omega)
      unfold g; split <;> omega
    obtain ⟨i,j,l,h,e⟩ := ih g b
    have := ne i (by omega)
    have := ne j h
    refine ⟨i,j,l,by omega,?_⟩
    unfold g at e
    split at e <;> split at e <;> omega

theorem repeat_walk (a : Autom q m) (i j : Nat) (h : walk a i = walk a j) (k : Nat) :
    walk a (i+k) = walk a (j+k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc,← Nat.add_assoc,walk,walk,ih]

def Loop (q d : Nat) (w : Nat → Fin m) :=
  ∃ r, r ≤ q ∧ ∀ k, q+1+k < d → w (q+1+k) = w (r+k)

theorem forced (a : Autom q m) (d : Nat) : Loop q d (report a) := by
  obtain ⟨i,j,l,b,e⟩ := collision (q+1) (fun i => (walk a i).val)
    (fun i _ => (walk a i).isLt)
  have h : walk a (q+1) = walk a (i+(q+1-j)) := by
    have h' := repeat_walk a j i (Fin.ext e.symm) (q+1-j)
    rw [show j+(q+1-j) = q+1 by omega] at h'
    exact h'
  exact ⟨_,by omega,fun k _ => congrArg a.2.1 (repeat_walk a _ _ h k)⟩

def fromLoop (w : Nat → Fin m) (r : Fin (q+1)) : Autom q m :=
  (0,fun i => w i.val,fun i => if h : i.val < q then ⟨i.val+1,by omega⟩ else r)

theorem straight (w : Nat → Fin m) (r : Fin (q+1)) (k : Nat) (l : k ≤ q) :
    (walk (fromLoop w r) k).val = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (by omega)
    rw [walk]
    simp [fromLoop] at h ⊢
    simp [h,show k < q by omega]

theorem possible (w : Nat → Fin m) (h : Loop q d w) :
    ∃ a : Autom q m, ∀ k, k < d → report a k = w k := by
  obtain ⟨r,l,loop⟩ := h
  let z : Fin (q+1) := ⟨r,by omega⟩
  let a := fromLoop w z
  have reset : walk a (q+1) = walk a r := by
    have u : walk a r = z := Fin.ext (straight w z r l)
    have b : (walk a q).val = q := straight w z q (by omega)
    rw [u,walk]
    change (if h : (walk a q).val < q then (⟨_,_⟩ : Fin (q+1)) else z) = z
    rw [dif_neg (by omega)]
  refine ⟨a,?_⟩
  intro k l'
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases early : k ≤ q
    · exact congrArg w (straight w z k early)
    let j := k-(q+1)
    have b : q+1+j = k := by omega
    have p := repeat_walk a _ _ reset j
    have c := loop j (by omega)
    rw [b] at p c
    rw [c,← ih (r+j) (by omega) (by omega),report,report,p]

theorem loop_criterion {n : Nat} (q m d : Nat) (R : Word n → Word n → Prop) :
    Code q m d R ↔ ∃ f : Word n → Nat → Fin m,
      (∀ x, Loop q d (f x)) ∧ (∀ x y, (∀ i, i < d → f x i = f y i) → R x y) := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨fun x => report (e x),fun x => forced (e x) d,h⟩
  · rintro ⟨f,loops,h⟩
    let e := fun x => Classical.choose (possible (f x) (loops x))
    have a (x) (i : Nat) (l : i < d) : report (e x) i = f x i :=
      Classical.choose_spec (possible (f x) (loops x)) i l
    refine ⟨e,fun x y same => h x y (fun i l => ?_)⟩
    rw [← a x i l,← a y i l,same i l]
end Deadline
#print axioms Deadline.loop_criterion

namespace Deadline
variable {n q m d : Nat}

-- The schedule of states is independent of the writes, as for a pure turn counter.
def Rigid (M : Machine m) :=
  ∀ s t f g, state M f s t = state M g s t

theorem rigid_limit (M : Machine m) (fit : Fits M (fun _ => q+1)) (same : Rigid M)
    (R : Word n → Word n → Prop) (service : Delivers M d R) :
    ∃ code : Word n → Fin (q+1) → Fin m, ∀ x y, code x = code y → R x y := by
  classical
  obtain ⟨code,h⟩ := words (tab (n:=q+1) (fin m)) n _ (hide n)
    (fun t w i => M.out (fill w) t i.val)
  let P : Large := ⟨_,h⟩
  have sub (t : Nat) (ht : P.set t) : n < t ∧ pos t = n+1 := ht.1
  have fair : Fair (order P) := by
    apply fairOrder
    intro N
    obtain ⟨u,l,p⟩ := P.big N
    refine ⟨u+1,by omega,fun b => ?_⟩
    have z : pos u = n+1 := (sub u p).2
    have z' : pos (u+1) = n+1 := (sub _ b).2
    simp [pos,z] at z'
  refine ⟨code,fun x y eq => ?_⟩
  have a := service (order P) fair (fill x) (fill y)
  rw [back,back] at a
  apply a
  intro t ht _
  have ht' : P.set t := by simpa [order] using ht
  obtain ⟨l,z⟩ := sub t ht'
  rw [message,message,fixed_view x l z,fixed_view y l z,same _ _ (fill x) (fill y)]
  let j : Fin (q+1) := ⟨_,fit (fill y) (order P) t⟩
  have hx := congrFun (congrFun ht'.2 x) j
  have hy := congrFun (congrFun ht'.2 y) j
  exact Prod.ext (hx.trans ((congrFun eq j).trans hy.symm)) rfl

end Deadline
#print axioms Deadline.rigid_limit
