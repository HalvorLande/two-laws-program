{-# OPTIONS --safe --without-K #-}

-- The verifier sees named fields only. Which *equations* can pin
-- an answer, allowing an arbitrary expression on each side?
module Wall1.PositiveFields where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥; ⊥-elim; _⊎_; inl; inr; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; sym; trans; cong)
open import Wall1.UnitFactors
open import Wall1.DirectedEvidence using (Dec)
import Wall1.ReverseOrder as O

data Side (I : Set) : Set where
  point answer : Side I
  get : I → Side I
  node : Side I → Side I → Side I

private
  variable
    t a b : Live
    x y : Form
    i j k m n : Nat
    I : Set

run : (I → Form) → Form → Side I → Form
run C r point = pt
run C r answer = r
run C r (get i) = C i
run C r (node a b) = combine (run C r a) (run C r b)

-- Counting occurrences of the remaining free variable ignores beta
-- contractions. A used answer contributes at least its own weight.
leaves : Live → Nat
leaves eye = 1
leaves (pad a) = leaves a
leaves (fork a b) = leaves a + leaves b

mass : Form → Nat
mass pt = 0
mass (up a) = leaves a

positive : ∀ t → 1 ≤ leaves t
positive eye = s≤s z≤n
positive (pad t) = positive t
positive (fork a b) = ≤-trans (positive b) (O.pad _ _)

private
  zero-r : ∀ i → i + 0 ≡ i
  zero-r zero = refl
  zero-r (suc i) = cong suc (zero-r i)

  suc-r : ∀ i j → i + suc j ≡ suc (i + j)
  suc-r zero j = refl
  suc-r (suc i) j = cong suc (suc-r i j)

  swap : ∀ i j → i + j ≡ j + i
  swap zero j = sym (zero-r j)
  swap (suc i) j = trans (cong suc (swap i j)) (sym (suc-r j i))

  group : ∀ a b c → (a + b) + c ≡ a + (b + c)
  group zero b c = refl
  group (suc a) b c = cong suc (group a b c)

  extra : ∀ a b → a ≤ a + b
  extra zero b = z≤n
  extra (suc a) b = s≤s (extra a b)

  plus : i ≤ j → m ≤ n → i + m ≤ j + n
  plus {j = j} {m} p q = ≤-trans (O.left p m) (raise j q)
    where
    raise : ∀ k → m ≤ n → k + m ≤ k + n
    raise zero r = r
    raise (suc k) r = s≤s (raise k r)

  add : ∀ a b → mass (combine a b) ≡ mass a + mass b
  add a pt = sym (zero-r _)
  add pt (up _) = refl
  add (up _) (up _) = refl

  zero-if : ∀ i x → mass x + i ≤ i → x ≡ pt
  zero-if i pt _ = refl
  zero-if i (up a) h = ⊥-elim (O.absurd (≤-trans (O.left (positive a) i) h))

module Menu {I : Set} (C : I → Form) (H : Live) where
  record Strict : Set where
    constructor check
    field
      lhs rhs : Side I
      holds : run C (up H) lhs ≡ run C (up H) rhs
      fails : ¬ (run C pt lhs ≡ run C pt rhs)

  -- A normalized construction of a live tree. No field has been
  -- opened. Fields that compute to the point can be eliminated.
  data Build : Live → Set where
    supply : Build H
    copy : ∀ i → C i ≡ up t → Build t
    wrap : Build a → Build (pad a)
    fork′ : Build a → Build b → Build (fork a b)

  Uses : Build t → Set
  Uses supply = ⊤
  Uses (copy _ _) = ⊥
  Uses (wrap b) = Uses b
  Uses (fork′ a b) = Uses a ⊎ Uses b

  used : (p : Build t) → Dec (Uses p)
  used supply = inl tt
  used (copy _ _) = inr (λ ())
  used (wrap p) = used p
  used (fork′ a b) with used a | used b
  ... | inl u | _ = inl (inl u)
  ... | _ | inl v = inl (inr v)
  ... | inr no | inr no′ = inr (λ { (inl u) → no u ; (inr v) → no′ v })

  drop : Build t → Form
  drop supply = pt
  drop (copy {t} _ _) = up t
  drop (wrap b) = combine pt (drop b)
  drop (fork′ a b) = combine (drop a) (drop b)

  same : (p : Build t) → ¬ Uses p → drop p ≡ up t
  same supply no = ⊥-elim (no tt)
  same (copy _ _) _ = refl
  same (wrap b) no rewrite same b no = refl
  same (fork′ a b) no rewrite same a (λ u → no (inl u)) | same b (λ u → no (inr u)) = refl

  bound : (p : Build t) → mass (drop p) ≤ leaves t
  bound supply = z≤n
  bound (copy _ _) = ≤-refl
  bound (wrap b) rewrite add pt (drop b) = bound b
  bound (fork′ a b) rewrite add (drop a) (drop b) = plus (bound a) (bound b)

  charge : (p : Build t) → Uses p → mass (drop p) + leaves H ≤ leaves t
  charge supply _ = ≤-refl
  charge (wrap b) u rewrite add pt (drop b) = charge b u
  charge (fork′ a b) (inl u) rewrite add (drop a) (drop b)
    | group (mass (drop a)) (mass (drop b)) (leaves H)
    | swap (mass (drop b)) (leaves H)
    | sym (group (mass (drop a)) (leaves H) (mass (drop b))) = plus (charge a u) (bound b)
  charge (fork′ a b) (inr u) rewrite add (drop a) (drop b)
    | group (mass (drop a)) (mass (drop b)) (leaves H) = plus (bound a) (charge b u)

  changes : (p : Build t) → Uses p → ¬ (drop p ≡ up t)
  changes {t} p u e = O.absurd (≤-trans (O.left (positive H) (leaves t)) q)
    where
    q : leaves H + leaves t ≤ leaves t
    q = rewrite′ (charge p u) e
      where
      rewrite′ : ∀ {x} → mass x + leaves H ≤ leaves t → x ≡ up t → leaves H + leaves t ≤ leaves t
      rewrite′ r refl rewrite swap (leaves H) (leaves t) = r

  Direct : Set
  Direct = Σ (Build H) λ p → ¬ Uses p

  Encoded : Form → Set
  Encoded pt = ⊥
  Encoded (up a) = Σ (Build a) Uses

  Criterion : Set
  Criterion = Direct ⊎ (Σ I λ i → Encoded (C i))

  code : Build t → Side I
  code supply = answer
  code (copy i _) = get i
  code (wrap b) = node point (code b)
  code (fork′ a b) = node (code a) (code b)

  full : (p : Build t) → run C (up H) (code p) ≡ up t
  full supply = refl
  full (copy i e) = e
  full (wrap b) rewrite full b = refl
  full (fork′ a b) rewrite full a | full b = refl

  empty : (p : Build t) → run C pt (code p) ≡ drop p
  empty supply = refl
  empty (copy i e) = e
  empty (wrap b) rewrite empty b = refl
  empty (fork′ a b) rewrite empty a | empty b = refl

  sufficient : Criterion → Strict
  sufficient (inl (p , no)) = check (code p) answer (full p)
    (λ e → clash (trans (sym (same p no)) (trans (sym (empty p)) e)))
    where
    clash : ¬ (up H ≡ pt)
    clash ()
  sufficient (inr (i , d)) with C i in e
  ... | up t = check (code (fst d)) (get i) (trans (full (fst d)) (sym e))
    (λ k → changes (fst d) (snd d) (trans (sym (empty (fst d))) (trans k e)))

  -- Normalize only the public syntax, before looking inside a field.
  Tree : Form → Set
  Tree pt = ⊤
  Tree (up t) = Build t

  erase : ∀ x → Tree x → Form
  erase pt _ = pt
  erase (up t) p = drop p

  private
    quote-field : ∀ i x → C i ≡ x → Tree x
    quote-field i pt _ = tt
    quote-field i (up t) e = copy i e

    merge : ∀ x y → Tree x → Tree y → Tree (combine x y)
    merge x pt a _ = a
    merge pt (up _) _ b = wrap b
    merge (up _) (up _) a b = fork′ a b

    erase-merge : ∀ x y (a : Tree x) (b : Tree y) →
      erase (combine x y) (merge x y a b) ≡ combine (erase x a) (erase y b)
    erase-merge x pt a _ = refl
    erase-merge pt (up _) _ b = refl
    erase-merge (up _) (up _) a b = refl

    field-erase : ∀ i x (e : C i ≡ x) → erase x (quote-field i x e) ≡ C i
    field-erase i pt e = sym e
    field-erase i (up _) e = sym e

  parse : (e : Side I) → Tree (run C (up H) e)
  parse point = tt
  parse answer = supply
  parse (get i) = quote-field i _ refl
  parse (node a b) = merge _ _ (parse a) (parse b)

  parsed : ∀ e → erase (run C (up H) e) (parse e) ≡ run C pt e
  parsed point = refl
  parsed answer = refl
  parsed (get i) = field-erase i _ refl
  parsed (node a b) rewrite erase-merge (run C (up H) a) (run C (up H) b) (parse a) (parse b)
                           | parsed a | parsed b = refl

  private
    alternative : (p : Build H) → (pt ≡ drop p) ⊎ Criterion
    alternative p with used p
    ... | inl u = inl (sym (zero-if (leaves H) (drop p) (charge p u)))
    ... | inr n = inr (inl (p , n))

    named : ∀ i → C i ≡ up t → (p : Build t) → (up t ≡ drop p) ⊎ Criterion
    named i e p with used p
    ... | inl u = inr (inr (i , back e (p , u)))
      where
      back : ∀ {x y} → x ≡ y → Encoded y → Encoded x
      back refl h = h
    ... | inr n = inl (sym (same p n))

    flip : (x ≡ y) ⊎ Criterion → (y ≡ x) ⊎ Criterion
    flip (inl e) = inl (sym e)
    flip (inr c) = inr c

    differing : (p q : Build t) → (drop p ≡ drop q) ⊎ Criterion
    differing supply q = alternative q
    differing p supply = flip (alternative p)
    differing (copy i e) q = named i e q
    differing p (copy i e) = flip (named i e p)
    differing (wrap a) (wrap b) with differing a b
    ... | inl e = inl (cong (combine pt) e)
    ... | inr c = inr c
    differing (fork′ a b) (fork′ c d) with differing a c | differing b d
    ... | inl l | inl r = inl (trans (cong (λ x → combine x (drop b)) l)
                                     (cong (combine (drop c)) r))
    ... | inr h | _ = inr h
    ... | _ | inr h = inr h

    compare′ : ∀ {x y} (p : Tree x) (q : Tree y) → x ≡ y →
               (erase x p ≡ erase y q) ⊎ Criterion
    compare′ {pt} p q refl = inl refl
    compare′ {up _} p q refl = differing p q

  necessary : Strict → Criterion
  necessary (check a b e no) with compare′ {run C (up H) a} {run C (up H) b} (parse a) (parse b) e
  ... | inl p = ⊥-elim (no (trans (sym (parsed a)) (trans p (parsed b))))
  ... | inr c = c
