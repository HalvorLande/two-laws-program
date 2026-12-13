{-# OPTIONS --safe --without-K #-}

module Wall1.ImageFamily where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (⊥; sym; trans; cong)
open import Wall1.PointSyntax
open import Wall1.ImageUnit
open import Wall1.SuffixSyntax
  using (Motive; More; here; old; wk; eval; _[_]; drop; lift; image;
         module Family; Expr; Check; arg; input; conv; _≃_; rid; sub)

private
  variable X Y K : Set

  absurd : ∀ {A : Set} → ⊥ → A
  absurd ()

-- Unary reindexing under a fresh formal input, before object Functions.
-- C F G = F after G. The context is allowed to contain other Unit names.
ins : Motive X → More X → Motive X
ins = Family.insert pt

C : Motive X → Motive X → Motive X
C F G = plug (ins G) F

I : Motive X
I = v here

un : ∀ (F : Motive X) → C F I ≈ F
un F = chain (respect keep F) (unit-law F)
  where
  keep : ∀ x → ins I x ≈ v x
  keep here = same
  keep (old _) = same

change-input : ∀ (F : Motive X) {G G′} → G ≈ G′ → C F G ≈ C F G′
change-input F p = respect (λ { here → p ; (old _) → same }) F

constant : ∀ (F : Motive X) → C F pt ≈ wk (F [ pt ])
constant F = flip (chain (as-eq (compose (eval pt) (λ x → v (old x)) F))
  (respect (λ { here → same ; (old _) → same }) F))

shift : (p : X → Tm K) → Motive X → Motive K
shift p = plug (lift p)

private
  wk-shift : ∀ (p : X → Tm K) t → shift p (wk t) ≡ wk (plug p t)
  wk-shift p (v x) = refl
  wk-shift p pt = refl
  wk-shift p (rec a z) rewrite wk-shift p a | wk-shift p z = refl

  constant-under : (F : Motive X) (a : Tm X) → C (wk a) F ≈ wk a
  constant-under F (v x) = same
  constant-under F pt = same
  constant-under F (rec b z) = both (constant-under F b) (constant-under F z)

distribute : ∀ (p : X → Tm K) (F G : Motive X) →
             shift p (C F G) ≈ C (shift p F) (shift p G)
distribute p (v here) G = same
distribute p (v (old x)) G = flip (constant-under (shift p G) (p x))
distribute p pt G = same
distribute p (rec a z) G = both (distribute p a G) (distribute p z G)

after-base : (p : X → Tm K) (σ : X → Tm X) → (∀ x → plug p (σ x) ≈ p x) →
             (F : Motive X) → shift p (shift σ F) ≈ shift p F
after-base p σ ok (v here) = same
after-base p σ ok (v (old x)) = chain (as-eq (wk-shift p (σ x)))
  (along (λ y → v (old y)) (ok x))
after-base p σ ok pt = same
after-base p σ ok (rec a z) = both (after-base p σ ok a) (after-base p σ ok z)

-- Pointed idempotent unary substitutions admit no third case.
data Form (F : Motive X) : Set where
  generic : F ≈ I → Form F
  frozen : F ≈ pt → Form F

module Live (F : Motive X) (ne : F ≈ pt → ⊥) where
  reflect : ∀ t → C t F ≈ pt → t ≈ pt
  reflect (v here) h = absurd (ne h)
  reflect (v (old x)) h = h
  reflect pt _ = same
  reflect (rec a b) h with vanish (C a F) (C b F) h
  ... | l , r = chain (both (reflect a l) (reflect b r)) (beta pt)

  -- Simultaneous fixedness under F and collapse when the formal
  -- argument is the constructor force F to be the argument itself.
  trace : ∀ t → C t F ≈ t → (t ≈ pt → ⊥) → t [ pt ] ≈ pt → F ≈ I
  trace (v here) p _ _ = p
  trace (v (old x)) _ _ q = absurd (Probe.distinct x q)
  trace pt _ h _ = absurd (h same)
  trace (rec a b) p h q with vanish (a [ pt ]) (b [ pt ]) q | at-point b
  ... | (z , _) | yes e = trace a reduced nonzero z
    where
    eq = chain (both same e) (beta a)
    reduced = chain (flip (along (ins F) eq)) (chain p eq)
    nonzero = λ e′ → h (chain eq e′)
  ... | (_ , z) | no k = trace b (snd (peel (λ e → k (reflect b e)) k p)) k z

classify : ∀ (F : Motive X) → C F F ≈ F → F [ pt ] ≈ pt → Form F
classify F h p with at-point F
... | yes z = frozen z
... | no ne = generic (Live.trace F ne F h ne p)

open import Wall1.ImageIdle using (act; module Idle)

-- A public tuple (X, P, b), with X ordinary Unit parameters, a unary
-- family P, and b : P(*). The list for the endomorphism is σ on X,
-- P(z) ↦ P(F(z)), b ↦ e. The second pass acts on the free X in F too.
module Varying {X K : Set} (σ : X → Tm X) (s : Split σ K)
               (F : Motive X) (e : Expr X ⊤)
               (typed : Check (λ _ → pt) e (F [ pt ]))
               (twice : C F (shift σ F) ≈ F) (idem : act F σ e e ≃ e) where
  open Split s
  absorb : ∀ x → plug p (σ x) ≈ p x
  absorb x = chain (along p (flip (pj x))) (chain (as-eq (compose j p (p x)))
    (chain (respect jp (p x)) (unit-law (p x))))

  module Silent = Idle F σ e typed idem p absorb

  G = shift p F
  pointed : G [ pt ] ≈ pt
  pointed = chain (as-eq (image p F pt)) Silent.index

  frozen-index : shift p (wk (F [ pt ])) ≈ pt
  frozen-index = chain (as-eq (wk-shift p (F [ pt ])))
    (along (λ y → v (old y)) Silent.index)

  stable-family : C G G ≈ G
  stable-family = chain (flip (change-input G (after-base p σ absorb F)))
    (chain (flip (distribute p F (shift σ F))) (along (lift p) twice))

  form : Form G
  form = classify G stable-family pointed

  -- In the image use L = I for a unary family, or L = pt for the
  -- constant family on a single type A. The latter's sole head is
  -- written P(*) in the index calculus. Its return to X is P(F(*)).
  record Maps (L : Motive K) : Set where
    field
      send-seed : Check (λ _ → pt) (arg tt) (L [ pt ])
      return-seed : Check (λ _ → pt) e (F [ pt ])
      forward : C F (shift j L) ≈ F
      reverse : C L G ≈ L
      old-seed : act F j e (arg tt) ≃ e
      new-seed : act L p (arg tt) e ≃ arg tt

  private
    back : ∀ A → shift j (shift p A) ≈ shift σ A
    back (v here) = same
    back (v (old x)) = chain (as-eq (wk-shift j (p x)))
      (along (λ y → v (old y)) (pj x))
    back pt = same
    back (rec a b) = both (back a) (back b)

    maps : ∀ L → G ≈ L → L [ pt ] ≈ pt → C L G ≈ L → Maps L
    Maps.send-seed (maps L eq good r) = conv (input tt) (flip good)
    Maps.return-seed (maps L eq good r) = typed
    Maps.forward (maps L eq good r) = chain
      (change-input F (chain (along (lift j) (flip eq)) (back F))) twice
    Maps.reverse (maps L eq good r) = r
    Maps.old-seed (maps L eq good r) = rid
    Maps.new-seed (maps L eq good r) = Silent.any L (arg tt)

  data Image : Set where
    family : G ≈ I → Maps I → Image
    type : G ≈ pt → Maps pt → F ≈ wk (F [ pt ]) → Image

  result : Image
  result with form
  ... | generic h = family h (maps I h same h)
  ... | frozen h = type h m (chain (flip (Maps.forward m)) (constant F))
    where m = maps pt h same same

-- The alternative head is constant Unit. Here the image of b is any
-- Unit expression w fixed by σ. No family or seed slot has to survive.
module Forget {X K : Set} (σ : X → Tm X) (s : Split σ K)
              (w : Tm X) (idem : plug σ w ≈ w) where
  open Split s
  seed = plug p w
  recover : plug j seed ≈ w
  recover = chain (as-eq (compose p j w)) (chain (respect pj w) idem)

open import Wall1.SuffixSyntax using (call; inside; via; rev)

identity : Split {X} v X
Split.p identity = v
Split.j identity = v
Split.pj identity _ = same
Split.jp identity _ = same

shift-id : (F : Motive X) → shift v F ≈ F
shift-id F = chain (respect (λ { here → same ; (old _) → same }) F) (unit-law F)

sub-id : (e : Expr X ⊤) → sub v arg e ≃ e
sub-id (arg _) = rid
sub-id (call A e t) = inside (shift-id A) (sub-id e) (unit-law t)

module Fixed (F : Motive X) (e : Expr X ⊤)
             (typed : Check (λ _ → pt) e (F [ pt ]))
             (twice : C F (shift v F) ≈ F) (idem : act F v e e ≃ e) where
  module V = Varying v identity F e typed twice idem
  seed : e ≃ arg tt
  seed = via (rev (sub-id e)) V.Silent.payload

  exact : Form F
  exact with V.form
  ... | generic h = generic (chain (flip (shift-id F)) h)
  ... | frozen h = frozen (chain (flip (shift-id F)) h)

  -- A fresh result index is observable at P(z). Preserving it
  -- eliminates the frozen case, even if all closed tests agree.
  rigid-live : (C F I ≈ pt → ⊥) → F ≈ I
  rigid-live h with exact
  ... | generic ok = ok
  ... | frozen eq = absurd (h (along (ins I) eq))

-- Ω has no prior Unit names. These clauses include all idempotent
-- replacements in the indicated two-head grammar. Each representative
-- has the required typing and second-pass equations by computation.
module Omega where
  data End : Set where
    unit : (w : Tm ⊥) → plug v w ≈ w → End
    family-head : (F : Motive ⊥) (e : Expr ⊥ ⊤) → Check (λ _ → pt) e (F [ pt ]) →
             C F (shift v F) ≈ F → act F v e e ≃ e → End

  erase freeze retain : End
  erase = unit pt same
  freeze = family-head pt (arg tt) (input tt) same rid
  retain = family-head I (arg tt) (input tt) same rid

  data Kind : End → Set where
    empty : ∀ {w a} → w ≈ pt → Kind (unit w a)
    constant-type : ∀ {F e a b c} → F ≈ pt → e ≃ arg tt → Kind (family-head F e a b c)
    whole : ∀ {F e a b c} → F ≈ I → e ≃ arg tt → Kind (family-head F e a b c)

  exhaustive : ∀ n → Kind n
  exhaustive (unit w a) = empty (Probe.closed w)
  exhaustive (family-head F e a b c) with Fixed.exact F e a b c
  ... | generic h = whole h (Fixed.seed F e a b c)
  ... | frozen h = constant-type h (Fixed.seed F e a b c)

  separate : {F : Motive ⊥} → F ≈ pt → F ≈ I → ⊥
  separate h i = Probe.distinct here (chain (flip i) h)

-- Exact equality of the actual generic raw packet also recovers its
-- parameters, independently of the direct calculus above.
open import Agda.Builtin.Nat using (Nat)
open import LawV2.GenericSubstitutionNaturality using (KTm; k-app; k-unit; Sub; subst; reindex-discharge; Discharge; EqContract)
open import Agda.Builtin.List using ([]; _∷_)
import Wall1.SealedSubstitution as S

module Packet (head : Nat) where
  open S.UnitRule head using (linked)
  recover : {P b Q c : KTm X} → linked P b ≡ linked Q c →
            Σ (P ≡ Q) (λ _ → b ≡ c)
  recover e = cong family-of e , cong seed-of e
    where
    family-of : Discharge _ → KTm _
    family-of d with Discharge.contracts d
    ... | [] = k-unit
    ... | c ∷ _ with EqContract.ty c
    ...   | k-app P _ = P
    ...   | _ = k-unit
    seed-of : Discharge _ → KTm _
    seed-of d with Discharge.contracts d
    ... | [] = k-unit
    ... | c ∷ _ = EqContract.rhs c

  under : (s t : Sub X Y) (P b : KTm X) →
          reindex-discharge s (linked P b) ≡ reindex-discharge t (linked P b) →
          Σ (subst s P ≡ subst t P) (λ _ → subst s b ≡ subst t b)
  under s t P b h = recover h
