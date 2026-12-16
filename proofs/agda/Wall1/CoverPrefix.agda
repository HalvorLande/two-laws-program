{-# OPTIONS --safe --without-K #-}

-- A binary replacement over the original prefix cannot retain both
-- arguments. We count literal occurrences in the stock-normal public
-- body, including occurrences under the lambdas inserted at motives.
module Wall1.CoverPrefix where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.ReflectBackend as B
import Wall1.ReflectFixed as F
import Wall1.ReflectReduction as D
import Wall1.SpecializeDiamond as S
open S using (_≈_; via; same; back)
open B using (Has; Lookup; _×_)

private variable
  V : Set
  p : V
  α ω : V → Nat
  L : Lookup V
  t T : KTm V
  n : Nat

count : (V → Nat) → KTm V → Nat
count ω (k-var x) = ω x
count ω (k-app f a) = count ω f + count ω a
count ω (k-lam A b) = count ω A + count (F.extend ω) b
count ω (k-pi A b) = count ω A + count (F.extend ω) b
count ω (k-sigma A b) = count ω A + count (F.extend ω) b
count ω (k-pair A a b) = count ω A + count ω a + count ω b
count ω (k-fst t) = count ω t
count ω (k-snd t) = count ω t
count ω _ = 0

-- The prefix may have any number of payloads at P(*) and extra
-- variables of Unit type. Each payload has weight one, all else zero.
data Entry {V : Set} (p : V) : V → Nat → Nat → KTm V → Set where
  predicate : ∀ {A} → B.family ≈ A → Entry p p 1 0 A
  index : ∀ {x A} → k-unit-ty ≈ A → Entry p x 0 0 A
  datum : ∀ {x A} → k-app (k-var p) k-unit ≈ A → Entry p x 0 1 A

Valid : V → (V → Nat) → (V → Nat) → Lookup V → Set
Valid p α ω L = ∀ {x A} → L x A → Entry p x (α x) (ω x) A

private
  up : ∀ {x i j A B} → Entry p x i j A → C.up A ≈ B →
       Entry (free p) (free x) i j B
  up (predicate q) h = predicate (via (S.respect (S.ren free) q) h)
  up (index q) h = index (via (S.respect (S.ren free) q) h)
  up (datum q) h = datum (via (S.respect (S.ren free) q) h)

  under : Valid p α ω L →
    Valid (free p) (F.extend α) (F.extend ω) (B.add L k-unit-ty)
  under h {bound} q = index q
  under h {free _} (_ , v , q) = up (h v) q

  -- Expose the only possible spines of a public term in this prefix.
  -- The arity indices rule out any further applications.
  data Form {V : Set} (p : V) (α : V → Nat) : Nat → KTm V → Set where
    code : ∀ {i} → Form p α 0 (k-sort i)
    unit : Form p α 0 k-unit-ty
    star : Form p α 0 k-unit
    atom : ∀ {x} → α x ≡ 0 → Form p α 0 (k-var x)
    head : Form p α 1 (k-var p)
    call : ∀ {a} → Form p α 0 a → Form p α 0 (k-app (k-var p) a)
    begin : ∀ {A} → Form (free p) (F.extend α) 0 A →
      Form p α 2 (k-app (k-global 0) (k-lam k-unit-ty A))
    middle : ∀ {A b} → Form (free p) (F.extend α) 0 A → Form p α 0 b →
      Form p α 1 (k-app (k-app (k-global 0) (k-lam k-unit-ty A)) b)
    finish : ∀ {A b u} → Form (free p) (F.extend α) 0 A →
      Form p α 0 b → Form p α 0 u → Form p α 0 (K.use (k-lam k-unit-ty A) b u)

  variable-form : ∀ {x A i j} → i ≡ α x → Entry p x i j A → Form p α i (k-var x)
  variable-form e (predicate _) = head
  variable-form e (index _) = atom (sym e)
  variable-form e (datum _) = atom (sym e)

  feed : ∀ {f a} → Form p α (suc n) f → Form p α 0 a → Form p α n (k-app f a)
  feed head a = call a
  feed (begin A) a = middle A a
  feed (middle A b) a = finish A b a

  view : Valid p α ω L → F.Public α n t → Has L t T → Form p α n t
  view w F.level _ = code
  view w F.unit _ = unit
  view w F.star _ = star
  view w (F.name x) (B.ref v _) = variable-form refl (w v)
  view w (F.name x) (B.other ())
  view w (F.motive m) (B.app _ (B.fn a _) _) = begin (view (under w) m a)
  view w (F.motive m) (B.app _ (B.other ()) _)
  view w (F.motive m) (B.other ())
  view w (F.feed f a) (B.app h g _) = feed (view w f h) (view w a g)
  view w (F.feed f a) (B.other ())

  -- Only Unit and P[u] can classify a small motive body. Their
  -- distinction persists when the bound Unit argument is supplied.
  data Code {V : Set} (p : V) : Nat → KTm V → Set where
    universe : ∀ {i} → Code p (suc i) (k-sort i)
    owner : Code p 0 k-unit-ty
    applied : ∀ {u} → Code p 0 (k-app (k-var p) u)

  data Tag {V : Set} (p : V) (ω : V → Nat) (e T : KTm V) : Set where
    type : ∀ {i} → Code p i e → count ω e ≡ 0 → k-sort i ≈ T → Tag p ω e T
    at-unit : count ω e ≡ 0 → k-unit-ty ≈ T → Tag p ω e T
    at-data : ∀ {u} → count ω e ≡ 1 → k-app (k-var p) u ≈ T → Tag p ω e T

  stable : ∀ {a u : KTm V} → k-app (k-var p) a S.↠ u →
           Σ _ (λ b → u ≡ k-app (k-var p) b)
  stable S.stop = _ , refl
  stable (S.step (S.app S.var _) r) = stable r

  impossible : ∀ {A : Set} → K.Empty → A
  impossible ()

  sort≠app : ∀ {i u} → k-app (k-var p) u ≈ k-sort i → K.Empty
  sort≠app (S.meet _ l r) with stable l
  ... | _ , refl = aux r
    where
    aux : ∀ {i u} {p : V} → k-sort i S.↠ k-app (k-var p) u → K.Empty
    aux (S.step S.sort r) = aux r

  unit≠app : ∀ {u} → k-app (k-var p) u ≈ k-unit-ty → K.Empty
  unit≠app (S.meet _ l r) with stable l
  ... | _ , refl = aux r
    where
    aux : ∀ {u} {p : V} → k-unit-ty S.↠ k-app (k-var p) u → K.Empty
    aux (S.step S.unitTy r) = aux r

  small : Tag p ω t (k-sort 0) → Code p 0 t × (count ω t ≡ 0)
  small (type c n q) with S.unique (λ ()) (λ ()) q
  ... | refl = c , n
  small (at-unit _ q) with S.unique (λ ()) (λ ()) q
  ... | ()
  small (at-data _ q) = impossible (sort≠app q)

  none : Tag p ω t k-unit-ty → count ω t ≡ 0
  none (type _ _ q) with S.unique (λ ()) (λ ()) q
  ... | ()
  none (at-unit n _) = n
  none (at-data _ q) = impossible (unit≠app q)

  once : ∀ {u} → Tag p ω t (k-app (k-var p) u) → count ω t ≡ 1
  once (type _ _ q) = impossible (sort≠app (back q))
  once (at-unit _ q) = impossible (unit≠app (back q))
  once (at-data n _) = n

  single : ∀ {x i j A} → i ≡ 0 → j ≡ ω x → Entry p x i j A → A ≈ T →
           Tag p ω (k-var x) T
  single () _ (predicate _) _
  single _ e (index q) h = at-unit (sym e) (via q h)
  single _ e (datum q) h = at-data (sym e) (via q h)

  family : ∀ {x i j A} → i ≡ 1 → j ≡ ω x → Entry p x i j A →
           (ω x ≡ 0) × (B.family ≈ A)
  family _ e (predicate q) = sym e , q
  family () _ (index _)
  family () _ (datum _)

  close : ∀ {A b u} → Code (free p) 0 A → count (F.extend ω) A ≡ 0 →
          Tag p ω b (C.cut k-unit A) → count ω u ≡ 0 → C.cut u A ≈ T →
          Tag p ω (K.use (k-lam k-unit-ty A) b u) T
  close owner _ m j h = at-unit (cong₂ _+_ (none m) j) h
  close applied i m j h = at-data (cong₂ _+_ (cong₂ _+_ i (once m)) j) h

  classify : Valid p α ω L → α p ≡ 1 → Form p α 0 t → Has L t T → Tag p ω t T
  classify w o code (B.sort-of e) = type universe refl e
  classify w o code (B.other ())
  classify w o unit (B.owner-of e) = type owner refl e
  classify w o unit (B.other ())
  classify w o star (B.point-of e) = at-unit refl e
  classify w o star (B.other ())
  classify w o (atom z) (B.ref v e) = single z refl (w v) e
  classify w o (atom z) (B.other ())
  classify {ω = ω} w o (call {a} x) (B.app (B.ref v r) h q)
    with family {ω = ω} o refl (w v)
  ... | j , a-type with B.result {x = a} (via a-type r) q
  ...   | u , t-type = type applied
    (cong₂ _+_ j (none (classify w o x (B.change h u)))) t-type
  classify w o (call x) (B.app (B.other ()) _ _)
  classify w o (call x) (B.other ())
  classify w o (finish m b u) h with B.use-inv h
  ... | f , g , a , q with small (classify (under w) o m f)
  ...   | c , i = close c i (classify w o b g) (none (classify w o u a)) q

-- The classification counts the entire term. In particular the
-- scrutinee of E cannot contain a payload, nor can the motive.
one-datum : ∀ {u} → Valid p α ω L → α p ≡ 1 → F.Public α 0 t →
            Has L t (k-app (k-var p) u) → count ω t ≡ 1
one-datum w o a h = once (classify w o (view w a h) h)

no-datum : Valid p α ω L → α p ≡ 1 → F.Public α 0 t →
           Has L t k-unit-ty → count ω t ≡ 0
no-datum w o a h = none (classify w o (view w a h) h)

no-datum-in-code : ∀ {i} → Valid p α ω L → α p ≡ 1 → F.Public α 0 t →
                   Has L t (k-sort i) → count ω t ≡ 0
no-datum-in-code w o a h with classify w o (view w a h) h
... | type _ j _ = j
... | at-unit _ q with S.unique (λ ()) (λ ()) q
...   | ()
no-datum-in-code w o a h | at-data _ q = impossible (sort≠app q)

-- Literal target P, v, w with two formal inputs x and y, all
-- independently named. There are no selectors or readout operations.
data Name : Set where P v w x y : Name

ar : Name → Nat
ar P = 1
ar _ = 0

weight : Name → Nat
weight P = 0
weight _ = 1

A : KTm Name
A = k-app (k-var P) k-unit

decl : Name → KTm Name
decl P = B.family
decl _ = A

prefix : Lookup Name
prefix i T = decl i ≈ T

valid : Valid P ar weight prefix
valid {P} = predicate
valid {v} = datum
valid {w} = datum
valid {x} = datum
valid {y} = datum

exactly-one : ∀ {e} → F.Public ar 0 e → D.Strict prefix e A → count weight e ≡ 1
exactly-one h b = one-datum valid refl h (D.embed b)

no-two : ∀ {e n} → F.Public ar 0 e → D.Strict prefix e A →
         count weight e ≡ suc (suc n) → K.Empty
no-two h b e with trans (sym (exactly-one h b)) e
... | ()

-- For a checked computation with a public stock representative,
-- count in the public normal body, not in the unreduced implementation.
open import Wall1.ReflectSubject using (expose)

normal-body : ∀ {e u} → D.Strict prefix e A → e ≈ u → F.Public ar 0 u →
              count weight u ≡ 1
normal-body d q h = exactly-one h (expose d q (F.normal h))

-- Sharpness. Add one earlier contextual observation d : [P(*)] U.
-- The stock body E(λ _. P(*), x, d[y]) contains both x and y.
module WithReadout where
  arity : Lift Name → Nat
  arity bound = 1
  arity (free i) = ar i

  readout : KTm Name
  readout = k-pi A k-unit-ty

  more : Lookup (Lift Name)
  more = B.add prefix readout

  family-term : KTm (Lift Name)
  family-term = k-lam k-unit-ty (C.up (C.up A))

  index-term : KTm (Lift Name)
  index-term = k-app C.here (k-var (free y))

  body : KTm (Lift Name)
  body = K.use family-term (k-var (free x)) index-term

  visible : F.Public arity 0 body
  visible = F.feed (F.feed (F.motive (F.feed (F.name (free (free P))) F.star))
                         (F.name (free x))) (F.feed (F.name bound) (F.name (free y)))

  formed : D.Strict prefix A (k-sort 0)
  formed = D.app (D.var {A = B.family} same same) (D.point same) same

  motive : D.Strict more family-term B.family
  motive = D.lam (D.owner same) (D.wk (D.wk formed)) same

  method : D.Strict more (k-var (free x)) (k-app family-term k-unit)
  method = D.change (D.wk (D.var {A = A} same same))
    (back (S.forward (S.step (S.beta (S.stay _) S.star) S.stop)))

  index-check : D.Strict more index-term k-unit-ty
  index-check = D.app (D.var same same) (D.wk (D.var {A = A} same same)) same

  checked : D.Strict more body (C.up A)
  checked = D.app (D.app (D.app (D.global same) motive same) method same)
    index-check (S.forward (S.step (S.beta (S.stay _) (S.stay index-term)) S.stop))

  both : ∀ (f : Lift Name → Nat) → f (free P) ≡ 0 → f bound ≡ 0 →
         count f body ≡ f (free x) + f (free y)
  both f hp hd rewrite hp | hd = refl
