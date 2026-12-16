{-# OPTIONS --safe --without-K #-}

module Wall1.TransportJoin where

-- Stronger comparison only. Admit the constructor equation as a
-- judgmental reduction at all motives. Stock semantics is unchanged.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
import Wall1.SpecializeDiamond as S
import Wall1.TransportParallel as U
import Wall1.ConsumerSyntax as K
import Wall1.ConsumerReplay as R

private variable
  V W : Set
  a b c d : KTm V

infix 4 _⇛_
data _⇛_ {V : Set} (a : KTm V) : KTm V → Set where
  ordinary : ∀ {b} → a S.⇒ b → a ⇛ b
  publicβ : ∀ {b} → a U.▷ b → a ⇛ b

square : a ⇛ b → a ⇛ c → Σ _ (λ w → Σ (b ⇛ w) (λ _ → c ⇛ w))
square (ordinary p) (ordinary q) = _ , ordinary (S.triangle p) , ordinary (S.triangle q)
square (ordinary p) (publicβ q) with U.cross p q
... | _ , h , k = _ , publicβ k , ordinary h
square (publicβ p) (ordinary q) with U.cross q p
... | _ , h , k = _ , ordinary h , publicβ k
square (publicβ p) (publicβ q) with U.diamond p q
... | _ , h , k = _ , publicβ k , publicβ h

infix 4 _↠_ _⋈_
data _↠_ {V : Set} (t : KTm V) : KTm V → Set where
  stop : t ↠ t
  step : ∀ {u v} → t ⇛ u → u ↠ v → t ↠ v

then* : a ↠ b → b ↠ c → a ↠ c
then* stop q = q
then* (step p ps) q = step p (then* ps q)

record _⋈_ {V : Set} (a b : KTm V) : Set where
  constructor meet
  field
    apex : KTm V
    l : a ↠ apex
    r : b ↠ apex

strip : a ⇛ b → a ↠ c → Σ _ (λ t → Σ (b ↠ t) (λ _ → c ⇛ t))
strip p stop = _ , stop , p
strip p (step q qs) with square p q
... | _ , l′ , r′ with strip r′ qs
... | t , bs , x = t , step l′ bs , x

confluent : a ↠ b → a ↠ c → b ⋈ c
confluent stop qs = meet _ qs stop
confluent (step p ps) qs with strip p qs
... | t , bs , x with confluent ps bs
...   | meet u y z = meet u y (step x z)


embed : K.Step K.plus-compute a b → a ⇛ b
embed (K.beta {b = b} {a}) rewrite sym (S.bridge b a) = ordinary (S.beta (S.stay _) (S.stay _))
embed K.fstβ = ordinary (S.fstβ (S.stay _))
embed K.sndβ = ordinary (S.sndβ (S.stay _))
embed (K.compute refl) = publicβ (U.fire (U.stay _))
embed (K.ap₁ p) with embed p
... | ordinary e = ordinary (S.app e (S.stay _))
... | publicβ e = publicβ (U.app e (U.stay _))
embed (K.ap₂ p) with embed p
... | ordinary e = ordinary (S.app (S.stay _) e)
... | publicβ e = publicβ (U.app (U.stay _) e)
embed (K.pi₁ p) with embed p
... | ordinary e = ordinary (S.pi e (S.stay _))
... | publicβ e = publicβ (U.pi e (U.stay _))
embed (K.pi₂ p) with embed p
... | ordinary e = ordinary (S.pi (S.stay _) e)
... | publicβ e = publicβ (U.pi (U.stay _) e)
embed (K.sum₁ p) with embed p
... | ordinary e = ordinary (S.sig e (S.stay _))
... | publicβ e = publicβ (U.sig e (U.stay _))
embed (K.sum₂ p) with embed p
... | ordinary e = ordinary (S.sig (S.stay _) e)
... | publicβ e = publicβ (U.sig (U.stay _) e)
embed (K.lam₁ p) with embed p
... | ordinary e = ordinary (S.lam e (S.stay _))
... | publicβ e = publicβ (U.lam e (U.stay _))
embed (K.lam₂ p) with embed p
... | ordinary e = ordinary (S.lam (S.stay _) e)
... | publicβ e = publicβ (U.lam (U.stay _) e)
embed (K.pair₀ p) with embed p
... | ordinary e = ordinary (S.pair e (S.stay _) (S.stay _))
... | publicβ e = publicβ (U.pair e (U.stay _) (U.stay _))
embed (K.pair₁ p) with embed p
... | ordinary e = ordinary (S.pair (S.stay _) e (S.stay _))
... | publicβ e = publicβ (U.pair (U.stay _) e (U.stay _))
embed (K.pair₂ p) with embed p
... | ordinary e = ordinary (S.pair (S.stay _) (S.stay _) e)
... | publicβ e = publicβ (U.pair (U.stay _) (U.stay _) e)
embed (K.pr₁ p) with embed p
... | ordinary e = ordinary (S.first e)
... | publicβ e = publicβ (U.first e)
embed (K.pr₂ p) with embed p
... | ordinary e = ordinary (S.second e)
... | publicβ e = publicβ (U.second e)

parallel : K.Steps K.plus-compute a b → a ↠ b
parallel K.done = stop
parallel (K.more p q) = step (embed p) (parallel q)

append : K.Steps K.plus-compute a b → K.Steps K.plus-compute b c → K.Steps K.plus-compute a c
append K.done q = q
append (K.more p ps) q = K.more p (append ps q)

inside : {f : KTm V → KTm W} →
  (∀ {a b} → K.Step K.plus-compute a b → K.Step K.plus-compute (f a) (f b)) →
  ∀ {a b} → K.Steps K.plus-compute a b → K.Steps K.plus-compute (f a) (f b)
inside h K.done = K.done
inside h (K.more p ps) = K.more (h p) (inside h ps)

sequential : a S.⇒ b → K.Steps K.plus-compute a b
sequential S.sort = K.done
sequential S.var = K.done
sequential S.glob = K.done
sequential S.unitTy = K.done
sequential S.star = K.done
sequential (S.pi p q) = append (inside K.pi₁ (sequential p)) (inside K.pi₂ (sequential q))
sequential (S.sig p q) = append (inside K.sum₁ (sequential p)) (inside K.sum₂ (sequential q))
sequential (S.lam p q) = append (inside K.lam₁ (sequential p)) (inside K.lam₂ (sequential q))
sequential (S.app p q) = append (inside K.ap₁ (sequential p)) (inside K.ap₂ (sequential q))
sequential (S.pair p q r) = append (inside K.pair₀ (sequential p))
  (append (inside K.pair₁ (sequential q)) (inside K.pair₂ (sequential r)))
sequential (S.first p) = inside K.pr₁ (sequential p)
sequential (S.second p) = inside K.pr₂ (sequential p)
sequential (S.beta {u = u} {b = b} p q) rewrite S.bridge u b = append (inside (λ s → K.ap₁ (K.lam₂ s)) (sequential p))
  (append (inside K.ap₂ (sequential q)) (K.more K.beta K.done))
sequential (S.fstβ p) = K.more K.fstβ (sequential p)
sequential (S.sndβ p) = K.more K.sndβ (sequential p)

exec : a U.▷ b → K.Steps K.plus-compute a b
exec U.sort = K.done
exec U.var = K.done
exec U.glob = K.done
exec U.unitTy = K.done
exec U.star = K.done
exec (U.pi p q) = append (inside K.pi₁ (exec p)) (inside K.pi₂ (exec q))
exec (U.sig p q) = append (inside K.sum₁ (exec p)) (inside K.sum₂ (exec q))
exec (U.lam p q) = append (inside K.lam₁ (exec p)) (inside K.lam₂ (exec q))
exec (U.app p q) = append (inside K.ap₁ (exec p)) (inside K.ap₂ (exec q))
exec (U.pair p q r) = append (inside K.pair₀ (exec p))
  (append (inside K.pair₁ (exec q)) (inside K.pair₂ (exec r)))
exec (U.first p) = inside K.pr₁ (exec p)
exec (U.second p) = inside K.pr₂ (exec p)
exec (U.fire p) = K.more (K.compute refl) (exec p)

series : a ↠ b → K.Steps K.plus-compute a b
series stop = K.done
series (step (ordinary p) q) = append (sequential p) (series q)
series (step (publicβ p) q) = append (exec p) (series q)

infix 4 _≈_
record _≈_ {V : Set} (a b : KTm V) : Set where
  constructor join
  field
    apex : KTm V
    l : K.Steps K.plus-compute a apex
    r : K.Steps K.plus-compute b apex


church-rosser : K.Steps K.plus-compute a b → K.Steps K.plus-compute a c → b ≈ c
church-rosser h k with confluent (parallel h) (parallel k)
... | meet u p q = join u (series p) (series q)

same : a ≈ a
same = join _ K.done K.done

forward : K.Steps K.plus-compute a b → a ≈ b
forward p = join _ p K.done

back : a ≈ b → b ≈ a
back (join z l r) = join z r l

via : a ≈ b → b ≈ c → a ≈ c
via (join x p q) (join y u v) with church-rosser q u
... | join t h k = join t (append p h) (append v k)

stock : a S.≈ b → a ≈ b
stock (S.meet x h k) = join x (convert h) (convert k)
  where
  convert : ∀ {V} {a b : KTm V} → a S.↠ b → K.Steps K.plus-compute a b
  convert S.stop = K.done
  convert (S.step p q) = append (sequential p) (convert q)

Normal : KTm V → Set
Normal = R.Normal K.plus-compute

unique : Normal a → Normal b → a ≈ b → a ≡ b
unique h k (join x p q) = trans (R.stays h p) (sym (R.stays k q))
