{-# OPTIONS --safe --without-K #-}

module Wall1.OrbitRollback where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (cong; sym; trans)
open import Wall1.TwoPins using (flip)
open import Wall1.RetainFour using (Word; stop; prior; add)
open import Wall1.OrbitHistory using (xor)
open import Wall1.OrbitDebt

-- Histories run from left to right. To undo a history, reverse its
-- order and invert each generator. On the winning triples q² = g³ = 1.
-- No equality of words is asserted, even for a double undo.
undo : Word → Word
undo stop = stop
undo (prior w) = append (undo w) (prior stop)
undo (add w) = append (undo w) (add (add stop))

observe : Summary → Input → Bool
observe f i = Triple.a (transform f (save i))

private
  end : ∀ w → append w stop ≡ w
  end stop = refl
  end (prior w) = cong prior (end w)
  end (add w) = cong add (end w)

observes : ∀ w i → observe (summarize w) i ≡ answer i w
observes w i = trans (summary-correct w stop i) (cong (answer i) (end w))

-- Transformations of a stored summary, without consulting its history.
-- Prepending g rotates the input before the mask is applied. Prepending
-- q complements a pair of bits determined by that rotation. Inversion
-- rotates the mask backwards along with the three output coordinates.
front : Summary → Summary
front (frame zero p s) = frame one p s
front (frame one  p s) = frame two p s
front (frame two  p s) = frame zero p s

front-q : Summary → Summary
front-q (frame zero p s) = frame zero p (flip s)
front-q (frame one  p s) = frame one (flip p) (flip s)
front-q (frame two  p s) = frame two (flip p) s

back : Summary → Summary
back (frame zero p s) = frame zero p s
back (frame one  p s) = frame two (xor p s) p
back (frame two  p s) = frame one s (xor p s)

private
  -- Right actions are used in the proof of correctness for the concrete
  -- twelve values. A competing implementation need not offer them.
  G Q : Summary → Summary
  G f = resume f (add stop)
  Q f = resume f (prior stop)

  record Laws (f : Summary) : Set where
    constructor checked
    field
      gq : front (Q f) ≡ Q (front f)
      gg : front (G f) ≡ G (front f)
      qq : front-q (Q f) ≡ Q (front-q f)
      qg : front-q (G f) ≡ G (front-q f)
      inv-q : back (front-q f) ≡ Q (back f)
      inv-g : back (front f) ≡ G (G (back f))
      twice : back (back f) ≡ f
      conjugate : back (front (front (back f))) ≡ G f

  laws : ∀ f → Laws f
  laws (frame zero false false) = checked refl refl refl refl refl refl refl refl
  laws (frame zero false true ) = checked refl refl refl refl refl refl refl refl
  laws (frame zero true  false) = checked refl refl refl refl refl refl refl refl
  laws (frame zero true  true ) = checked refl refl refl refl refl refl refl refl
  laws (frame one  false false) = checked refl refl refl refl refl refl refl refl
  laws (frame one  false true ) = checked refl refl refl refl refl refl refl refl
  laws (frame one  true  false) = checked refl refl refl refl refl refl refl refl
  laws (frame one  true  true ) = checked refl refl refl refl refl refl refl refl
  laws (frame two  false false) = checked refl refl refl refl refl refl refl refl
  laws (frame two  false true ) = checked refl refl refl refl refl refl refl refl
  laws (frame two  true  false) = checked refl refl refl refl refl refl refl refl
  laws (frame two  true  true ) = checked refl refl refl refl refl refl refl refl

  -- Commuting with both generators suffices for every continuation.
  module Lift (P : Summary → Summary)
              (pq : ∀ f → P (Q f) ≡ Q (P f))
              (pg : ∀ f → P (G f) ≡ G (P f)) where
    push : ∀ f w → P (resume f w) ≡ resume (P f) w
    push f stop = refl
    push f (prior w) =
      trans (push (Q f) w) (cong (λ t → resume t w) (pq f))
    push f (add w) =
      trans (push (G f) w) (cong (λ t → resume t w) (pg f))

involutive : ∀ f → back (back f) ≡ f
involutive f = Laws.twice (laws f)

prepends : ∀ w → front (summarize w) ≡ summarize (add w)
prepends = Lift.push front (λ f → Laws.gq (laws f)) (λ f → Laws.gg (laws f))
                     (frame zero false false)

prepends-q : ∀ w → front-q (summarize w) ≡ summarize (prior w)
prepends-q = Lift.push front-q (λ f → Laws.qq (laws f)) (λ f → Laws.qg (laws f))
                       (frame zero false false)

rewinds : ∀ w → back (summarize w) ≡ summarize (undo w)
rewinds stop = refl
rewinds (prior w) =
  trans (sym (cong back (prepends-q w)))
    (trans (Laws.inv-q (laws (summarize w)))
      (trans (cong Q (rewinds w)) (extends (undo w) (prior stop))))
rewinds (add w) =
  trans (sym (cong back (prepends w)))
    (trans (Laws.inv-g (laws (summarize w)))
      (trans (cong (λ f → G (G f)) (rewinds w)) (extends (undo w) (add (add stop)))))

-- Undo, prepend g⁻¹, undo. This agrees with a right extension as a
-- transformation. In particular all current answers agree.
inverse-input : Word → Word
inverse-input w = add (add w)

derived : Word → Word
derived w = undo (inverse-input (undo w))

right-extension : ∀ w → summarize (derived w) ≡ summarize (append-g w)
right-extension w =
  trans (sym chain)
    (trans (Laws.conjugate (laws (summarize w))) (extends w (add stop)))
  where
  chain : back (front (front (back (summarize w)))) ≡ summarize (derived w)
  chain = trans (cong (λ f → back (front (front f))) (rewinds w))
    (trans (cong back (trans (cong front (prepends (undo w))) (prepends (add (undo w)))))
           (rewinds (inverse-input (undo w))))

round-trip : ∀ w → summarize (undo (undo w)) ≡ summarize w
round-trip w = trans (sym (rewinds (undo w)))
  (trans (sym (cong back (rewinds w))) (involutive (summarize w)))

private
  same-answer : ∀ w u → summarize w ≡ summarize u → ∀ i → answer i w ≡ answer i u
  same-answer w u e i = trans (sym (observes w i))
    (trans (cong (λ f → observe f i) e) (observes u i))

-- Valid need not be the graph of encode. In particular the intermediate
-- codes need not be canonical or unique. The operations must compose on
-- valid codes in order to construct the right extension directly.
record Reader (R : Set) : Set₁ where
  field
    encode : Word → R
    read : R → Input → Bool
    Valid : R → Word → Set
    recorded : ∀ w → Valid (encode w) w
    exact : ∀ {r w} → Valid r w → ∀ i → read r i ≡ answer i w

  Implements : (R → R) → (Word → Word) → Set
  Implements op act = ∀ {r w} → Valid r w → Valid (op r) (act w)

  double : ∀ {op} → Implements op add → Implements (λ r → op (op r)) inverse-input
  double prepend v = prepend (prepend v)

module LowerBound {R : Set} (D : Reader R) (put roll : R → R)
                  (prepend : Reader.Implements D put inverse-input)
                  (rewind : Reader.Implements D roll undo) where
  open Reader D

  later : R → Input → Bool
  later r = read (roll (put (roll r)))

  next : ∀ {r w} → Valid r w → ∀ i → later r i ≡ answer i (append-g w)
  next {w = w} v i =
    trans (exact (rewind (prepend (rewind v))) i)
          (same-answer (derived w) (append-g w) (right-extension w) i)

  -- Only a current reader and the two code operations were supplied.
  -- OrbitDebt now gives a decoder for every summary from every such store.
  open PrefixLower encode read later (λ w → exact (recorded w)) (λ w → next (recorded w))
    public using (unpack; recover; retract)

-- For the size bound alone, just two inverse readings suffice. The
-- second can be supplied by reading the inverse after prepending g⁻¹.
-- Neither code operation, nor even a current reader, is assumed here.
-- Store the inverse word to reduce both probes to the two forward ones.
module InverseProbes {R : Set} (store : Word → R) (plain shifted : R → Input → Bool)
                     (first : ∀ w i → plain (store w) i ≡ answer i (undo w))
                     (second : ∀ w i → shifted (store w) i ≡ answer i (undo (inverse-input w))) where
  private
    here : ∀ w i → plain (store (undo w)) i ≡ answer i w
    here w i = trans (first (undo w) i) (same-answer (undo (undo w)) w (round-trip w) i)

    next : ∀ w i → shifted (store (undo w)) i ≡ answer i (append-g w)
    next w i = trans (second (undo w) i)
      (same-answer (derived w) (append-g w) (right-extension w) i)

  open PrefixLower (λ w → store (undo w)) plain shifted here next
    public using (unpack; recover; retract)

-- Concrete canonical encoders furnish examples of the weaker promises.
private
  canonical : {R : Set} → (store : Word → R) (display : R → Input → Bool) →
              (∀ w i → display (store w) i ≡ answer i w) → Reader R
  canonical store display correct-now = record
    { encode = store ; read = display ; Valid = λ r w → r ≡ store w
    ; recorded = λ w → refl ; exact = λ { {w = w} refl → correct-now w } }

  module Prepend {R : Set} (D : Reader R) (p g : R → R)
                 (q-ok : Reader.Implements D p prior)
                 (g-ok : Reader.Implements D g add) where
    before : Word → R → R
    before stop r = r
    before (prior u) r = p (before u r)
    before (add u) r = g (before u r)

    prefixes : ∀ u → Reader.Implements D (before u) (append u)
    prefixes stop v = v
    prefixes (prior u) v = q-ok (prefixes u v)
    prefixes (add u) v = g-ok (prefixes u v)

-- Current answers and *all* input changes by prepending still cost
-- exactly six names. QueryLower supplies the corresponding lower bound.
module Six where
  display : Literal → Input → Bool
  display l i = eval l (save i)

  reader : Reader Literal
  reader = canonical compile display (λ w i → correct i w)

  put-q put-g : Literal → Literal
  put-q l = compile (prior (word l))
  put-g l = compile (add (word l))

  q-ok : Reader.Implements reader put-q prior
  q-ok {w = w} refl rewrite spells (compile w) = refl

  g-ok : Reader.Implements reader put-g add
  g-ok {w = w} refl rewrite spells (compile w) = refl

  open Prepend reader put-q put-g (λ {r} {w} → q-ok {r} {w}) (λ {r} {w} → g-ok {r} {w}) public
  open QueryLower compile display correct public using (retract)

-- The twelve values suffice jointly. No access to the original word
-- and no global compiler are needed by these operations on summaries.
module Twelve where
  reader : Reader Summary
  reader = canonical summarize observe observes

  q-ok : Reader.Implements reader front-q prior
  q-ok {w = w} refl = prepends-q w

  g-ok : Reader.Implements reader front add
  g-ok {w = w} refl = prepends w

  undo-ok : Reader.Implements reader back undo
  undo-ok {w = w} refl = rewinds w

  open Prepend reader front-q front (λ {r} {w} → q-ok {r} {w}) (λ {r} {w} → g-ok {r} {w}) public
  module Bound = LowerBound reader (λ f → front (front f)) back
    (λ {r} {w} → Reader.double reader {front} (λ {s} {u} → g-ok {s} {u}) {r} {w})
    (λ {r} {w} → undo-ok {r} {w})
