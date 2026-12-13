{-# OPTIONS --safe --without-K #-}

module Wall1.LocalExtension where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (tt; _×_; _,_; subst)
open import Wall1.Commitment using (System; module Reach)
import Wall1.IndependentFork as F
open System

-- A certified local instruction can actually be integrated wherever
-- its certificate holds. The scheme is allowed to cover only SOME
-- instructions. No other owner's view or operation is mentioned.
record Local (S : System) : Set₁ where
  field
    View Command : Set
    see : H S → View
    enabled : View → Command → Set
    update : View → Command → View
    issue : (h : H S) (c : Command) → enabled (see h) c → A S h
    correct : (h : H S) (c : Command) (p : enabled (see h) c) →
      see (I S h (issue h c p)) ≡ update (see h) c

  data Plan : View → List Command → View → Set where
    done : ∀ {v} → Plan v [] v
    do-one : ∀ {v c cs w} → enabled v c → Plan (update v c) cs w → Plan v (c ∷ cs) w

  len : List Command → Nat
  len [] = 0
  len (_ ∷ cs) = suc (len cs)

  -- The interpreter retains the exact instruction list, including
  -- intermediate evidence, in addition to producing a legal history.
  data Run : H S → List Command → H S → Set where
    end : ∀ {h} → Run h [] h
    act : ∀ {h c cs k} (p : enabled (see h) c) →
      Run (I S h (issue h c p)) cs k → Run h (c ∷ cs) k

  steps : ∀ {h k cs} → Run h cs k → Reach.Steps S (len cs) h k
  steps end = Reach.stop
  steps {h} (act {c = c} p t) = Reach.step (issue h c p) (steps t)

  forget : ∀ {h k cs} → Run h cs k → Plan (see h) cs (see k)
  forget end = done
  forget {h} {k} (act {c = c} p t) =
    do-one p (subst (λ v → Plan v _ (see k)) (correct h c p) (forget t))

  execute : ∀ {v cs w} → Plan v cs w → (h : H S) → see h ≡ v →
    Σ (H S) (λ k → Run h cs k × (see k ≡ w))
  execute done h refl = h , end , refl
  execute (do-one {c = c} p t) h refl with execute t (I S h (issue h c p)) (correct h c p)
  ... | k , tr , q = k , act p tr , q

  replay : ∀ {h k cs} → Run h cs k → (j : H S) → see j ≡ see h →
    Σ (H S) (λ l → Run j cs l × (see l ≡ see k))
  replay t = execute (forget t)

  -- F is an already retained public fact. No enabledness of commands
  -- outside this local fragment is inferred from its survival.
  keep-and-run : ∀ {h k cs j} (f : Fact S) → Holds S j f → Run h cs k → see j ≡ see h →
    Σ (H S) (λ l → Run j cs l × Holds S l f × (see l ≡ see k))
  keep-and-run {j = j} f p t e with replay t j e
  ... | l , tr , q = l , tr , Reach.persist (steps tr) f p , q

-- A concrete instantiation from the earlier irreversible fork.
-- No comparison operation or private-to-public decoder is used.
module Fork where
  open F
  leftOwner rightOwner : Local arena
  Local.View leftOwner = Cell
  Local.Command leftOwner = Bool
  Local.see leftOwner h = cell h L
  Local.enabled leftOwner v _ = Vacant v
  Local.update leftOwner _ b = locked b
  Local.issue leftOwner h b p = local L b , p
  Local.correct leftOwner h b p = refl
  Local.View rightOwner = Cell
  Local.Command rightOwner = Bool
  Local.see rightOwner h = cell h R
  Local.enabled rightOwner v _ = Vacant v
  Local.update rightOwner _ b = locked b
  Local.issue rightOwner h b p = local R b , p
  Local.correct rightOwner h b p = refl

  module Sender = Local leftOwner
  module Receiver = Local rightOwner
  sent : Bool → World
  sent z = world (locked z) free
  marked : Bool → World
  marked y = world free (locked y)

  send : (z : Bool) → Sender.Run initial (z ∷ []) (sent z)
  send z = Sender.act tt Sender.end
  mark : (y : Bool) → Receiver.Run initial (y ∷ []) (marked y)
  mark y = Receiver.act tt Receiver.end

  -- In this example the two replayed executions even reach the
  -- very same state. This equality is stronger than fact retention.
  after-send : (z y : Bool) → Receiver.Run (sent z) (y ∷ []) (prepared z y)
  after-send z y = fstRun (Receiver.replay (mark y) (sent z) refl)
    where
    fstRun : Σ World (λ l → Receiver.Run (sent z) (y ∷ []) l ×
                 (Receiver.see l ≡ Receiver.see (marked y))) →
             Receiver.Run (sent z) (y ∷ []) (prepared z y)
    fstRun (_ , Receiver.act p Receiver.end , _) = Receiver.act p Receiver.end

  after-mark : (z y : Bool) → Sender.Run (marked y) (z ∷ []) (prepared z y)
  after-mark z y = Sender.act tt Sender.end
