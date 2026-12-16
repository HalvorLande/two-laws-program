{-# OPTIONS --safe --without-K #-}

module Wall1.TransportObservation where

-- What happens to the two-type reader if verified equations are
-- included in the congruence used to normalize both observations?
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ForkTree using (Tree; point; hole; fork; _[_]; eval; pat; compose)
open import Wall1.ForkFactor using (Slot; P; family)
open import Wall1.ForkSyntax using (Live; root; left; right)
open import Wall1.ForkKernels using (classify; ground; open-path)
open import Wall1.GenericBoundary using (L; D)
open import Wall1.GenericHidden using (special; collision)
open import Wall1.GenericCallPaths using (apply-family)
open import Wall1.GenericTemplate using (form)
open import Wall1.TransportIndex as N using (normalize; instances; reaches; plug-live; closing; clean)
open import Wall1.TransportJoin
open import Wall1.TransportCongruence
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

private variable
  V : Set
  t s a b x y : Tree

record Image (a : KTm V) : Set where
  constructor image
  field
    nf : KTm V
    normal : Normal nf
    correct : a ≈ nf
open Image

record Solution (t s : Tree) : Set₁ where
  field
    read : ∀ {V} → KTm V → KTm V → KTm V
    works : ∀ {V} (g a : KTm V) (i : Image (form t g k-unit)) (j : Image (form t g a)) →
            read (nf i) (nf j) ≈ form s g a

data Easy (t s : Tree) : Set where
  keep : normalize t ≡ normalize s → Easy t s
  freeze : normalize s ≡ point → Easy t s

sufficient : Easy t s → Solution t s
sufficient {t} {s} (keep e) = record
  { read = λ y z → z
  ; works = λ g a i j → via (back (correct j)) (apps same (instances t s e a)) }
sufficient {t} {s} (freeze e) = record
  { read = λ y z → y
  ; works = λ g a i j → via (back (correct i))
      (apps same (via (forward (N.closed t)) (instances point s (sym e) a))) }

private
  fst : fork a b ≡ fork x y → a ≡ x
  fst refl = refl
  snd : fork a b ≡ fork x y → b ≡ y
  snd refl = refl

  absurd : ∀ {A : Set} → K.Empty → A
  absurd ()

  frozen : (a x : Tree) → (a [ L [ x ] ]) ≡ point → (a [ D [ x ] ]) ≡ point
  frozen hole x ()
  frozen point x h = refl
  frozen (fork _ _) x ()

  -- L fixes the left child at the point. D requires that same
  -- child to be nonconstant. Both contexts are already normal.
  detect : {x y : Tree} → (x ≡ point → K.Empty) → (y ≡ point → K.Empty) →
           (a b : Tree) → (a [ L [ x ] ]) ≡ (b [ L [ y ] ]) →
                          (a [ D [ x ] ]) ≡ (b [ D [ y ] ]) → a ≡ b
  detect _ _ hole hole _ _ = refl
  detect _ _ hole point ()
  detect {y = y} nx _ hole (fork b _) e f =
    absurd (nx (trans (fst f) (frozen b y (sym (fst e)))))
  detect _ _ point hole ()
  detect _ _ point point _ _ = refl
  detect _ _ point (fork _ _) ()
  detect {x = x} _ ny (fork a _) hole e f =
    absurd (ny (trans (sym (fst f)) (frozen a x (fst e))))
  detect _ _ (fork _ _) point ()
  detect nx ny (fork a b) (fork x y) e f = cong₂ fork
    (detect nx ny a x (fst e) (fst f)) (detect nx ny b y (snd e) (snd f))

  chain : Live t → Live s → Live (t [ s ])
  chain root e = e
  chain (left h) e = left (chain h e)
  chain (right h) e = right (chain h e)

  show : Tree → KTm (Lift Slot)
  show t = k-app (k-var (free P)) (pat t)

  ready : (t : Tree) → Normal (show (normalize t))
  ready t (K.ap₁ ())
  ready t (K.ap₂ h) = clean t h

  value : ∀ t g a → Image (form t (family (free P) g) (pat {Slot} a))
  value t g a = image _ (ready (g [ t [ a ] ]))
    (via (stock (apply-family (free P) g (eval t (pat a))))
      (apps same (via (by-eq (trans (cong (eval g) (compose t a (k-var bound)))
                                    (compose g (t [ a ]) (k-var bound))))
                       (forward (reaches (g [ t [ a ] ]) (k-var bound))))))

  arg : show t ≡ show s → t ≡ s
  arg {t} {s} e = Wall1.ForkTree.faithful t s (cancel e)
    where
    cancel : ∀ {a b : KTm (Lift Slot)} → k-app (k-var (free P)) a ≡ k-app (k-var (free P)) b → a ≡ b
    cancel refl = refl

module Lower (t s : Tree) (r : Solution t s) where
  private
    reply : ∀ g a → Solution.read r (show point) (show (normalize (g [ t [ a ] ]))) ≈
                    show (normalize (g [ s [ a ] ]))
    reply g a = via (by-eq (cong (λ k → Solution.read r (show k) (show (normalize (g [ t [ a ] ]))))
                       (sym (N.plug-ground g (N.only-ground (closing t))))))
      (via (Solution.works r (family (free P) g) (pat a) (value t g point) (value t g a))
           (correct (value s g a)))

    test : ∀ g a h b → normalize (g [ t [ a ] ]) ≡ normalize (h [ t [ b ] ]) →
                       normalize (g [ s [ a ] ]) ≡ normalize (h [ s [ b ] ])
    test g a h b e = arg (unique (ready (g [ s [ a ] ])) (ready (h [ s [ b ] ]))
      (via (back (reply g a))
        (via (by-eq (cong (λ z → Solution.read r (show point) (show z)) e)) (reply h b))))

    cross : Live t → Live s → (c : Tree) → Live c →
            (normalize t [ normalize c [ normalize s ] ]) ≡
            (normalize s [ normalize c [ normalize t ] ])
    cross d e c f = trans (sym (law t s e))
      (trans (trans (sym (cong normalize (special t s c)))
        (test (t [ c ]) hole hole (c [ t ]) (cong normalize (collision t c)))) (law s t d))
      where
      law : ∀ a b → Live b → normalize (a [ c [ b ] ]) ≡
            (normalize a [ normalize c [ normalize b ] ])
      law a b h = trans (plug-live a (chain f h))
        (cong (λ z → normalize a [ z ]) (plug-live c h))

  required : Easy t s
  required with classify s | classify t
  ... | ground h | _ = freeze (N.collapse h)
  ... | open-path e | open-path d = keep (detect {x = normalize s} {y = normalize t}
    (N.live-head e) (N.live-head d) (normalize t) (normalize s)
    (cross d e L (right root)) (cross d e D (right root)))
  ... | open-path e | ground h = freeze
    (trans (sym (cong normalize (G.unit s)))
    (trans (test hole hole hole point (trans (cong normalize (F.fixed h hole))
                                              (sym (cong normalize (F.fixed h point))))) (closing s)))
    where
    import Wall1.GenericRight as G
    import Wall1.GenericImage as F

no-pair : Solution L D → K.Empty
no-pair r with Lower.required L D r
... | keep ()
... | freeze ()
