{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.InfinitesimalCurvature where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
import Wall1.Connection as Old

-- Each letter is a fiber. An edge is supplied, never inferred by
-- transitivity of neighborhood. Reversing that same edge uses its inverse.
-- There is no derivative, metric or hypothesis of smoothness here.
private
  variable A B C D : Type₀

-- Go out along ab, bc and come back along the reverse of ac.
face : A ≃ B → B ≃ C → A ≃ C → A → A
face ab bc ac v = invEq ac (fst bc (fst ab v))

back : A ≃ B → B ≃ C → A ≃ C → A → A
back ab bc ac v = invEq ab (invEq bc (fst ac v))

module Triangle (ab : A ≃ B) (bc : B ≃ C) (ac : A ≃ C) where
  undo : ∀ v → back ab bc ac (face ab bc ac v) ≡ v
  undo v = cong (λ w → invEq ab (invEq bc w)) (secEq ac (fst bc (fst ab v)))
         ∙ cong (invEq ab) (retEq bc (fst ab v)) ∙ retEq ab v

  -- Pointwise in the input: a single moving value refutes composition
  -- there. No decidability or extraction of a witness from a negation.
  flat→composes : ∀ v → face ab bc ac v ≡ v → fst ac v ≡ fst bc (fst ab v)
  flat→composes v p = cong (fst ac) (sym p) ∙ secEq ac (fst bc (fst ab v))

  composes→flat : ∀ v → fst ac v ≡ fst bc (fst ab v) → face ab bc ac v ≡ v
  composes→flat v p = cong (invEq ac) (sym p) ∙ retEq ac v

  -- Any maps respecting the three edge actions respect their defect.
  module Change {A′ B′ C′ : Type₀} (ab′ : A′ ≃ B′) (bc′ : B′ ≃ C′) (ac′ : A′ ≃ C′)
                (a : A → A′) (b : B → B′) (c : C → C′)
                (onAB : ∀ v → fst ab′ (a v) ≡ b (fst ab v))
                (onBC : ∀ v → fst bc′ (b v) ≡ c (fst bc v))
                (onAC : ∀ v → fst ac′ (a v) ≡ c (fst ac v)) where
    natural : ∀ v → face ab′ bc′ ac′ (a v) ≡ a (face ab bc ac v)
    natural v = cong (invEq ac′)
      (cong (fst bc′) (onAB v) ∙ onBC (fst ab v)
       ∙ cong c (sym (secEq ac (fst bc (fst ab v)))) ∙ sym (onAC (face ab bc ac v)))
      ∙ retEq ac′ (a (face ab bc ac v))

-- The remaining face acts at B. Its observation at A requires transport
-- to B and back; a product of four unbased faces would be ill-typed.
module Tetrahedron (ab : A ≃ B) (ac : A ≃ C) (ad : A ≃ D)
                   (bc : B ≃ C) (bd : B ≃ D) (cd : C ≃ D) where
  rebased : A → A
  rebased v = invEq ab (face bc cd bd (fst ab v))

  boundary : A → A
  boundary v = invEq ad (fst cd (fst bc (fst ab v)))

  left : ∀ v → face ac cd ad (face ab bc ac v) ≡ boundary v
  left v = cong (λ w → invEq ad (fst cd w)) (secEq ac (fst bc (fst ab v)))

  right : ∀ v → face ab bd ad (rebased v) ≡ boundary v
  right v = cong (λ w → invEq ad (fst bd w)) (secEq ab (face bc cd bd (fst ab v)))
          ∙ cong (invEq ad) (secEq bd (fst cd (fst bc (fst ab v))))

  -- H_ACD H_ABC = H_ABD (ab⁻¹ H_BCD ab), operators acting right to left.
  paste : ∀ v → face ac cd ad (face ab bc ac v) ≡ face ab bd ad (rebased v)
  paste v = left v ∙ sym (right v)

  bianchi : ∀ v → back ab bc ac (back ac cd ad (face ab bd ad (rebased v))) ≡ v
  bianchi v = cong (λ w → back ab bc ac (back ac cd ad w)) (sym (paste v))
            ∙ cong (back ab bc ac) (Triangle.undo ac cd ad (face ab bc ac v))
            ∙ Triangle.undo ab bc ac v

-- A square needs no diagonal. Traverse A-B-D, then D-C-A.
square : A ≃ B → B ≃ D → A ≃ C → C ≃ D → A → A
square ab bd ac cd v = invEq ac (invEq cd (fst bd (fst ab v)))

rebase : A ≃ B → (B → B) → A → A
rebase ab h v = invEq ab (h (fst ab v))

module Square (ab : A ≃ B) (bd : B ≃ D) (ac : A ≃ C) (cd : C ≃ D) where
  swap : ∀ v → fst cd (fst ac (square ab bd ac cd v)) ≡ fst bd (fst ab v)
  swap v = cong (fst cd) (secEq ac (invEq cd (fst bd (fst ab v))))
         ∙ secEq cd (fst bd (fst ab v))

  prefixed : {X : Type₀} (xa : X ≃ A) (v : X) →
             fst cd (fst ac (fst xa (rebase xa (square ab bd ac cd) v)))
             ≡ fst bd (fst ab (fst xa v))
  prefixed xa v = cong (λ w → fst cd (fst ac w))
                    (secEq xa (square ab bd ac cd (fst xa v)))
                ∙ swap (fst xa v)

-- The twelve edges are independent. In order A,...,H label the vertices
-- 000,100,010,001,110,101,011,111. Swap adjacent steps in an A-H path:
-- xyz → yxz → yzx → zyx → zxy → xzy → xyz. Each swap uses one face.
module Cube {A B C D E F G H : Type₀}
            (ab : A ≃ B) (ac : A ≃ C) (ad : A ≃ D)
            (be : B ≃ E) (bf : B ≃ F) (ce : C ≃ E) (cg : C ≃ G)
            (df : D ≃ F) (dg : D ≃ G)
            (eh : E ≃ H) (fh : F ≃ H) (gh : G ≃ H) where
  S₀ S₁ S₂ S₃ S₄ S₅ : A → A
  S₀ = square ab be ac ce
  S₁ = rebase ac (square ce eh cg gh)
  S₂ = square ac cg ad dg
  S₃ = rebase ad (square dg gh df fh)
  S₄ = square ad df ab bf
  S₅ = rebase ab (square bf fh be eh)

  product : A → A
  product v = S₅ (S₄ (S₃ (S₂ (S₁ (S₀ v)))))

  xyz : A → H
  xyz v = fst eh (fst be (fst ab v))

  paste : ∀ v → xyz (product v) ≡ xyz v
  paste v =
    let v₁ = S₀ v
        v₂ = S₁ v₁
        v₃ = S₂ v₂
        v₄ = S₃ v₃
        v₅ = S₄ v₄
    in Square.prefixed bf fh be eh ab v₅
     ∙ cong (fst fh) (Square.swap ad df ab bf v₄)
     ∙ Square.prefixed dg gh df fh ad v₃
     ∙ cong (fst gh) (Square.swap ac cg ad dg v₂)
     ∙ Square.prefixed ce eh cg gh ac v₁
     ∙ cong (fst eh) (Square.swap ab be ac ce v)

  private
    cancel : ∀ {X Y : Type₀} (e : X ≃ Y) {x y} → fst e x ≡ fst e y → x ≡ y
    cancel e {x} {y} p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

  bianchi : ∀ v → product v ≡ v
  bianchi v = cancel ab (cancel be (cancel eh (paste v)))

-- The actual eight-vertex graph. Keep the two orientations of a side
-- distinct. The transport on the reverse is always read as the inverse.
module CubeGraph where
  data Site : Type₀ where
    site : Bool → Bool → Bool → Site

  data Side : Site → Site → Type₀ where
    dx : ∀ y z → Side (site false y z) (site true y z)
    dy : ∀ x z → Side (site x false z) (site x true z)
    dz : ∀ x y → Side (site x y false) (site x y true)

  data Near : Site → Site → Type₀ where
    stay : ∀ {u} → Near u u
    next : ∀ {u v} → Side u v → Near u v
    prev : ∀ {u v} → Side u v → Near v u

  symmetric : ∀ {u v} → Near u v → Near v u
  symmetric stay = stay
  symmetric (next e) = prev e
  symmetric (prev e) = next e

  no-diagonal : Near (site false false false) (site true true false) → ⊥
  no-diagonal (next ())
  no-diagonal (prev ())

  nontransitive : (∀ {u v w} → Near u v → Near v w → Near u w) → ⊥
  nontransitive t = no-diagonal (t (next (dx false false)) (next (dy true false)))

  module On (P : Site → Type₀) (move : ∀ {u v} → Side u v → P u ≃ P v) =
    Cube (move (dx false false)) (move (dy false false)) (move (dz false false))
         (move (dy true false)) (move (dz true false))
         (move (dx true false)) (move (dz false true))
         (move (dx false true)) (move (dy false true))
         (move (dz true true)) (move (dy true true)) (move (dx true true))

-- A typed application to arbitrary neighbor witnesses. Only the six
-- selected edges and their transports are needed, including all diagonals.
module Neighbors {X : Type₀} (Edge : X → X → Type₀) (P : X → Type₀)
                 (move : ∀ x y → Edge x y → P x ≃ P y) where
  module On {a b c d : X} (ab : Edge a b) (ac : Edge a c) (ad : Edge a d)
            (bc : Edge b c) (bd : Edge b d) (cd : Edge c d) =
    Tetrahedron (move a b ab) (move a c ac) (move a d ad)
                (move b c bc) (move b d bd) (move c d cd)

-- Specialize only when the old connection actually supplies these actions.
-- Here and only here the third edge is the specified composite path.
module JetTriangles {X Y : Type₀} {f : X → Y} {P : X → Type₀}
                    (k : Old.Connection f P) where
  open Old.Connection k using (move; Composes)

  Flat : Type₀
  Flat = (x y z : X) (p : f x ≡ f y) (q : f y ≡ f z) (v : P x) →
         face (move x y p) (move y z q) (move x z (p ∙ q)) v ≡ v

  flat→composes : Flat → Composes
  flat→composes h x y z p q v =
    Triangle.flat→composes (move x y p) (move y z q) (move x z (p ∙ q)) v (h x y z p q v)

  composes→flat : Composes → Flat
  composes→flat h x y z p q v =
    Triangle.composes→flat (move x y p) (move y z q) (move x z (p ∙ q)) v (h x y z p q v)

-- A finite transport control, not a model of smooth infinitesimals.
-- Although the fibers happen to coincide, skipping the rebase or
-- reversing the order changes an observable output.
module Control where
  data Color : Type₀ where red green blue : Color

  p q : Color → Color
  p red = green
  p green = red
  p blue = blue
  q red = red
  q green = blue
  q blue = green

  pp : ∀ v → p (p v) ≡ v
  pp red = refl
  pp green = refl
  pp blue = refl

  qq : ∀ v → q (q v) ≡ v
  qq red = refl
  qq green = refl
  qq blue = refl

  P Q I₀ : Color ≃ Color
  P = isoToEquiv (iso p p pp pp)
  Q = isoToEquiv (iso q q qq qq)
  I₀ = idEquiv Color

  module T = Tetrahedron P I₀ I₀ I₀ I₀ Q

  isGreen : Color → Bool
  isGreen red = false
  isGreen green = true
  isGreen blue = false

  curved : face P I₀ I₀ red ≡ red → ⊥
  curved e = false≢true (cong isGreen (sym e))

  ordered : face I₀ Q I₀ (face P I₀ I₀ red) ≡ blue
  ordered = refl

  transported : face P I₀ I₀ (T.rebased red) ≡ blue
  transported = sym (T.paste red) ∙ ordered

  wrong-order : face P I₀ I₀ (face I₀ Q I₀ red) ≡ blue → ⊥
  wrong-order e = false≢true (cong isGreen (sym e))

  unbased : face P I₀ I₀ (face I₀ Q I₀ red) ≡ face P I₀ I₀ (T.rebased red) → ⊥
  unbased e = wrong-order (e ∙ transported)

  -- Only AB and EH carry swaps. Removing the final rebase at B
  -- changes the ordered product from the identity to Q P Q P.
  open CubeGraph

  act : ∀ {u v} → Side u v → Color ≃ Color
  act (dx false false) = P
  act (dz true true) = Q
  act _ = I₀

  module K = CubeGraph.On (λ _ → Color) act

  cube-closes : K.product red ≡ red
  cube-closes = K.bianchi red

  skip-last : Color → Color
  skip-last v = square I₀ I₀ I₀ Q (K.S₄ (K.S₃ (K.S₂ (K.S₁ (K.S₀ v)))))

  cube-unbased : skip-last red ≡ red → ⊥
  cube-unbased e = false≢true (cong isGreen (sym e))

  -- With all rebases intact, interchanging the last two faces also fails.
  cube-wrong-order : K.S₄ (K.S₅ (K.S₃ (K.S₂ (K.S₁ (K.S₀ red))))) ≡ red → ⊥
  cube-wrong-order e = false≢true (cong isGreen (sym e))
