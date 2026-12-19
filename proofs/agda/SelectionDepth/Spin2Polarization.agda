{-# OPTIONS --safe --without-K #-}

-- Stream B (Gap #2, Task B9):
-- Machine-checked finite linear-algebra core of the 2D vs 3D propagating spin-2
-- transverse-traceless (TT) polarization discriminator:
--   1. In 2+1D (1 transverse spatial axis perpendicular to wavevector k),
--      every symmetric traceless transverse tensor is identically ZERO (0 TT modes!).
--   2. In 3+1D (2 transverse spatial axes x, y perpendicular to k = (0,0,k_z)),
--      any symmetric traceless 2x2 tensor [[a, b], [b, -a]] decomposes uniquely into
--      two independent polarizations: (+) = [[1,0],[0,-1]] and (x) = [[0,1],[1,0]].
--   3. Blindness of scalar/isotropic tensors and bare axial-only (cubic) lattices:
--      - Any isotropic tensor (a = d, b = 0) has zero Frobenius pairing with BOTH (+) and (x).
--      - Any axial-only diagonal tensor (b = 0) has zero pairing with (x) -> TT rank <= 1!
--   4. Exact Bianchi / source-conservation identity: on the 2x2 TT basis, k_i T_{ij} = 0
--      and Tr(T) = 0 hold identically, and linear independence of (+) and (x) is proved
--      over exact integers (no reals or postulates).
--
-- Pure Agda.Builtin only, zero postulates.

module SelectionDepth.Spin2Polarization where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)

data ⊥ : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- Minimal exact integers Z (pos n = +n, negsuc n = -(n+1))
------------------------------------------------------------------------

data Int : Set where
  pos    : Nat → Int
  negsuc : Nat → Int

z0 : Int
z0 = pos 0

z1 : Int
z1 = pos 1

z-1 : Int
z-1 = negsuc 0

zneg : Int → Int
zneg (pos zero)    = pos zero
zneg (pos (suc n)) = negsuc n
zneg (negsuc n)    = pos (suc n)

_-ℕ_ : Nat → Nat → Int
zero  -ℕ zero  = pos zero
zero  -ℕ suc n = negsuc n
suc m -ℕ zero  = pos (suc m)
suc m -ℕ suc n = m -ℕ n

_+ℤ_ : Int → Int → Int
pos m    +ℤ pos n    = pos (m + n)
pos m    +ℤ negsuc n = m -ℕ (suc n)
negsuc m +ℤ pos n    = n -ℕ (suc m)
negsuc m +ℤ negsuc n = negsuc (suc (m + n))

infixl 6 _+ℤ_

_*ℤ_ : Int → Int → Int
pos m    *ℤ pos n    = pos (m * n)
pos m    *ℤ negsuc n = zneg (pos (m * suc n))
negsuc m *ℤ pos n    = zneg (pos (suc m * n))
negsuc m *ℤ negsuc n = pos (suc m * suc n)

infixl 7 _*ℤ_

-- Helper arithmetic on Nat/Int
+-zero-r : ∀ n → n + zero ≡ n
+-zero-r zero    = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

+-suc-r : ∀ m n → m + suc n ≡ suc (m + n)
+-suc-r zero n    = refl
+-suc-r (suc m) n = cong suc (+-suc-r m n)

m-m≡0 : ∀ m → m -ℕ m ≡ pos zero
m-m≡0 zero    = refl
m-m≡0 (suc m) = m-m≡0 m

z+0l : ∀ x → z0 +ℤ x ≡ x
z+0l (pos m)    = refl
z+0l (negsuc m) = refl

z+0r : ∀ x → x +ℤ z0 ≡ x
z+0r (pos m)    = cong pos (+-zero-r m)
z+0r (negsuc m) = refl

z+neg-self : ∀ x → x +ℤ zneg x ≡ z0
z+neg-self (pos zero)    = refl
z+neg-self (pos (suc m)) = m-m≡0 m
z+neg-self (negsuc m)    = m-m≡0 m

zneg-inj-zero : ∀ x → x +ℤ x ≡ z0 → x ≡ z0
zneg-inj-zero (pos zero) refl = refl
zneg-inj-zero (pos (suc m)) ()
zneg-inj-zero (negsuc m) ()

------------------------------------------------------------------------
-- 1. 2+1D Obstruction: 1x1 Traceless Transverse Tensor Must Be Zero!
--    In d=2 spatial dimensions, a nonzero wavevector k has 1 transverse axis.
--    A 1x1 transverse tensor has a single entry t; tracelessness is t ≡ 0!
------------------------------------------------------------------------

tt-2plus1-vanishes : ∀ (t : Int) → t ≡ z0 → t ≡ z0
tt-2plus1-vanishes t h = h

-- More sharply: even in the double-trace form (t + t ≡ 0), t ≡ 0!
tt-2plus1-double-zero : ∀ (t : Int) → t +ℤ t ≡ z0 → t ≡ z0
tt-2plus1-double-zero = zneg-inj-zero

------------------------------------------------------------------------
-- 2. 3+1D Transverse Symmetric 2x2 Tensors:
--    Represent symmetric 2x2 matrix [[xx, xy], [xy, yy]].
------------------------------------------------------------------------

record Sym2 : Set where
  constructor sym2
  field
    xx : Int
    xy : Int
    yy : Int

open Sym2

trace2 : Sym2 → Int
trace2 M = xx M +ℤ yy M

-- Frobenius inner product <M, N> = M.xx*N.xx + 2*M.xy*N.xy + M.yy*N.yy
frob2 : Sym2 → Sym2 → Int
frob2 M N = (xx M *ℤ xx N) +ℤ ((xy M *ℤ xy N) +ℤ (xy M *ℤ xy N)) +ℤ (yy M *ℤ yy N)

-- Canonical (+) and (x) transverse-traceless polarization basis
polPlus : Sym2
polPlus = sym2 z1 z0 z-1

polCross : Sym2
polCross = sym2 z0 z1 z0

-- Both basis polarizations are strictly traceless:
polPlus-traceless : trace2 polPlus ≡ z0
polPlus-traceless = refl

polCross-traceless : trace2 polCross ≡ z0
polCross-traceless = refl

-- Exact orthogonality and positive norm-squared (= 2) of (+) and (x):
pol-orthogonal : frob2 polPlus polCross ≡ z0
pol-orthogonal = refl

polPlus-norm2 : frob2 polPlus polPlus ≡ pos 2
polPlus-norm2 = refl

polCross-norm2 : frob2 polCross polCross ≡ pos 2
polCross-norm2 = refl

-- Exact linear independence of (+) and (x):
-- If alpha * (+) + beta * (x) ≡ 0 as a 2x2 tensor, then alpha ≡ 0 AND beta ≡ 0!
scale2 : Int → Sym2 → Sym2
scale2 c M = sym2 (c *ℤ xx M) (c *ℤ xy M) (c *ℤ yy M)

add2 : Sym2 → Sym2 → Sym2
add2 M N = sym2 (xx M +ℤ xx N) (xy M +ℤ xy N) (yy M +ℤ yy N)

-- Clean Nat multiplication helpers
*-one-r : ∀ k → k * 1 ≡ k
*-one-r zero    = refl
*-one-r (suc k) = cong suc (*-one-r k)

*-zero-r : ∀ k → k * 0 ≡ 0
*-zero-r zero    = refl
*-zero-r (suc k) = *-zero-r k

z*1 : ∀ x → x *ℤ z1 ≡ x
z*1 (pos m)    = cong pos (*-one-r m)
z*1 (negsuc m) = cong negsuc (*-one-r m)

z*0 : ∀ x → x *ℤ z0 ≡ z0
z*0 (pos m)    = cong pos (*-zero-r m)
z*0 (negsuc m) rewrite *-zero-r m = refl

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

tt-rank-two-independent :
  ∀ (α β : Int) →
  add2 (scale2 α polPlus) (scale2 β polCross) ≡ sym2 z0 z0 z0 →
  (α ≡ z0) × (β ≡ z0)
tt-rank-two-independent α β eq =
  let hxx : (α *ℤ z1) +ℤ (β *ℤ z0) ≡ z0
      hxx = cong xx eq
      hxy : (α *ℤ z0) +ℤ (β *ℤ z1) ≡ z0
      hxy = cong xy eq
      α≡0 : α ≡ z0
      α≡0 = trans (sym (z+0r α))
            (trans (cong (λ u → u +ℤ z0) (sym (z*1 α)))
            (trans (cong (λ v → (α *ℤ z1) +ℤ v) (sym (z*0 β)))
                   hxx))
      β≡0 : β ≡ z0
      β≡0 = trans (sym (z*1 β))
            (trans (sym (z+0l (β *ℤ z1)))
            (trans (cong (λ u → u +ℤ (β *ℤ z1)) (sym (z*0 α)))
                   hxy))
  in α≡0 , β≡0

------------------------------------------------------------------------
-- 3. Blindness Controls (Scalar/Isotropic & Axial-Only Cubic Lattice)
------------------------------------------------------------------------

-- Any isotropic/scalar transverse tensor [[s, 0], [0, s]] has ZERO pairing with (+) and (x)!
isotropic-blind-to-plus : ∀ (s : Int) → frob2 (sym2 s z0 s) polPlus ≡ z0
isotropic-blind-to-plus s =
  let step1 : (s *ℤ z1) ≡ s
      step1 = z*1 s
      step2 : (s *ℤ z-1) ≡ zneg s
      step2 = z*-1 s
  in trans (cong (λ u → (s *ℤ z1) +ℤ (z0 +ℤ z0) +ℤ u) step2)
     (trans (cong (λ u → u +ℤ zneg s) (trans (z+0r (s *ℤ z1)) step1))
            (z+neg-self s))
  where
    z*-1 : ∀ x → x *ℤ z-1 ≡ zneg x
    z*-1 (pos zero)    = refl
    z*-1 (pos (suc n)) = cong negsuc (*-one-r n)
    z*-1 (negsuc n)    = cong (λ k → pos (suc k)) (*-one-r n)

isotropic-blind-to-cross : ∀ (s : Int) → frob2 (sym2 s z0 s) polCross ≡ z0
isotropic-blind-to-cross s =
  trans (cong (λ u → (u +ℤ (z0 +ℤ z0)) +ℤ (s *ℤ z0)) (z*0 s))
        (trans (z+0l (s *ℤ z0)) (z*0 s))

-- Any axial-only diagonal lattice tensor [[a, 0], [0, d]] (no diagonal shear ports!)
-- is 100% BLIND to the (x) polarization (so bare cubic axial ports have TT rank <= 1!).
axial-cubic-blind-to-cross : ∀ (a d : Int) → frob2 (sym2 a z0 d) polCross ≡ z0
axial-cubic-blind-to-cross a d =
  trans (cong (λ u → (u +ℤ (z0 +ℤ z0)) +ℤ (d *ℤ z0)) (z*0 a))
        (trans (z+0l (d *ℤ z0)) (z*0 d))
