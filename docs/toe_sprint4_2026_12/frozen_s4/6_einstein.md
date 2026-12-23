# Einstein's equation in full, without anything flying apart

**Sprint 4. Frozen in turn 23, corrected in turn 25. Opus 5.6.** Written in turns 7 and 9, attacked by Gemini in turns 8, 10, 18, 20 and 22. No outside physicist has checked this.

## 1. Why a new proof

The proof in `frozen_s3/3_empty_room.md` let ripples meet and fly apart in endless space (Weinberg 1965). In a finite room that is only nearly possible. It gave the worst error in the whole chain, 5 × 10⁻¹⁸ for one metre. The new proof asks only what happens at each place.

## 2. The proof

> **Theorem 7b.** At all distances much longer than any built-in length, the full law of gravity is Einstein's equation, with *G* = 1/(4ℏη) and dark energy.

It rests on 7, *rel*, *cone*, C, J2 and P, on 1a and 2c, and on (L).

**1. Ripples.** By 7 empty space carries ripples without mass that swing in two ways. By *cone* they act on everything with one strength *f*.

**2. Ripples act on ripples, with the same strength.** Matter feels them, so *f* is not zero, and *f* × (*f* − *g*) = 0 gives *g* = *f* (`4_light_cone.md`, section 4).

**3. What the law can look like.** Two ripples act on a third. The law is a sum over places (P, 2c), it has two slopes and no length (L). **No action is assumed here or in line 4.** Two things are demanded:
- *Energy is kept.* The equation of first order can only be solved then.
- *A ripple that is only a relabelling sets nothing off.* By *cone* everything feels ripples in the same way, so nobody can tell such a ripple from none (1a). If it met another ripple and made a real one, somebody could.

**4. Only one law is left.** All numbers count *independent* equations.

| | Equations that differ | Other names for nothing | Pass the first demand | Pass both |
|---|---|---|---|---|
| Two ripples on a third | 28 | 4 | 6 | **5: the names, and Einstein's** |
| The same, telling left from right | 8 | 0 | 1 | **0** |
| Three ripples on a fourth, once the order before is Einstein's | 97 | 7 | 8 | **7: the names only** |

The first demand alone is not enough. One more equation keeps energy: two slopes on a product of two ripples, tied together by two mirror tensors. In it relabelled ripples make real ones.

**5. All higher orders.** By the second demand the relabellings survive, and they join in the way changes of coordinates do. An equation that respects all changes of coordinates, has two slopes and keeps energy is Einstein's, with a number for dark energy. This is Lovelock's theorem in four dimensions (1971). It is about equations, not actions. *The step "in the way changes of coordinates do, at every order" is Wald's (1986), and he has an action there. We have checked it at third order only.*

**6. The numbers.** Step 7 gives *G*, and by J2 it is the same everywhere. ∎

## 3. A second road, with an action

If averages obey Hamilton's equations, there is an action. Then one can count laws instead of equations: 14 laws in which two ripples act on a third without a length, 5 consistent ones, 4 of them other names. One is left, Einstein's. All higher orders follow from a known theorem (Boulanger, Damour, Gualtieri and Henneaux 2001). It does not use scattering. This road needs odds that are never negative, and that is C.

## 4. With a plain number as well

As in the theory of Brans and Dicke. Four ways to act were counted, and only two are more than names: ripples act on the number, and its energy acts on ripples. Both strengths are the *f* of *cone*.
- *If the number acts on everything alike,* the price of area, measured with matter, changes from place to place. J2 forbids that.
- *If it acts differently on different things,* it changes their masses. **This stays possible, as in Sprint 3.** It counts as matter, and Einstein's equation holds with it as a source. The light cone stays one.

**Several kinds of ripples.** By *cone* only one mixture acts on matter. The others would be a kind of matter. As such they weigh, with the same *f*.

## 5. Where it can break

1. **Fourth order and up** rests on known theorems, one of them with an action. So the full equation is free of that assumption only up to three ripples on a fourth. An action is there if averages obey Hamilton's equations, which holds for ripples with many quanta.
2. **The second demand** stands on *cone*, which is a result of first order.
3. **It is a series in the strength of gravity.** That the sum describes a star or a hole is the usual view and not a proof.

## References
- D. Lovelock (1971, 1972), see [Lovelock's theorem](https://en.wikipedia.org/wiki/Lovelock%27s_theorem). *From a search summary*
- R. Wald, *Spin-two fields and general covariance*, [Physical Review D 33, 3613](https://link.aps.org/doi/10.1103/PhysRevD.33.3613) (1986). *From a search summary*
- N. Boulanger, T. Damour, L. Gualtieri, M. Henneaux (2001), [arXiv:hep-th/0007220](https://arxiv.org/abs/hep-th/0007220). *From a search summary*
- C. Barceló, R. Carballo-Rubio, L. Garay, [arXiv:1401.2941](https://arxiv.org/abs/1401.2941): relabellings that keep volume give the same equation, with dark energy as a free constant. *From a search summary*

Checks: `s4_t007_einstein_without_scattering.py`, `s4_t009_a_hostile_reading.py`. Gemini's: `s4_toe_t008`. There is no Agda for this page but `S3_EmptyRoom.agda`: the core is a calculation with many numbers and not a piece of logic.
