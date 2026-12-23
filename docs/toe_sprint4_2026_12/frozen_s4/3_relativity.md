# Relativity for all matter

**Sprint 4. Frozen in turn 23. Opus 5.6.** Written in turn 1, attacked by Gemini in turns 2, 6, 10, 16, 20 and 22, corrected in turn 17. No outside physicist has checked this.

## 1. The idea

Sprint 3 had relativity for all matter only at the end of a long road, as step 11. That road needed (B). **But the laws have contained it since Sprint 2.** Clause 2a says of two viewpoints that nothing settled tells apart: a move turns one into the other, and it also keeps *what comes next, and how likely*. We had used this for the light cone only.

## 2. The proof

> **Theorem (rel).** Take two viewpoints in the empty room that differ in place, moment, direction or speed. The move between them turns the law of motion of *all* matter into itself, whatever acts on whatever.

It rests on 2a and 1b, on C, H and *moves*, and on (E).

1. By (E) nothing settled tells the two apart. So by 2a there is a move between them. It keeps the odds for "*a* now, and *b* later", for all questions *a* and *b*.
2. *Matter is included.* To ask a question in the empty room can bring forth anything. After the answer *a* the state is *a ω a*, with ω the empty state. All these together span everything there is, **as long as no sort of matter has odds zero in ω.** None has, since all alternatives of the empty room are alike (C, 2a and (E), theorem V in `frozen_s3/3_empty_room.md`).
3. So the odds for *b* later fix the law of motion completely. Both viewpoints have the same odds, so the move turns one law into the other.
4. Two moves in a row are a move, up to an inner change that touches no place and no direction. **These can be split off:**
   - Inner changes form a closed group in a finite room, so the group is compact.
   - A small move acts on this group as one of its own members does. Undo that, and the move leaves all inner changes alone.
   - What can be left is a twist: the inner phase that one gets when two moves are made in one order and in the other. In a room with a light cone (H) every such twist can be absorbed (Bargmann 1954). *In Newton's world one is left, and it is mass.*
   - One thing stays open: whether a full turn gives + or −. Step 13 needs just that.
5. The move takes what can be asked at a place to what can be asked at the moved place. Where both viewpoints can ask, they speak of the same thing (1b). So regions go to moved regions. ∎

## 3. What is put in

> For two viewpoints that move differently, clause 2a *is* Einstein's principle of relativity. We put it in.

What comes out is the rest: one top speed, the same for all (H), and that gravity obeys it, too (*cone*).

**"What comes next" carries the proof.** Here is a world that obeys all of 2a but those words. Two things pull on each other, but only below a certain energy. The empty room is the same for all, and so is every single thing. Only two things together show who moves. At any one moment all odds are alike. *(Agda: `short-list-is-not-enough`)*

**Are the words an extra item?** For viewpoints we think not. A question takes time. If "what can be told apart" means by *any* question, also "first *a*, and later *b*", then what comes next is in it already. This does not make the clause weaker or cheaper.

It holds only where nothing settled tells the two apart. A world with an ether obeys 2a, and breaks (E).

## 4. How nearly

**In a finite room this cannot be exact.** A boost stretches shifts. In a finite room the sum of all squares cannot change, so there are no exact boosts *(Agda `S4_HalfTurn: no-stretch`; known, Goheer, Kleban and Susskind 2002)*.

**What is needed.** *Cone* needs that viewpoints that move differently are alike to better than ℓ/*a*, for things of size *a*. **For one metre that is 10⁻³⁵.** In Sprint 3 the light cone needed much less. So a reader can say: *you have paid for (B) with a sharper 2a.* As a description, that is fair.

| Room | Misfit of moving viewpoints |
|---|---|
| Without forces, smooth lump, 6, 12, 18, 24 least lengths wide | 2 × 10⁻², 2 × 10⁻⁴, 8 × 10⁻⁷, 4 × 10⁻⁹ |
| Two things, and a pull between them | Falls just as fast |
| Forces at every place | **Not built** |

**With forces there is a known danger.** A smallest length that knows who is at rest leaks into long waves. Each kind of thing then gets a top speed of its own, off by a share of order *g*²/24π², however long the waves are (Collins and others 2004, calculated by Gemini). That is one number for each kind, and it has to be set right. After that (ℓ/*a*)² is left, 5 × 10⁻⁷¹ for one metre. **The laws say that it is so. They do not say how.**

**Counted in bits** a boost goes wrong for a large share of everything there is, 1 − e^(−3 × push), all of it in the finest waves when there are no forces. *Edge* can bear that, since it only needs that not *all* bits of the room are lost.

## 5. What it makes unnecessary

| Old step | What it said | Now |
|---|---|---|
| 11 | Relativity for all matter, for every region | This is *rel* |
| 10 | Two boosts make a rotation | Part of *rel*: moves in a row are a move |
| 8 | *E*² = *m*² + *p*², one top speed | From *rel*, H and step 6. By *rel* the number *E*² − *p*² is the same for all viewpoints. By step 6 it is not negative |

One sentence of steps 10 and 11 is not in *rel*: the flow of a flat side is the boost along it. It is the row *flow*, on page 5.

## 6. Where it can break

1. **Section 4.** This is the weakest point of the whole chain, with the meaning of "open".
2. **2a.** Whoever takes "what comes next" off its list loses *rel*, and H as well.
3. **(E).** A world with an ether that shows only in gravity obeys everything else.

## References
- V. Bargmann (1954). *From memory*
- N. Goheer, M. Kleban, L. Susskind (2002), [arXiv:hep-th/0212209](https://arxiv.org/abs/hep-th/0212209)
- J. Collins and others (2004), [arXiv:gr-qc/0403053](https://arxiv.org/abs/gr-qc/0403053). *From a search summary*

Checks: `s4_t001_moves_act_on_everything.py`, `s4_t003_no_collisions.py`, `s4_t017_second_hostile_reading.py`, `S4_EverythingMoves.agda`, `S4_HalfTurn.agda`.
