# Big questions, and a cut of any width: the proofs

**Sprint 3, written in turn 7, frozen in turn 27. Opus 5.6.** Corrected in turn 9. Attacked by Gemini in turn 8 and held. One wrong source is corrected in section 3. *Finite reach* (0d) is no longer a clause: it follows from arrow H.

Checks: `verification/probes_opus/s3_t007_big_questions.py` (16/16) and `proofs/agda/Opus/S3_BigQuestions.agda`. Names of steps are those of `1_chain.md`.

*Scores and lists of conditions on this page are those of its own turn. The final ones are in `1_chain.md`.*

Two conditions about matter are the target:
- **(k)** *What can be measured in a region can be put together from small parts of it.*
- **(x)** *Near a cut matter behaves like fields down to the blur.*

## 1. (k) was more than we needed

(k) is named in steps 9, 10 and 13. All they need from it is this:

> **Reach.** From any half space, and from any cone, the empty state reaches everything. In other words: no state is out of reach if one may ask everything that can be asked there.

**Theorem R.** *Reach* follows from
- **finite reach:** every question is asked somewhere, within some finite distance (0c, 0d, 0e),
- **places are alike,** and shifts leave the empty state alone (H, (E)),
- **energy is never negative,** however one moves (6, 8).

**Proof.** Let S be a half space or a cone. Suppose some state is out of reach from S.
1. Take the part of S that lies a bit further in. Questions asked there can be shifted a little and still lie in S. For such small shifts, the state gives zero.
2. Energy is never negative. So these numbers are the edge of a smooth function that is fixed by any small piece of it. Zero for small shifts means zero for all shifts.
3. **S holds balls of any size.** So every question can be shifted into S, whatever its size.
4. Hence the state gives zero for every question, and there is no such state. ∎ *(Agda: `reaches-all`)*

This is the classical proof by Reeh and Schlieder, with one change. They use that large regions are made of small ones. We use that a cone has room for large questions. **So it does not matter whether questions have small parts.**

**The test.** The script uses questions of a fixed size that cannot be divided. Asked on one side only, they reach the same question on the other side: 0.7 percent is missed close to the cut, and more further away. The finer one combines them, the less is missed. *Without positive energy, nothing is reached at all.*

## 2. The three steps without (k)

**Step 10, line 5.** There (k) stood behind this sentence: "what disturbs nobody beyond the cut belongs to this side". With *reach* it follows from a theorem of Takesaki. The two sides have opposite generators (step 5). What belongs to one side is a part of what disturbs nobody on the other, it is kept by the same generator, and it reaches everything. Then it is all of it.

**Steps 9 and 13.** They rest on the theorem of Guido and Longo (1995). A helper read its hypotheses for me:
- It does **not** assume that large regions are made of small ones.
- It assumes *reach* for cones, not for balls. The authors note that it can fail for balls.
- That nothing is missing between a region and its outside is *derived* there, not assumed.

**Regions of any shape.** What can be asked in a region is what disturbs nobody outside it. If the convex regions outside move as they should, then so does the region *(Agda: `moved-too`)*. So step 11 needs no small parts either.

**Rings.** Gemini is right that a ring can hold a loop that is not made of small loops. The script finds exactly one. So (k) is false for rings. But no step uses rings as building blocks. And the ring lies in a ball, where the same loop *is* made of small ones.

**Two further gains**
- Taken literally, (k) clashes with our own result that a cut has a least width. There are no arbitrarily small questions. Now this does not matter.
- Gemini's idea to do step 10 with scattering only is not needed.

**So (k) goes,** for all 11 results.

## 3. (x) carried one arrow only

(x) was used in arrow M alone: *a cut has a least width.* And M was used in step 5 alone.

**Step 5 does not need it.** In Sprint 1, sharp bends in time could be a problem, and the least width removed them. Since turn 11 of Sprint 2 step 5 rests on theorem G, and the bends are gone. What is left is one remark: *the width does no harm if the experiment is much larger.* That is (L). If there were no width at all, step 5 would be exact.

**So M is a side result now.** (x) falls from 17 arrows to one.

**And M can do without it, if it says a little less.**

> **M.** *There is a least distance from a cut. Closer than that, things cannot be pinned down at the natural cost.*

*The natural cost* is what quantum theory asks for: to pin a thing down within a distance *r* takes energy of about 1/*r*.

**Proof.** At distance *r* from the edge, a thing with energy *k*/*r* costs the edge 2π*k* (step 7). This is the same at every *r*. So each cell of size *r* at distance *r* is open by at least log(1 + e^(−2π*k*)), since nothing is preferred. There are area/*r*² such cells, and halving *r* gives four times as many. But the price of the edge is finite (J). So it has to stop somewhere. ∎

*The check:* for a field, each halving adds the same openness, (ln 2)/6 in one dimension. The rough count above is always below that.

**What is lost.** M no longer says that matter close to the cut behaves like fields, nor how wide the cut is. If things were harder to pin down near the cut, a cut could be as sharp as one likes, at a finite price. The laws do not exclude it.

## 4. The new rows

| Id | Laws | Rests on | Conditions |
|---|---|---|---|
| 5 | | C G H P | (L) (w) |
| M, weaker | 2a 2c | C J 7 *(corrected in turn 9)* | |
| **reach** (theorem R, new) | 0c 0d 0e | C H 6 8 | (E) |
| 10 | | as before, and *reach* | (L) |
| 9, 13 | | as before, and *reach* | (p) |

**7 conditions:** (E), (L), (w), (m), (p), (a) and (n). With 15 clauses that makes **22**.

| Condition | Arrows, of 38 | Kind |
|---|---|---|
| (E) nothing is settled in empty space | 28 | Claim about the world |
| (L) sizes are very different | 28 | Fact about sizes |
| (w) weak gravity | 19 | Approximation |
| (m) things fly apart if left alone | 16 | Claim about matter |
| (p) the charge has no long-range field | 3 | Restricts the result |
| (a) a force of very long range looks like one without end | 1 | Not proved by anyone |
| (n) no closed world comes loose from a shrinking hole | 1 | Claim about the world |

*(38 arrows, because three helping results now have rows of their own, and step 18 has two halves.)*

## 5. Where it can break

1. **Step 2 of theorem R needs positive energy for every state of motion.** Steps 6 and 8 give this, nearly. In a finite room there is no exactly smooth function, only one up to tiny errors. This is the known seam.
2. **"Everything together" must reach everything.** That is, the empty state must not leave out a whole part of the world. It follows from (E), as in theorem V.
3. **The theorem of Takesaki** is used for idealized sides without a width.
4. **Line 3 of steps 9 and 13** uses balls. I read it again, and it needs only that one ball lies inside another, not that balls are made of small parts. *This is the place to attack.*

## References
- H. Reeh, S. Schlieder (1961). M. Takesaki (1972), on conditional expectations. **From memory**
- D. Guido, R. Longo, *An algebraic spin and statistics theorem*, [arXiv:funct-an/9406005](https://arxiv.org/abs/funct-an/9406005). A helper read the first two thirds word for word and the rest as a summary
