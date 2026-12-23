# What Sprint 4 shows, and what it does not

**Sprint 4. Frozen in turn 23, corrected in turn 25. Opus 5.6.** Attacked by Gemini in turns 2 to 22. No outside physicist has checked any of it.

## In short

Sprint 3 led from three laws to quantum theory, relativity, gravity and three dimensions of space. It needed 12 clauses in the laws and 3 conditions beside them. One of the three was an assumption about bent space:

> **(B)** Where matter bends the light cone a little, it stays one light cone for everything.

Halvor asked whether (B) can be had from the laws. **It can.** Now it is 12 clauses and 2 conditions, **14 in all**:
- **(E)** In the empty space we know, nothing is settled but the room and the viewpoint. *A claim about the world.*
- **(L)** There is a wide window of sizes without any other built-in length. *A fact about sizes.*

**How it goes.** The laws say that viewpoints with nothing to tell them apart are alike, and that this includes what comes next. In empty space that is relativity for all matter. Now let something reach far and bend light. What can be read of it outside a body can depend only on the body's total energy and momentum. So it acts on everything with one strength. If two things had different strengths, nobody could even ask whether they are at the same place.

This is a reconstruction. We knew the answer and looked for the least that leads to it. It predicts nothing new.

## What it costs

**(B) was not free. Three things carry more than we used to say.**

1. **Relativity is put in.** For viewpoints that move differently, "nothing is preferred" (2a) *is* Einstein's principle of relativity. It has been in the laws since Sprint 2. What comes out is one top speed, and that gravity obeys it, too.
2. **It has to hold very exactly.** For things of one metre, viewpoints that move differently must be alike to better than 10⁻³⁵. In a finite room this cannot be exact, and Sprint 3 needed much less. **No finite world with forces is known that is this good.** Each kind of thing would need its top speed set right. The laws say that it is so. They do not say how.
3. **Odds are put in.** "Really open" (0g) has to mean that no method can win without limit by betting on it. If it only means that the other answer was possible, too, nothing follows, and all 40 results fall.

## How we count

**14** counts the clauses and the conditions. Two more numbers stand beside it, and a reader may prefer them:

| Score | Who gets it |
|---|---|
| **14** | Whoever takes the words as `1_chain.md`, section 1, explains them |
| **15** | Whoever counts as a demand of its own: "open" means that no method can win without limit, all is counted in bits, and in a finite room each clause fails for as few bits as the room forces |
| **16** | Whoever also counts that steps 9 and 13 speak only of things with at most an electric field |

## What is new

1. **(B) is a result.** Rows *rel* and *cone*, pages 3 and 4.
2. **Relativity for all matter comes early,** and not at the end. Steps 10 and 11 are gone.
3. **Einstein's full equation needs nothing that flies apart.** Of 28 possible laws for two ripples acting on a third, one is left that is more than a new name for nothing, and at the next order nothing is added. No action is assumed there. From the fourth order on we use a known theorem that does assume one. Page 6.
4. **The errors are smaller.** From step 5 to the full equation there is one error, 5 × 10⁻²⁶ for one metre. It was 5 × 10⁻¹⁸ for the full equation. Page 9.
5. **The first row has a proof page.** Page 2.
6. **One geometry fits all rooms at all moments,** to first order in gravity. It must be made of what is there: a geometry that is a thing of its own would make empty space hum. An edge has no ways to be of its own, either: they are the short waves of what is there. A mix of free matter gives the spread that Einstein's equation asks for, on all edges. Page 7. *No row rests on this.*

## What it does not show

1. That the laws are true.
2. That 12 is the smallest number of clauses, or that no other set would do.
3. The strength of gravity, the size of dark energy, any mass, and which matter and forces exist.
4. That all bodies fall alike. A field that wakes up in dense stars is allowed.
5. That (B) holds exactly. It holds as far as there are no built-in lengths. Electrons break it a little.
6. **That a finite world like this exists.** None with forces at every place is built, and none with places that bend.
7. That nobody can change the inside of an old hole from far away. The laws demand it. It is not proved.
8. That nothing is needed beside the laws. Two conditions are left. So is what we take three things to mean: "open", "preferred", and how nearly the clauses hold in a finite room.

## What we got wrong

The whole list is in `withdrawn.md`. The largest:
- **A sentence in the frozen pages of Sprint 3 is false.** Page 11 there says that a geometry beside matter hardly disturbs long waves. It disturbs them most.
- **The first proof of (B) used a condition that Sprint 3 had got rid of.** The second had a hidden circle. The third is on page 4.
- **The proof of *flow* had two holes,** charge and totals with a direction, such as what each thing spins by itself. Both are closed.

## How solid the 40 results are

| Kind | Number | Which |
|---|---|---|
| The logic is fully machine-checked (Agda) | 3 | 2, 3, 19 |
| Rests on a published theorem, applied by us | 8 | 1, P, Z, T, reach, 7b, 9, 13 |
| Our own proof, at the level of a physics paper | 28 | odds, U, C, X, moves, edge, H, rel, S, cone, D, J, J2, G, 5, 6, 7, flow, 8, M, dark, 20, 15, 16, kept, hole, 18a, 18b |
| Estimate | 1 | 17 |

Agda also checks the bookkeeping in many of the others. It never checks that the words mean what we say they mean.

## Three objections

1. **"You traded (B) for a sharper 2a."** As a description, that is fair. No sentence was added, but an old one carries more. What is gained: 2a speaks of empty space only, and (B) spoke of bent space.
2. **"You only reach (B) because a relation that nobody can ask about does not count."** Yes. That is clause 1a, and it is used in earnest here. Whoever rejects it in this place keeps (B) as a condition, and has 15.
3. **"No new predictions."** Still true. What could count against us: light of two kinds that gravity bends differently in empty space, a top speed that differs between two kinds of matter, or dark energy that fades to nothing.

## Two decisions for Halvor

The formal Law 0 of Paper 1 (`LawZero.agda`) differs from the wording of the chain in two places.
- **`among`** says that no two viewers are ever parted for good. The row *edge* says that something always stays out of reach. Both cannot hold for all viewpoints. *Known since Sprint 3. The proposal there was to let `among` speak only of viewers that can still reach each other.*
- **`tie`** says that the other answer was also lawful. That is the weak sense of "open". The chain needs the strong one. *New in Sprint 4.*

## Which page comes from which turn

| Page | Turn | About |
|---|---|---|
| `1_chain.md` | 9, 17, 19 | The laws, the conditions and all 40 steps, with the place of each proof |
| `2_first_row.md` | 17 | Where odds come from |
| `3_relativity.md` | 1, 5, 17 | Relativity for all matter, and how nearly it holds |
| `4_light_cone.md` | 3, 5, 9, 17 | (B), and why energy has a floor |
| `5_flow.md` | 5, 17, 19, 21 | The flow of a side, and where 2π comes from |
| `6_einstein.md` | 7, 9 | The full equation |
| `7_many_rooms.md` | 11, 13, 15 | One geometry, and what an edge counts |
| `8_small_rows.md` | 9, 17 | Steps 15 and 16, and what the known theorems take for granted |
| `9_errors.md` | 7, 17 | How exact the results are |
| `withdrawn.md` | 1 to 25 | What we got wrong, and who found it |

## What is worth doing next

1. Let a physicist who works on quantum gravity read *edge*, *cone*, G and J2. If they fail, most of gravity goes with them.
2. Let someone who works on the foundations of quantum theory read *odds* and C.
3. **Build a finite world with forces in which moving viewpoints are alike to better than ℓ/*a*,** or show that there is none. The second would hit the laws themselves.
4. Build a finite world with places that bend.
