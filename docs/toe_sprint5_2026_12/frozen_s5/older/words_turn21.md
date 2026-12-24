# Hidden words: what someone must be able to do

**Sprint 5, turn 21. Opus 5.6. DRAFT.** No outside physicist has checked any of this. Script: `verification/probes_opus/s5_t021_hidden_words.py` (7/7).

In turn 19 the words "that can be carried out" turned out to hide a clause. This page looks for more of the kind. All 42 pages of proof from Sprints 1 to 4 were searched for words for something that *someone does.*

## 1. The words and what gives them

| Word | Where it carries weight | What gives it | Hidden until now? |
|---|---|---|---|
| *bet* | *odds* | 0h: an account of what one has | **Yes** (turn 19) |
| *try* | *odds*, *C*: "a difference *d* takes about 1/*d*² tries" | 0h gives blank places, 2a makes them alike. **But only so many** (section 3) | **Yes** |
| *yesterday* | *1*: "that today depends on yesterday at all" | **0h** (section 2, found by Gemini) | It was named, not grounded |
| *clock* | *G*: the viewpoint's own clock must be settled over a wide range | A clock is an account of moments: 0h. That there is a viewpoint with something settled is in (E) | **Yes,** half |
| *coin* | *odds*, *C*: throw a coin and forget it | 0g: something open. 2c: it shares nothing with the rest | No |
| *compare* | *3*, *S*, *cone* | 1b, and an account on both sides (0h). Most times it only means "seen next to" | No |
| *record* | *3*, *19*, *18b* | 0h | No |
| *message* | *U*, *H* | Nobody has to send anything. "Can have reached" is about what is open (2b) | No |
| *patient* | 1a: "some viewpoint could tell, however large, skilled and patient" | 2b. **But no viewpoint can be more patient than its room allows** (section 3) | **Yes** |

**Every hidden demand is met by 0h, 2a and 2b.** No new clause is needed.

## 2. Yesterday and today

Row *1* says that nothing is lost. The theorem behind it (Davies) leaves two kinds of steps: those that lose nothing, and *the constant step,* which gives the same state whatever there was before. Since Sprint 2 the weakest point of row *1* has been: *that today depends on yesterday at all.*

> **0h closes this** (Gemini, turn 20). After a constant step no trace tells of anything before it. All traces are at chance. But somewhere there is a true trace. So not all steps are constant. And by 2a there is one rule for all steps. So no step is.

One constant step among many is enough to wipe out everything before it. In the script the odds of the start go from 1 to 1/6, which is chance among six.

*What is left as the weakest point of row 1:* that there is one rule for all steps. This is 2a.

## 3. How often can one try?

> **Theorem 17.** A room that can hold *N* bits can settle at most *N* fair yes-or-no answers. So odds are never sharper than about 1/(3√*N*).

*Proof.* Nothing is lost (row *1*). So two different rows of answers leave the room in two different ways, *also when the answers are forgotten.* There are 2^*n* rows of *n* answers, and 2^*N* ways *(Agda `S5_Beginning: never-smaller`)*. So *n* ≤ *N*. And to tell odds of ½ + *d* from ½ − *d* takes about 0.1/*d*² tries. ∎ It rests on C and row 1.

- **This binds before theorem 16 does.** To count *N* tries takes only log *N* bits.
- **In our last room** *N* is about 3 × 10¹²². So odds are never sharper than about 2 × 10⁻⁶².
- **By J this is about 1/6 × (Planck length) / (radius of the room).** That is the same size as the blur of a finite room, which limits how alike moving viewpoints can be (*rel*, *cone*). So "how nearly" the clauses hold has one source: *a finite room can settle only so many answers.*

*A way round, in part:* to use one and the same thing many times, without settling the answers in between. Then the error falls like 1/(number of uses), and what binds is time. In a room of our age that gives about the same number. I have not looked at it closely.

*Before us:* Banks, Fischler and others have said that in a room with dark energy no measurement can be sharp without limit. *From memory.*

## 4. W6 made tighter

*An objection:* if nobody can tell that the answers swing, then by 1a they do not swing, and W6 is just a world with odds one half.

*Gemini's answer:* without an account nobody can tell one half from nine tenths either. By 1a **all** odds between 0 and 1 then fall together. So it is not that W6 has other odds. There are none.

## 5. Where it can break

1. **The search finds words, not thoughts.** A demand that is hidden without any of these words is not found.
2. **"One rule for all steps"** is read out of 2a. A world whose rule changes in a settled way would need a ground for each change.
3. **Theorem 17** counts settled answers. See the way round above.
