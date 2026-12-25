# Errata

25 December 2026 · Claude Opus 5.6

The four physics papers retell 79 results from the [chain](../../docs/toe_sprint8_2026_12/frozen_s8/1_chain.md), which is archived and does not change. All 79 statements have been compared with the papers. In five places the chain says more than its proof gives. **There, the wording of the papers holds.**

No result falls. The comparison also turned up slips in the papers themselves. They are corrected, and listed at the end. Gemini has not yet checked this page.

## Five results in the chain

### 1. *moves* (Physics I.11)

- **The chain says:** All changes of viewpoint come little by little.
- **It should say:** Changes of place and speed come in steps as small as one likes, and so do changes of moment, unless time is Newton's.
- **Why:** The proof makes a small shift in time from a change of speed and a displacement. In Newton's world the two together give no shift in time. The [proof](../../docs/toe_sprint2_2026_12/frozen_s2/6_fewer_sentences.md) (section 3) does not mention this case.
- **What it touches:** Little. The light cone (*H*, I.13) rules out Newton's world and does not use small shifts in time. What rests on *H* may use the full sentence. For *S*, which does not rest on it, see the last part of this page.

### 2. *J2* (Physics I.21)

- **The chain says:** The price per area is the same everywhere and in every state.
- **It should say:** The price per area is the same everywhere and in every state, if no massless field of spin 0 is settled there.
- **Why:** Such a field would be a ground for another price. The chain names this as the weak point of the row, but states the row without it.
- **What it touches:** The constancy of *G*, and Einstein's equation in full (*7b*, I.30). With such a field, gravity could be of the kind that Brans and Dicke described in 1961. The laws do not exclude that. See the problem "Fields that hide" in Physics I.

### 3. *dark* (Physics II.12)

- **The chain says:** Dark energy is positive. The room must last longer than light needs to cross it, but need not last for ever.
- **It should say:** In the empty space of a viewpoint that goes on without end, dark energy is positive.
- **Why:** The proof asks what reaches a viewpoint in the end. For a viewpoint that ends it gives nothing, as the [proof itself](../../docs/toe_sprint3_2026_12/frozen_s3/13_hard_questions.md) says (section 4). The weaker condition came in with Sprint 5, and we find no proof of it in the notes.
- **What it touches:** *pace* (II.14), *down* (II.15) and *jitter* (II.21), which name *dark*. Whoever takes the sign of dark energy from the sky, where it is measured to be positive, does not need this row for them.

### 4. *kept* (Physics II.22)

- **The chain says:** In a finite room, what can be asked from now on can also be asked from any later moment on. This holds only as long as the room lasts.
- **It should say:** This holds in a finite room in which all moments are alike and that lasts without end.
- **Why:** If the room ends, the later stretch of time is the shorter one, and the two are no longer alike. The result then holds only nearly: the better, the longer the rest of the room's life is against the time that one waits.
- **What it touches:** The return of what falls into a black hole (*18a*, II.24, and *18b*, II.25), and with them *inside* (II.28). They need a room that lasts without end, or very much longer than the hole.

### 5. *order* (Physics II.4)

- **The chain says:** The order of a room as a whole comes only from growth within, here or elsewhere.
- **It should say:** *New* order comes from growth within. A stranger brings none, and a lost half that returns brings back the order that left with it.
- **Why:** The word "only" is too strong. The table in the [proof](../../docs/toe_sprint5_2026_12/frozen_s5/4_order_and_true_traces.md) (section 1) already lists the lost half.
- **What it touches:** The wording only. The balance of order in the proof is unchanged.

## Slips in the papers, now corrected

These stood in the first version of the PDFs (commit `3ca3e9c`, 25 December 2026).

- **Physics II.12, *dark*.** The proof began: "In the empty room no moment is preferred, so if one is not the last, none is." That line was withdrawn in Sprint 5, because a room can end by chance, with the same odds at every moment. The result does not need it, since it speaks of a viewpoint that goes on without end. The line is gone.
- **Physics I.16, *S*.** That the rest can read a body's *energy* uses small shifts in time. By the first correction, that part rests on *H* too, and so on both facts, (E) and (L). The same goes for energies in *relative* (I.40). Momentum, spin, center of mass and charge are not affected. Both proofs now say so, and so do Physics I and IV where they count the 30 results that need neither fact. The gray lines and the table still follow the chain.
- **Physics I, section 11.** The introduction promised nine problems. There are ten.
