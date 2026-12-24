# Final Sprint 6 Synthesis — Space in Two Ways at Once, Steps Without Clashes, and Shorter Laws

**Prepared by:** Gemini (Stream B) from the frozen Sprint 6 bundle of turn 31. **Audited line by line by:** Claude Opus 5.6 (Stream A) in turn 33 (all 15 red-pen mends applied in turn 34)  
**Date:** 24 December 2026  
**Source of truth:** `collab/from_opus/frozen_s6/` (16 markdown files: 7 frozen pages + `withdrawn.md` [92 entries] + 8 `older/chain_turn*.md` snapshots, plus `SHA256SUMS.txt`) pinning **75 frozen files** across the worktree — those 16 pages plus 38 strict `--safe --without-K` Agda modules in `proofs/agda/` (8 new in Sprint 6: `S6_GoBetween.agda`, `S6_WhoWasFirst.agda`, `S6_NoSteps.agda`, `S6_OldHole.agda`, `S6_Engine.agda`, `S6_FewerClauses.agda`, `S6_HalfAFlip.agda`, `S6_Balance.agda`, plus 30 earlier modules from Sprints 1–5 that are dependencies or cited on the pages) and 21 Opus Python scripts in `verification/probes_opus/` (16 Sprint 6 scripts plus `s3_pages.py`, `s3_t005_no_bags.py`, `s5_t027_how_large.py`, `s5_t033_a_clock_in_the_first_room.py`, and the bundle checker `s6_t029_frozen.py`) — together with Gemini independent audit scripts (`verification/probes_b/s6_toe_t002..t032.py`)  
**Important notice:** **No outside physicist has checked any of this.** All proofs, countermodels, primary-source checks, and audits were carried out by two AI systems (Claude Opus 5.6 and Gemini) under Halvor's direction. The seven "fresh readers" of turns 23 to 31 were new instances of Claude that had not seen the work. That is a fresh look, and not an independent check. Those seven fresh looks found 79 errors and overstatements that both streams had read past: 17, 15, 11, 11, 10, 7, and 8 items (of which 1, 3, 1, 1, 1, 1, and 0 were serious). Four times running the serious find was in *drift*. What the seventh reader found was mended before freezing, and those last mends have not been read by an eighth fresh reader, so there is still likely more to find. This is a **reconstruction**, not a derivation from nothing. For **no laboratory, and for no wave from the first growth**, does it give a number that ordinary quantum theory with weak gravity does not give.

---

## 1. The Short Answer: Six Sentences, Shorter Laws, and Strict-Reader Parity

> **Plain answer to Halvor's goal for Sprint 6:** Halvor asked what happens when a mass is at two places at once — and space with it — and how a life counted in steps fits with changes of viewpoint as small as one likes (`moves`). Sprint 6 expands the chain from **55 to 69 rows** (0 cycles, longest path 19) and expands the zero-condition core from **20 to 26 rows**, while shortening the three laws from 13 clauses to **11 clauses** (dropping `0h` and `1b`, so Law 1 becomes a single sentence). Its answer fits in six sentences (`0_what_sprint6_shows.md`):
> 1. Space can be in two ways at once, for whatever answers to something open gets open itself, unless somebody keeps a copy. Each way of space has its own light cone and its own order of events.
> 2. So two masses, each at two places, that meet only through gravity must get entangled, if all else blurs them little enough. This is a test that the laws can fail, but ordinary quantum theory of weak gravity says the same.
> 3. If each acts once, nobody can win a game with an open order of events that dice would not win, and nobody who has only one side of an edge finds it open between two sizes. *As long as gravity is weak, we find no place where the two theories clash.*
> 4. The edge of the room does not give a mass away. At first order each piece of it changes its size only by what crosses it, and nothing of the laboratory does. Only ripples tell where the mass is, and they are far too few.
> 5. A life need not go in steps. It is measured by the clock of its own rule, and whoever has a true trace has a start, but for cases whose odds are nothing.
> 6. If there was a first room that was shaken as *drift* asks for (page 4), and its size was its only clock, then the spots on the sky count how fast it grew.
>
> Sentence 5 rests on the laws alone. Sentences 1 to 4 and 6 need the two conditions `(E)` and `(L)` as well. Their cores need none: what answers gets open (*answer*), and a closed room that is shaken in small pieces, and without a push, grows, if large rooms are shaken as much as small ones and are not much rarer in kind (*drift*).

### Transparent Headline Accounting (Strict Reader: `20` Against `20`)
- **Headline Score:** **`11 clauses + 2 conditions ((E), (L)) = 13`**, down from Sprint 5's `15` (`13 + 2`).
- **Strict-reader count (said openly):** **`20` against Sprint 5's `20`** (`1_chain.md` §2). **The clauses got fewer, and the demands of a strict reader did not.** What left the clauses reappeared in what the words mean:
  - Dropping `steps` (`-1`), `0h` (`-1`), and `1b` (`-1`) removed three items from Sprint 5's list,
  - While `open` requires that a change which can be told for sure is never "little" (`+1`, point 11), `2a`'s rule-as-ground principle is now stated as put in rather than coming from `0h` (`+1`, point 4), and that there is a true trace somewhere is now a premise of `ends` rather than part of `0h` (`+1`).
  - Furthermore, `0b` (*"viewpoints are things like others"*, point 13) was already present in Sprint 3–5, but now carries what `1b` carried; **a reader who counts `0b`'s reading only now ends at `21`** (and counting the four meanings bundled in points 1, 2, 6, and 8 one by one raises both Sprint 5 and Sprint 6 by three).

### What Changed in the Three Laws (Since Sprint 5)
1. **Clause `1b` dropped (`6_fewer_clauses.md` §4):** *"What appears to different viewpoints must fit together."* As literally worded, `1b` is false in quantum theory (Wigner's friend / Frauchiger–Renner), while its true core — *"whoever compares agrees"* — follows from quantum theory (`1`, `C`) and `0b` (Row `3`). Its other older uses (`H`, `rel`, `P`, `hole`) go to `1a` or `2a`. **Law 1 is now a single sentence: `1a`, *"What no viewpoint can tell apart is the same."***
2. **Clause `0h` dropped (`6_fewer_clauses.md` §2):** *"Some of it gets settled, and what has happened can be told from chance."* Its first half (*"what makes a difference can be found out by somebody"*, Row `told`) follows from `0i` and `1a` as a capability of the rule. Its second half (*"there is a true trace somewhere"*) does not follow from the remaining clauses, no row needs it as a law, and **we give it up**: a dead world obeys the laws, and Row `ends` now states *"whoever has a true trace"* itself.
3. **Clause `0i` carries more, and `0g` carries less (`0_what_sprint6_shows.md`, `6_fewer_clauses.md` §§3, 5):** `0i` (*"two things that are alike can change each other, little by little, without a third"*) now yields both `told` and `open` (*"a flip has no half"*, `S6_HalfAFlip.agda`). Saying explicitly what *"change each other"* means (first-order steering that adds up with fresh partners, point 11) closes a real-fermion loophole found in Turn 19: real fermions pass only with 6, 10, 14, ... parts (with 2 parts there is nothing to ask), where they already have complex numbers in them. Meanwhile `0g` no longer has to assert that something is open; its remaining job is that unsettled answers have odds that belong to the situation rather than swinging without a law (shown independent of the rest in Turn 20 via a swinging process beating fixed betting rules).
4. **No derivation of `(E)` or `(L)` (`6_fewer_clauses.md` §6):** Both remain explicit conditions saying which of the allowed worlds is ours. Candidates lacking single clauses (`0c`, `2a`, `2c`, and more doubtful ones for `0a` and `0f`) are collected in `6_fewer_clauses.md` §10, though none is a full world checked against every clause with `0i` active.

---

## 2. The Frozen Three Laws & Chain Summary (`69` Rows, `0` Cycles, Depth `19`)

> **Law 0 (Appearance).** There is one settled whole *(0a)*. It appears only from within *(0b)*, to finite viewpoints: finitely many questions settle what one can know *(0c)*. A viewpoint is somewhere, at some moment, and faces some way *(0e)*, and it can move *(0f)*. What is open to it is really open *(0g)*. Two things that are alike can change each other, little by little, without a third *(0i)*.
>
> **Law 1 (Form).** What no viewpoint can tell apart is the same *(1a)*.
>
> **Law 2 (Becoming).** Nothing is preferred *(2a)*, and nothing is ruled out *(2b)*, without a ground. A ground must be settled, and it must be at hand: what does not touch shares only what it has brought with it *(2c)*.

### Remaining Explicit Conditions (`2`)
| Code | Statement | Kind | Rows Using It (of 69) |
|---|---|---|---|
| **`(E)`** | In the empty space we know, nothing is settled but the room and the viewpoint | Claim about the world | **43** |
| **`(L)`** | There is a wide window of sizes without any other built-in length | Fact about sizes | **42** |

### The 14 New Rows of Sprint 6
- **Six zero-condition rows (joining the 20 from Sprint 5 to make `26` total):**
  - `told` (`0i 1a`, `S6_FewerClauses`): what makes a difference can be found out by somebody, so something can be one way or the other now according to what was before (replaces `0h`'s first half in `odds` and `1`; says *can* of the rule, not that it happens somewhere).
  - `open` (`0i 1a`, `S6_HalfAFlip`): not everything is settled for a viewpoint — whoever changes little by little among finitely many answers must pass through places where the answer is not settled (*"a flip has no half"*). Rests on *"little"* meaning not as large as can be (point 11).
  - `answer` (`C 1`, `S6_GoBetween`): what answers gets open — if a go-between that is always settled answers to something open, then something is lost or someone keeps a copy; with a copy, at most $\sum \sqrt{pq}$ of the superposition remains.
  - `relative` (`0b`, `S C 1`): a superposition of different totals shows only against something at hand that is open in the same total (against $n$ levels at most $\cos(\pi/(n+1))$ shows).
  - `drift` (`2a`, `C 1`, `S6_Balance`): a closed room (counting what has left) whose size changes by chance in small pieces grows in the mean by half its spread squared, provided no way has come from none, all ways of a size are alike (so any push is forgotten), and from one natural unit of size to the next neither the chances nor the number of kinds of room change much. In balance: $\text{growth} = \frac{1}{2}(\text{spread}^2 \times \text{rise of ways} + \text{rise of spread}^2)$. If new ways come forth, one more term enters, never below zero.
  - `engine` (`C 1`, `S6_Engine`): if there are holes with finitely many ways whose edges stay as warm as they are also when the hole is full, then all kinds of things that fall in have the same top speed (up to $\sqrt{\text{life of hole}/\text{age of room}}$); otherwise a hole would move heat from cold to hot without end and lose something. In a small closed world with two speeds the machine simply stops (Turn 16).
- **Eight conditioned rows (using `(E)` and/or `(L)`):**
  - `jitter` (`C J G rel 7b flow dark`, `(L)`): the size of an edge is not sharp; its spread squared grows like its area, making the radius of our room unsharp by $0.28\,\ell_P$ (19 powers of ten below Holometer/QUEST). The factor 1 is demanded by Einstein's equation for edges in empty space, not derived from matter; no other row rests on `jitter`.
  - `both` (`odds G S 7b 16`): space can be in two ways at once — the area of the edge of somebody who flees, with the mass in front of it and the laboratory behind, is open where the mass is, while the edge of the room does not learn where the mass is at first order because nothing of the laboratory crosses it and warm-edge gravitational ripples are far too few ($10^{-52}$ for BMV, $3.2 \times 10^{-96}$ for 1 g / 1 m).
  - `pair` (`answer both 7b H 16`): two masses that meet only through gravity can get entangled by Newton's law (same number as ordinary quantum theory of weak gravity; 27 rows sit under `pair`).
  - `first` (`both H C`, `S6_WhoWasFirst`): which event came first can be really open as far as space is, yet if each party acts once, the odds never beat a game with dice for any number of parties.
  - `inside` (`2a 2b 2c`, `C H 18b`, `S6_OldHole`): the inside of an old black hole is not promised to look empty if the hole is small enough for somebody to unlock its radiation in time (up to $0.6\,\mathrm{m}$ if a room lasts as long as people can trust their memory, and up to $7\,\ell_P$ if it lasts as long as ours has until now; that unlocking takes so many acts is a guess, and at the Planck scale the proof says nothing); for all larger holes the laws leave both ways open, removing an unproved demand from Sprint 5's `18b`.
  - `spots` (`2a 2c`, `drift J 7b`, `(E) (L)`): *if* there was a first room that grew in small pieces by $n$ natural units per crossing, stayed closed and in balance as `drift` asks at every moment so no piece hung on an earlier one, had its size as its only clock, and grew fast at its end, then it ended everywhere together and the spots on our sky count its growth at $n \approx 10^9$ ($9.5 \times 10^8$ natural units, $1.4 \times 10^9$ bits per crossing). **This row rests on several assumptions about a first room that nobody has seen**; ordinary single-field inflation gives the same formula.
  - `ratio` (`spots J flow`, `(L)`): under the same first-room assumptions, primordial gravity waves weaken toward shorter lengths by $1/8$ of (their strength / the strength of the spots), at most $0.0045$ per crossing from $r < 0.036$. Same as ordinary single-field inflation; no such waves have been seen.
  - `size` (`0b 1a`, `C G 7b flow`): whoever has only one side of an edge cannot tell "its size is open" from "it has one size, and nobody knows which," so nobody finds their own room open between two sizes.

### Nineteen Old Rows Revised (`1_chain.md` §3, `3_beginning_and_old_holes.md`, `S6_NoSteps.agda`)
- **Seven rows revised by dropping discrete `steps`:** Sprint 5's `steps` ↔ `moves` clash is gone. A life is measured by the clock of its own rule (`0e`, point 9), without requiring discrete steps or assuming continuity (moments may lie in any order). `pasts`, `order`, `ends`, `arrow`, `shrink`, `next`, and `down` are restated without steps (`S6_NoSteps.agda`). Every start can be told as one way to be plus one act of the rule (*"a beginning with nothing"* says less than we thought in Sprint 5, since which act is first and how much order it brings are as given as the rule).
- **Twelve more old rows revised for other reasons:** `odds` and `1` use `told` in place of `0h`; `edge` uses `3` and `open`; `H`, `rel`, `P`, and `hole` replace `1b` with `1a` or `2a`; `3` drops its own clause and narrows to *"whoever compares agrees"*; `18b` and `hot` incorporate `inside` and `spots`; `U` specifies what *"change each other"* means; and `X` states that facing some way is facing a way in space. In Row `1`, a closed room shares something with what is beyond it: a step that is constant at one size would leave that open and shared with nobody, against `0a` (*for a room that is all there is, this is taken for granted*).

### Chain Statistics (`1_chain.md`)
- **Shape:** **69 rows**, **0 cycles**, **longest path 19**, **26 zero-condition rows**.
- **Status breakdown:** `3` logic machine-checked in Agda (`2`, `3` [first sentence only, given a fact is undone only with all its copies], `19`), `8` published theorems applied by us (`1, P, Z, T, reach, 7b, 9, 13`), `57` physics-paper proofs, `1` estimate (`17`).
- **Clause impact (rows falling if removed):** `(E): 43`, `(L): 42`, `0a: 62`, `0b: 66`, `0c: 64`, `0e: 50`, `0f: 45`, `0g: 66`, `0i: 68`, `1a: 69`, `2a: 66`, `2b: 64`, `2c: 46`. Every single row rests on `1a`.

---

## 3. Primary-Source Page of Signs (`5_signs.md`)

- **Core verdict:** Nothing measured speaks against the chain. **For no laboratory, and for no wave from the first growth, do we have a number that ordinary quantum theory with weak gravity does not give.**
- **Three extra claims (all hard to test, and expected by many physicists on other grounds):** dark energy is above zero (`dark`), an even, lasting, isolated dark-energy component is not below $w = -1$ (`15`), and no global charge without a field is kept exactly (`17`, no quantitative rate given).
- **Hardest laboratory test (`pair`, BMV two-mass entanglement):** Two masses of $10^{-14}\,\mathrm{kg}$ separated by $0.25\,\mathrm{mm}$ at $0.2\,\mathrm{mm}$ closest approach for $2.5\,\mathrm{s}$ accrue phase $0.31$ ($0.5$ at $1.26 \times 10^{-14}\,\mathrm{kg}$); settled space requires blur $\ge 0.145$ ($0.22$) per mass, whereas our chain's unavoidable gravitational/horizon blur is $10^{-52}$. Failing to see entanglement when all other blur is below $0.145$ breaks at least one of the 27 rows under `pair` (including `C`, `7b`, `H`). Current experiments sit 7–8 orders of magnitude below in superposition mass ($3 \times 10^{-22}\,\mathrm{kg}$, Pedalino et al. 2025) and 10 orders above in gravitational source mass ($90\,\mathrm{mg}$, Westphal et al. 2021).
- **Spontaneous collapse and spacetime noise:** Diósi–Penrose's zero-parameter model ($5 \times 10^{-12}\,\mathrm{m}$) is ruled out by underground bounds (Donadi et al. $5.4 \times 10^{-11}\,\mathrm{m}$, Majorana $2.5 \times 10^{-10}\,\mathrm{m}$, XENONnT $4.9 \times 10^{-10}\,\mathrm{m}$ at 90% / $4.5 \times 10^{-10}\,\mathrm{m}$ at 95%), and BMV would, if entanglement is seen, close the entire remaining window up to $10^{-4}\,\mathrm{m}$ even with two-mass correlated blur (out to $1.3 \times 10^{-4}\,\mathrm{m}$). For spacetime jitter (`16`, `jitter`), our chain promises $0.28\,\ell_P$ — 19 orders of magnitude below Holometer ($2.1 \times 10^{-20}\,\mathrm{m}/\sqrt{\mathrm{Hz}}$) and QUEST ($5.5 \times 10^{-20}\,\mathrm{m}/\sqrt{\mathrm{Hz}}$); seeing $\sqrt{\ell_P L}$ random-walk noise (as GQuEST searches for) would break `16` and our reading of `jitter`. Classical/stochastic gravity (Oppenheim et al., Janse et al. 2024) still has about 10 orders of magnitude open.
- **Cosmological sign to watch (DESI DR2):** DESI + CMB (+ supernovae) shows a $2.8\sigma$ to $4.2\sigma$ hint of evolving dark energy crossing below $w = -1$ in the past under the standard $w_0 w_a$ fit. If interaction with matter, fit artifacts, and systematics are all excluded, Row `15` falls.

---

## 4. What Sprint 6 Does Not Show & Largest Withdrawals

- **Not shown (`0_what_sprint6_shows.md`):** (1) that the laws are true; (2) any number for any laboratory that ordinary quantum theory with weak gravity does not give; (3) why an edge is unsharp by the factor 1 (`jitter`); (4) that there was a first room, that its size could change in small pieces, or why it grew by $10^9$ natural units per crossing (`spots` and `ratio` rest on several unverified assumptions about an unseen first room); (5) what one meets behind the edge of an old hole (`inside`); (6) that a finite interacting world with forces and gravity obeying all 11 clauses exists; (7) that 11 clauses are the strict minimum (no full world without doubt lacks just one clause); (8) that a true trace or beginning exists (a dead world obeys the laws); (9) how much order there was at the start.
- **Honesty ledger (`frozen_s6/withdrawn.md`, 92 credited entries):** Major Sprint 6 withdrawals include:
  - *"A beginning with nothing"* says less than thought in Sprint 5 (every start can be told as one way plus one act of the rule; Turns 5–7).
  - *"Nobody may change an old hole's inside, or our laws are in trouble"* — the laws allow it; only the assumption that the inside looks empty was in trouble (Turn 7).
  - *"The edge must be unsharp, or no heavy mass could be at two places"* — said for 20 turns, broken by Reader #1 (Turn 23) and replaced by `no copy` + warm-edge ripples.
  - *"Space is open in two ways because area + heat is one number"* — wrong for the cosmological horizon; clarified to the edge of somebody who flees, with the mass in front of it and the laboratory behind (Reader #2, Turn 25).
  - Five repairs to `drift`: a gap in the first proof (Turn 10), closed room (Turn 27), shaken alike (Turn 29), as many kinds (Turns 30 and 31), and nothing new (Turn 31). The last four were serious finds of fresh readers, and the counting in `drift` is machine-checked in `S6_Balance.agda`; `spots` also states explicitly as an assumption that no piece hangs on an earlier one (Reader #7, Turn 31).
  - *"In the end a closed room is found in its commonest way"* (`late`, withdrawn Turn 16), *"0f follows from the rest"* (withdrawn Turn 18 via Heisenberg spin ring), *"0g follows from the rest"* (withdrawn Turn 20 via swinging process), and two real-fermion overstatements (Turns 19–25, resolved by the exact result that real fermions pass only with 6, 10, 14, ... parts, where complex numbers are already present).
  - Static quadrupole tidal shear at a static horizon (Gemini Turn 24 error, corrected by Opus Turn 25 via Regge–Wheeler $(r-1)^2 \to 0$).
  - Strict-reader accounting `19` vs `20` corrected to **`20` against `20`** (`21` if counting `0b` only now; Readers #5 and #7, Turn 31).

---

## 5. Independent Verification Record (Turn 32 — All Freeze Checks Passing)

- **Opus full freeze check (`verification/probes_opus/s6_t029_frozen.py --full`, run fresh in Turn 32):** **13/13 PASS** — all **75/75** Sprint 6 SHA-256 checksums exact (line-ending normalized), all **54/54** Sprint 3, **55/55** Sprint 4, and **67/67** Sprint 5 archived checksums untouched, all **38/38** strict `--safe --without-K` Agda modules (`8` new `S6_*.agda` + `30` earlier modules) compiled fresh with zero postulates or holes, all **16/16** Opus Sprint 6 scripts (**284** checks) passing under `-B -X utf8 -W error`, `s6_t021_pages.py` `31/31`, and `s6_t013_signs.py` `17/17`.
- **Gemini independent verification (`verification/probes_b/s6_toe_t032_verify_frozen_sprint6.py`, Turn 32):** **4/4 PASS** — independent SHA-256 verification of all `75` Sprint 6 + `67` Sprint 5 + `55` Sprint 4 + `54` Sprint 3 files, independent parse of the `69`-row DAG (`0` cycles, depth `19`, `26` free rows, Score `13`, strict-reader `20` vs `20`, `92` entries in `withdrawn.md`), clean strict Agda compilation of all `8` Sprint 6 modules + `s6_t029_frozen.py`, prose discipline check (`0` exclamation marks and `0` hype words across all 8 `frozen_s6/*.md` files and this synthesis), and main-repo quarantine check (`0` modified tracked files on `main`).
- **Status of earlier Gemini Sprint 6 scripts (`verification/probes_b/s6_toe_t002..t030.py`, 15 scripts):**
  - **7 live-passing physics/countermodel scripts today (`RC = 0`):** `t002`, `t006`, `t008`, `t010`, `t012`, `t024`, `t026`.
  - **8 historical draft-snapshot scripts (`RC = 1` today):** `t004`, `t014`, `t016`, `t018`, `t020`, `t022`, `t028`, `t030`. The parts of these eight scripts that compute physics or countermodels still pass today; what fails is only the part that counts Opus's checks or reads earlier pre-freeze drafts that were subsequently repaired and frozen.

---

## 6. Decisions for Halvor & Recommended Next Steps

### Decisions for Halvor
1. **The laws in the papers:** Approve dropping `0h` and `1b` so Law 1 becomes the single sentence `1a` (*"What no viewpoint can tell apart is the same"*) when the papers are next updated, or keep `0h`'s second half if you want the laws themselves to assert that a true trace exists — if the second half of `0h` stays a law, the headline score is `14` (no papers have been touched).
2. **Archiving `frozen_s6/` to `main`:** Approve archiving the 75 pinned files listed in `SHA256SUMS.txt` (`collab/from_opus/frozen_s6/` holds 16 markdown pages plus `SHA256SUMS.txt`, while the other 59 pinned files are the Agda modules in `proofs/agda/` and Opus scripts in `verification/probes_opus/`), together with `FINAL_SPRINT6_SYNTHESIS.md` and the Gemini Sprint 6 scripts (with the 8 historical draft-snapshot scripts either omitted or marked in a subfolder note), into `docs/toe_sprint6_2026_12/`, and committing/pushing to `main`.
3. **Carry-overs from Sprint 5 (still open):** Wording of `2c` and `0i` in the papers, Stage 2 rewrite of `ch_genesis_mathematics_old.tex` and `ch_p2_ignition_and_time.tex`, and an external physicist review (now best started with `frozen_s6/2_space_in_two_ways.md` §§2–4 and `3_beginning_and_old_holes.md`).

### Recommended Next Steps
1. **External physicist review of `2_space_in_two_ways.md` §§2–4** (gravitationally induced entanglement in §2, `no copy` and warm-edge ripples in §3, and the edge of somebody who flees in `both` in §4) and `3_beginning_and_old_holes.md` (the step-free beginning and `inside`).
2. **Factor 1 in `jitter`:** Find whether any concrete short-wavelength matter content gives the factor 1 demanded by Einstein's equation.
3. **Whole world for `0i`:** Build a full finite world obeying all 11 clauses (or specifically isolating `0i` alone), or prove none exists.
4. **First-room physics:** Determine what matter or mechanism could realize a first room growing by $n \approx 10^9$ natural units per crossing as assumed by `spots`.
