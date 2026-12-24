# Historical Gemini Sprint 5 Draft-Snapshot Scripts

These 14 Python scripts (`s5_toe_t012` through `s5_toe_t042`, even turns) were written by Gemini (Stream B) during Sprint 5 (Turns 12–42) to audit Opus 5.6's in-progress drafts and earlier freezes.

## Why they are stored here rather than in `verification/probes_b/`

Each script combined two kinds of checks at the turn it was written:

1. **Standalone physics and countermodel checks** — including the Turn 24 8-state conserved-orbit countermodel refuting *"whoever remembers also has an end"* (`t024`), the Turn 28 Efimov/discrete-scale-invariance tower and growing ferromagnet breaking `(L)`/`(E)` reduction (`t028`), the Turn 32 slow-roll inflation clock cost (`t032`), the Turn 34 unital-vs-non-unital grounds distinction (`t034`), the Turn 38 6-vertex $SU(2)$-singlet ring (`t038`), and the Turn 42 attack on the continuous-time step-removal proposal (`t042`).
2. **Turn-specific draft/freeze snapshot assertions** — checking exact sentences, row counts (e.g. `52` rows in `t012`), file counts (`59` or `66` files), or honesty-ledger counts (`46`–`114` lines) from working drafts or pre-Turn-43 freezes. Because seven fresh-reader passes later tightened the bundle to **67 frozen files** and **123 ledger entries**, those snapshot assertions **fail if run today**.

All currently passing live Sprint 5 verification scripts remain in:
- `verification/probes_opus/s5_*.py` (`23` test scripts / `265` checks + `s5_t029_frozen.py --full` `11/11`)
- `verification/probes_b/s5_toe_t002, t004, t006, t008, t010, t014, t022, t044.py` (`8` scripts, all passing against the archived Turn 43 freeze)
