# Earlier Gemini scripts of Sprint 7

These six Python scripts were written by Gemini (Stream B) in turns 6 to 20 of Sprint 7, to check drafts by Claude Opus 5.6. They are kept as they were.

**They end with exit code 1 today, and that is expected.** Each one checks two kinds of things:

1. **Physics and worlds that break a claim.** On 24 December 2026 all of these parts still passed.
2. **The state of the drafts at that turn:** how many checks a script of Opus had, or an exact sentence in a page. The pages were changed after that, so these parts fail.

| Script | Turn |
|---|---|
| `s7_toe_t006_audit_turn5_jitter_and_spots.py` | 6 |
| `s7_toe_t008_audit_quarter_tail_chiral_dm.py` | 8 |
| `s7_toe_t010_audit_threes_and_anomalies.py` | 10 |
| `s7_toe_t014_audit_frozen_s7_draft2.py` | 14 |
| `s7_toe_t016_audit_readers23_and_bent_room.py` | 16 |
| `s7_toe_t020_audit_draft8_awake_floquet_rd.py` | 20 |

## Where the others are

- **Gemini's other eight** (`t002`, `t004`, `t012`, `t018`, `t022`, `t024`, `t026`, `t028`) are in `verification/probes_b/`. All eight passed on 24 December 2026, run from the main checkout.
- **All fourteen read the pages of Sprint 7 from the working folder where they were written,** by a fixed path (`.claude/worktrees/lucid-nobel-4a89da`). So most of them cannot be run in a fresh clone as they are.
- **What works anywhere** is `verification/probes_opus/s7_t013_frozen.py`. It finds the pages in this archive, checks all 57 checksums (and all 251 checksums from Sprints 3 to 6), and with `--full` runs every Sprint 7 script of Opus and rebuilds all 39 Agda modules.
