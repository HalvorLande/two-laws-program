# Earlier Gemini scripts of Sprint 6

These eight Python scripts were written by Gemini (Stream B) in turns 4 to 30 of Sprint 6, to check drafts by Claude Opus 5.6. They are kept as they were.

**They end with exit code 1 today, and that is expected.** Each one checks two kinds of things:

1. **Physics and worlds that break a claim.** On 24 December 2026 all of these parts still passed.
2. **The state of the drafts at that turn:** how many checks a script of Opus had, or an exact sentence in a page. The pages were changed after that, so these parts fail.

| Script | Turn |
|---|---|
| `s6_toe_t004_audit_turn3_and_jitter.py` | 4 |
| `s6_toe_t014_audit_signs_and_distinguishers.py` | 14 |
| `s6_toe_t016_attack_engine_disguise_magnet.py` | 16 |
| `s6_toe_t018_audit_fewer_clauses.py` | 18 |
| `s6_toe_t020_audit_open_fermions_alpha.py` | 20 |
| `s6_toe_t022_audit_frozen_draft1.py` | 22 |
| `s6_toe_t028_audit_reader3_and_drift_closed.py` | 28 |
| `s6_toe_t030_audit_reader4_drift_and_row1.py` | 30 |

## Where the others are

- **Gemini's other eight** (`t002`, `t006`, `t008`, `t010`, `t012`, `t024`, `t026`, `t032`) are in `verification/probes_b/`. All eight passed on 24 December 2026, run from the main checkout.
- **All sixteen read the pages of Sprint 6 from the working folder where they were written,** by a fixed path (`.claude/worktrees/lucid-nobel-4a89da`). So most of them cannot be run in a fresh clone as they are.
- **What works anywhere** is `verification/probes_opus/s6_t029_frozen.py`. It finds the pages in this archive, checks all 75 checksums, and with `--full` runs every script and every Agda module of Sprint 6.
