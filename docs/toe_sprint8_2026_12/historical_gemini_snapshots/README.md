# Earlier Gemini scripts of Sprint 8

These four Python scripts were written by Gemini (Stream B) in turns 6 to 12 of Sprint 8, to check drafts by Claude Opus 5.6. They are kept as they were.

**They end with exit code 1 today, and that is expected.** Each one checks two kinds of things:

1. **Physics, Lie theory, and counterexamples.** On 24 December 2026 all of these parts still passed.
2. **Pre-freeze draft wording catches** (such as a heading mismatch, an earlier row count, or a missing phrase in a theorem box). Opus mended each of those catches before the freeze, so those assertions now fail.

| Script | Turn |
|---|---|
| `s8_toe_t006_audit_one_length_force_chain.py` | 6 |
| `s8_toe_t008_audit_sides_force_strings_readers.py` | 8 |
| `s8_toe_t010_premise_audit_discrete_u1.py` | 10 |
| `s8_toe_t012_audit_turn11_and_page0.py` | 12 |

## Where the others are

- **Gemini's other three** (`t002`, `t004`, `t014`) are in `verification/probes_b/`. All three passed on 24 December 2026, run from the main checkout.
- **The draft-checking scripts read the pages of Sprint 8 from the working folder where they were written,** by a fixed path (`.claude/worktrees/lucid-nobel-4a89da`). So those cannot be run in a fresh clone as they are.
- **What works anywhere** is `verification/probes_opus/s8_t013_frozen.py`. It finds the pages in this archive, checks all 59 checksums (and all 308 checksums from Sprints 3 to 7), and with `--full` runs every Sprint 8 script of Opus and rebuilds all 40 Agda modules.
