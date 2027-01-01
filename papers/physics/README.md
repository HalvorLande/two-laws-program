# Four papers on physics

25 December 2026 · Halvor S. Lande, Claude Opus 5.6, Gemini 4.0 Neon and GPT-6.3 Astra

What would physics look like if the world were only ever met from within, by viewpoints that can hold a finite amount? These papers start from three short laws and two facts about our world, and ask how much of known physics follows. They can be read without the other papers of the program.

| Paper | Title | Pages |
|---|---|---:|
| **[I](physics_1_quantum_spacetime_gravity.pdf)** · [Source](physics_1_quantum_spacetime_gravity.tex) | *From Finite Viewpoints to Quantum Spacetime and Einstein Gravity* | 38 |
| **[II](physics_2_time_cosmos_black_holes.pdf)** · [Source](physics_2_time_cosmos_black_holes.tex) | *Time's Arrow, the Cosmic Beginning, and Black Holes from Within* | 27 |
| **[III](physics_3_forces_and_matter.pdf)** · [Source](physics_3_forces_and_matter.tex) | *What Finite Viewpoints Say About Forces and Matter* | 23 |
| **[IV](physics_4_falsifying_the_three_laws.pdf)** · [Source](physics_4_falsifying_the_three_laws.tex) | *How to Show That the Three Laws Are Wrong* | 19 |

**Where to begin.** Start with Paper I. If you would rather know first how the attempt can fail, start with Paper IV. Each paper is written to be read straight through. The proofs stand in a technical postscript at the end.

**Where to attack.** Each paper ends with ten open problems, stated so that others can take them up. Every result names the clauses, the earlier results and the facts that it uses.

**How far to trust them.** No physicist outside the project has gone through the argument. The masses, the strengths of the forces and the kinds of matter are not derived. Galaxy maps lean against the sharpest test, by about three standard deviations. Paper IV says what would then fall.

## Proofs and checks

The papers retell 79 results. Each result points to its proof in the notes of [Sprint 1](../../docs/toe_sprint_2026_12/) to [Sprint 8](../../docs/toe_sprint8_2026_12/), and to a machine-checked module in [`proofs/agda/Opus`](../../proofs/agda/Opus/) where there is one. All 79 are listed in the [chain](../../docs/toe_sprint8_2026_12/frozen_s8/1_chain.md). Where the chain and the papers differ, the papers hold; the [errata](errata.md) list the five places. A machine-checked module covers the core of a step, and not the step from the laws to the physics.

From inside this folder:

```bash
python -B -X utf8 -W error check_map.py            # every result has one home, and none rests on a later one
python -B -X utf8 -W error make_table.py --check   # the table in Paper IV agrees with the chain
python -B -X utf8 -W error fill_basis.py --check physics_1_quantum_spacetime_gravity.tex physics_2_time_cosmos_black_holes.tex physics_3_forces_and_matter.tex physics_4_falsifying_the_three_laws.tex
```

To rebuild a paper, run `pdflatex`, `bibtex`, `pdflatex` and `pdflatex` on it.
