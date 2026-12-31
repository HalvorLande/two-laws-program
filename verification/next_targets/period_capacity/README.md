# How many messages can a reporter send by visit D?

**One extra visit buys the entire long-run gain in fixed-width memory.** Suppose a sealed N-bit message can select a deterministic unary machine with b bits of state and w report bits per visit. The chosen machine can read that message again at each visit. The receiver observes the outputs from the first visit and has perfect recall. Put q = 2^b. For b,w ≥ 1 the exact conditions are

* Maximum message length N = wq + b − 1 bits.
* For any feasible N the earliest deadline is ⌈N/w⌉ visits, plus one visit exactly when N exceeds wq and w divides N.
* With b = 0, one state holds no turn information. A single report already exhausts the capacity of w bits.

For example, 10 bits of state and one bit per visit can send 1,033 bits in 1,034 visits. A deadline of 1,033 visits requires 11 bits of state. Even infinite time cannot fit 1,034 bits into this 10-bit reporter. This gain needs a message-dependent transition rule. If the same orbit of states must serve every message and only the outputs vary, capacity is exactly w min(q,D) bits.

## Counting states before rounding to hardware bits

With an arbitrary number q of states, one extra visit can fall **one state short** of optimal. For binary reports, q ≥ 4 gives an ultimate payload of q + j, where j = ⌊log₂(q−2)⌋. This many bits can be sent by q + 2j visits, a sharp bound at q = 2^j + 2 for j ≥ 4.

| States | Ultimate binary payload | First visit count delivering that payload | States needed if allowed one visit beyond payload |
|---:|---:|---:|---:|
| 16 | 19 | 20 | 16 |
| 18 | 22 | 26 | 19 |
| 32 | 36 | 37 | 32 |
| 34 | 39 | 44 | 35 |
| 1,024 | 1,033 | 1,034 | 1,024 |
| 1,026 | 1,036 | 1,046 | 1,027 |

For m ≥ 2 symbols the exact count of *all* possible outputs first stops increasing at D = 2q−1. Earlier deadlines can already carry all the whole bits in this count. [Proof and counting method](PROOF.md) derive the results by counting repeated factors of finite words.

## Scope and checks

This is the finite combinatorics used by the companion replay reduction. There is one designated receiver, one common codebook and a single sealed payload. The payload remains externally readable. No free input gives the local visit count. This price excludes the log, output circuitry and receiver storage. It does not describe ongoing arrivals or absolute time deadlines. No literature priority or direct physical conclusion is claimed.

[capacity.py](capacity.py) computes exact integers via weighted border chains. Call capacity(m,q,D), min_states(m,D,message_count) or earliest(m,q,message_count). Use message_count = 2**N to require N raw bits. Large intermediate deadlines can be expensive if the number of distinct border chains grows. The fixed-width formulas above require no enumeration.

Run `python3 -B check.py | diff -u results.json -` from this folder. [Checks](check.py) cover 62,289 words, 25,834 labelled machines and 5,227 cycles, plus deadline and arithmetic tests. No disagreements or failed runs. The general claims are written proofs, including explicit finite integer evaluations for six boundary cases. No Lean verification in this folder.
