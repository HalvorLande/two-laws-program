# What does a clock charge for a rotation?

19 December 2026 · A15.1 · [Exact checks](verify_gate_clock.py) · [Orbit geometry](rotation_floor.md)

**Verdict.** Under a fixed finite serial instruction set, a positive minimum gate time and target-dependent gate choice only, the worst-case execution time diverges. Fully steerable continuous controls beat that model if the command is already loaded. A discrete menu with growing address precision can also meet a fixed execution deadline. Even a positive minimum angle does not by itself imply a growing execution time.

## 1. Audit of B14

For the four inverse-paired rational gates with angle $\alpha=\arccos(3/5)$ the number of reduced strings of length at most L is $W=2\cdot3^L-1$. The sphere requires at least $M=\lceil1/\sin^2(\epsilon/2)\rceil$ caps of angular radius $\epsilon$. Thus at least one target requires
$$
L\ge\left\lceil\log_3((M+1)/2)\right\rceil .
$$
This is a worst-case lower bound, not a synthesis algorithm. It does not say every target is hard or prove a matching logarithmic upper bound. Compare [Dawson and Nielsen's Solovay–Kitaev algorithm](https://arxiv.org/abs/quant-ph/0505030), which gives a polylogarithmic upper bound. Target information, compiled instruction count and time are different quantities.

The Agda code checks recurrence values, incompatibility of integer bounds and multiplication associativity. It takes the geometric bounds as inputs. My rational cap counts at 10° and 3° are 132 and 1460. At $10^{-6}$ degrees the count is **13,131,225,400,046,976**, two fewer than the floating output. This leaves L ≥ 34 and $34\alpha/\pi\simeq10.04$ unchanged. It is a lower bound on the worst action relative to the ideal geodesic ceiling. The independent A5 flag sample is a consistency check of A14's geometric bounds.

For the rational gates applied to the first coordinate direction, the exact matrix and point counts through L=6 agree with B14. The 20,000 sampled worst errors underestimate the true covering radii.

| L | Directions | Sample in degrees | Certified radius in degrees |
|---:|---:|---:|---:|
| 1 | 3 | 126.7298 | $\arccos(-3/5)$, about 126.870 |
| 2 | 9 | 80.1236 | 80.5208–80.5209 |
| 3 | 27 | 44.0728 | 44.6258–44.6259 |
| 4 | 81 | 26.6740 | 26.9743–26.9744 |
| 5 | 243 | 19.9502 | 20.6096–20.6097 |
| 6 | 729 | 10.1307 | 10.3992–10.3993 |

**Certificate.** For L=1 the average of the two off-axis points has norm 3/5, and the negative first axis attains the worst cosine. For L≥2 form the convex hull of the integer numerators, with common denominator $m=5^L$. SciPy only proposes triples. The checker verifies full dimension, reconstructs all coplanar vertices, exact polygon edges and supporting halfspaces $n\cdot p\le h$ with $h>0$. Each certified edge already has two incident true facets. The facet adjacency graph of a convex polyhedron is connected (a generic boundary path avoids vertices), so none are missing. The origin is interior. The least support equals the centered inradius, hence $\cos^2 R=\min h^2/(m^2 n\cdot n)$. Interval cosine tests certify the displayed brackets. Finite word balls need not be subgroups.

## 2. Three clocks

**Fixed serial gates.** A maximum angular speed $\Omega$ gives minimum duration $\alpha/\Omega$ for a primitive of geodesic length $\alpha$. If a single target receives serial pulses without fusing adjacent commands, $T_{\rm worst}\ge L\alpha/\Omega$. A fixed positive tick also suffices. Parallel search for the word cannot shorten its execution on that target. With a constant bound on the number of possible target transformations per tick the same counting argument applies to parallel hardware. If width, fan-in or precomputed target-specific resources grow, that premise needs rechecking.

**Steerable actuator.** A speed ceiling is only a lower bound on the time for a specified motion. To get $T\le\pi/\Omega$ one must be able to select any axis, drive at the ceiling and stop at the chosen angle without setup costs. Then the axis-angle decomposition gives the bound. A merely slower actuator can satisfy the same speed ceiling. Angular path length is the integral of angular speed. It is not thermodynamic work or a universal action functional.

**Discrete counterexample with a fixed clock and a hard minimum angle.** For any nonzero integer vector a offer the rational half-turn
$$
P_a=2aa^T/(a^Ta)-I.
$$
Every command has angle $\pi$. At precision level m offer only $0<\|a\|_\infty\le m$. Any target rotation is a product of two half-turns whose axes in the plane perpendicular to the target axis differ by half the requested angle. Round m times each unit axis componentwise to a vector a. For $m\ge2$ the axis angle error is at most $\arcsin(\sqrt3/(2m))$ by the distance from a unit vector to the perturbed ray. The product of two half-turns about nearby axes differs from identity by twice the axis separation. By bi-invariance, the full rotation error is at most $4\arcsin(\sqrt3/(2m))$. Thus two preloaded ticks of duration $\pi/\Omega$ each suffice at every tolerance. Only countably many rational endpoints are offered across all levels and finite compositions. For example a 45° z rotation is never exact. Intermediate times along a hardware pulse need not be selectable endpoints.

Even the ceiling $\pi/\Omega$ can be matched if the minimum angle is dropped. Round m times a unit quaternion to a nonzero four-integer vector u. The rational rotation $v\mapsto u v\bar u/\|u\|^2$ on imaginary quaternions has error at most $2\arcsin(1/m)$ for $m\ge2$ by the same ray estimate. Admit each such rotation as a primitive executed in one fixed tick at the required speed at most $\Omega$. This axiom prices a growing lookup and precision budget at zero execution overhead. The two constructions are countermodels to a logical implication, not hardware proposals.

## 3. What still costs time?

The integer-axis addresses use $O(\log(1/\epsilon))$ bits. The cap bound gives the matching order for worst-case fixed-length descriptions even for directions alone. A serial controller reading B bits per second after an arbitrary target is supplied needs at least $\log_2(M)/B$ seconds to discriminate the commands if no other target information is present. This applies equally to an analog actuator driven by digital messages. Preloading, an analog target already in the apparatus, or growing parallel bandwidth changes this accounting. Refining the physical clock while summing decreasing angular steps is also compatible with bounded execution time if switching and setup durations shrink sufficiently. A fixed latency per step removes that escape.

A useful sufficient limit principle is a compact space of **admissible bounded-time programs** with continuous endpoint map. If its image is dense in the rotation group, compactness gives the whole group. Bounded duration by itself supplies neither compactness of admitted programs nor admission of limiting controls. It also supplies no identification between spatial dimension, Bloch dimension and a lattice entropy exponent. Those are distinct hypotheses until a coupling identifies the spaces.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_gate_clock.py
if ($LASTEXITCODE) { throw 'A15 gate clock failed' }
~~~
