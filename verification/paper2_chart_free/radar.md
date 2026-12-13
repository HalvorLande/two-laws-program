# Four transponders suffice to compare events without a shared spatial grid

Two probes report one event each. A receiver with no positions or synchronized
probe clocks can certify future, past or spacelike separation. For the uniform
four-dimensional box in [the original experiment](../paper2_cohesive_pilot/records.md),
the unknown fraction is \(O(2^{-n})\) with **\(6n\) public survey bits once and
\(4n\) public bits per event**. The construction buys a shared physical
reference. Its price and assumptions matter.

## What the laboratories must supply

Work in flat \(3+1\) spacetime with light speed one. Four labelled transponders
remain at rest relative to each other at affinely independent locations.
A probe at each event remains at rest in the same congruence through the
echoes. Clocks use the same proper-time unit and direction. Their offsets
are arbitrary. Echo delay is zero or exactly corrected. The clock at
transponder 0 fixes the time origin. Assume all relevant ranges are below
2 and both events occur in its rest-frame time window \([0,1)\).
The spatial unit cube and this time window specify the sampling law for the
proof. The probes never use positions within the cube.

1. Before the experiment, measure the six inter-station distances \(d_{ij}\)
   by halving round-trip times. Publish six words for their squares.
2. At an event a probe emits light to all four stations. Station 0 logs one
   receipt time \(\tau=t+r_0\). The probe halves four echo delays on its
   own stopwatch to find the ranges \(r_0,\ldots,r_3\). It publishes three
   words for \(z_j=r_0^2-r_j^2\), \(j=1,2,3\). Station 0 contributes one
   word for \(\tau\). Every word is \(n\) bits.
3. The receiver sees just these words. The two events use separate, fixed
   channels. Station 0 logs each pulse independently. No arrival order,
   unquantized time, or comparison of two events is available on the side.

The apparatus uses six round trips per survey and four per event. Pulse
identity is supplied by fixed wiring or labelled channels in a predetermined
experiment, with a fixed slot per report. There is no timing payload on the
public link beyond the words counted above. Extra routing, event matching,
clock-rate estimation, energy and storage of the apparatus lie outside this
bit model. A single public transcript can be read by both laboratories.
Sending private copies would require charging each transmission separately.
The echoes make this a **delayed** comparison. In the original local-encoder
model this is a realization of a function of one event in a static apparatus.
It would be inadmissible under a deadline at the event itself.
The shared stations continue to answer pulses after the survey. This
differs from the [archive-only calibration problem](obstructions.md),
where the laboratories lose access to one another's reference instruments
before reporting fresh events. The six distances specify the shape of
one physical array. They need never specify a transformation between two
independent inertial frames.

## The six lengths determine the comparison

For the proof, put the three baseline vectors \(a_j-a_0\) in the columns of
\(A\). The receiver constructs the following numbers directly from reports
in the exact-data limit, taking \(d_{ii}=0\).

\[
 G_{ij}=\tfrac12(d_{0i}^2+d_{0j}^2-d_{ij}^2),\qquad
 b_j=\tfrac12(d_{0j}^2+z_j).
\]

Expanding the squares gives \(G=A^\mathsf{T}A\) and
\(b=A^\mathsf{T}(x-a_0)\). Write \(G=CC^\mathsf{T}\) using lower
triangular Cholesky factors with positive diagonal. The receiver solves
\(Cq=b\). Since \(C^{-1}A^\mathsf{T}\) is orthogonal,

\[
 t=\tau-\|q\|,\qquad
 D_{XY}=\|q_Y-q_X\|,\qquad
 \Delta s^2=D_{XY}^2-(t_Y-t_X)^2 .
\]

Thus \(q\) is a derived representation. Origins, rotations and handedness
of any private spatial charts drop out. A passive change of spacetime
coordinates also preserves the recorded proper-time intervals. Physically
moving a probe relative to the stations changes the ranging equations.

## Finite readings give certificates with no false positives

For squared survey lengths and \(\tau\) use \([0,4]\), for \(z_j\)
use \([-4,4]\). Normalize each to \([0,1]\). As in the
[continuity paper](../paper2_cohesive_pilot/continuity_and_finite_records.tex), use
closed nested children touching the ends of their parent with widths

\[
 w_k=2^{-k}(1+c-c\,2^{-k}),\qquad c=1/16 .
\]

Their overlap at step \(k\) has half-width \(c\,2^{-2k}\).
Choose right when an approximation is at or above the parent midpoint,
left otherwise. For that step, truncate each input range or receipt time
to \(2k+5\) fractional bits before computing the quantity. Each squared
range changes by at most four times the range error. Normalizing divides
by four for one square and eight for a difference. Thus the normalized
error is at most \(2^{-2k}/32\), within the overlap. The true value stays
inside every named interval. Earlier steps use prefixes of the same
timings and therefore persist. This is a deterministic external
instrument. The same width proof permits random choices supported on
the children.

Use interval arithmetic in the displayed reconstruction. If a Cholesky
pivot cannot be certified positive, decline. Enclose square roots by
outward dyadic rounding at \(n+4\) fractional bits. Let
\([a,b]\) enclose \(\Delta t\) and \([l,u]\) enclose \(D_{XY}\).
Certify future if \(a>u\), past if \(-b>u\), spacelike if
\(\max(-a,b)<l\). Otherwise return *unknown*. These operations preserve
containment, and their enclosures nest under refinement. Earlier
certificates survive. Taking the transitive closure of certified future
edges on a sample is safe.

**Rate proof.** Put \(h=2^{-n}\). For fixed independent baselines the
true Cholesky pivots are strictly positive. At sufficiently large \(n\),
the interval computation stays bounded away from zero at each pivot
by induction. Addition, multiplication on bounded inputs, division by
those diagonals, and the pivot square roots all propagate \(O(h)\)
widths. The solve has three rows and bounded inputs, so every component
of \(q\) has width \(O(h)\) uniformly over events. For a vector box,
summing the exact coordinate-square intervals and taking a square root
gives the exact Euclidean norm range before outward rounding. Its width
is at most the box diameter by the reverse triangle inequality, even at
zero. This avoids a spurious square-root loss for nearby events.

Consequently both answer intervals have widths bounded by a constant
times \(h\). An unresolved pair must have
\(\bigl|\,|\Delta t|-D_{XY}\,\bigr|\le C_*h\). Given both positions and
the first time, this confines the uniform second time to two intervals
of total length at most \(4C_*h\). All strict pairs eventually resolve.
The constant depends on the array and deteriorates near degeneracy.

## Which resolution law survives the charge?

Let \(K\) count common survey bits, \(B\) bits per event and \(T=K+2LB\)
bits for \(L\) pairs sharing one static survey. For the protocol above

\[
 K=6n,\qquad B=4n,\qquad T=(6+8L)n .
\]

The original lower bound \(U\ge(c_0/32)2^{-B/4}\) applies conditionally
on a fixed apparatus and event-independent survey, since each event
produces at most \(2^B\) words jointly across its probe and station 0.
Thus at fixed public **event** budget the exponent survives.
With the displayed allocation the achieved order is
\(\Theta(2^{-\lfloor T/(6+8L)\rfloor})\). The charged bits per event are
\(T/(2L)=(4+3/L)n\). A single pair pays seven bits per depth per event.
Large batches approach four. This proves no universal lower bound on the
survey cost or on alternative allocations.

There are two different ways to charge raw instrumentation.

* The prefix implementation temporarily needs \(2n+6\) bits for each
  range and \(2n+7\) for a receipt, including integer bits. Retaining
  these inputs in addition to its public words adds \(6(2n+6)\) survey
  bits and \(10n+31\) bits per event. Local arithmetic workspace is
  separate from the retained transcript.
* If every timing must itself be a public reading, send the six distances
  once and the four ranges plus receipt per event, **each at \(n\) bits**.
  Use ordinary uniform bins on \([0,2]\) for ranges, \([0,4]\) for times,
  and compute squared differences by interval arithmetic at the receiver.
  The same \(O(2^{-n})\) upper bound holds with \(K=6n,\ B=5n\),
  \(T=(6+10L)n\). This achievable cost has no claimed optimality.

## An indistinguishable reflection can defeat perfect timing

Place all four stations in \(z=1/2\). Take the first event at
\((1/4,1/2,1/2,1/4)\) in time-first notation and the second at the
same place at time \(1/2\). Reflect only the latter to height \(3/4\).
All ranges and receipt times agree, while the separation changes from
future to spacelike. Strict inequalities persist on open neighborhoods.
Even perfect records of these observables cannot remove this ambiguity
without additional information. The survey rejects this array.

Run `python verification/paper2_chart_free/verify_radar.py` from the
repository root with Python 3.10 or newer. The [exact check](verify_radar.py)
uses a skew tetrahedron and 64 events. Of 4,096 ordered pairs, 112 are
null or coincident. The compressed decoder certifies 3,042 at depth 8,
3,914 at depth 12 and all 3,984 strict pairs at depth 16. The test also
checks prefix retention, coordinate relabelling, the raw alternative and
the mirror example. These finite counts test the implementation. The
continuous rate follows from the interval argument.
