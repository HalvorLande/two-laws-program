# What physically counts as a commitment?

21 December 2026 · Adopted in Papers 0, 2 and 3 · [Checks](verify_commitment.py) · [Cost scale](record_scale.md) · [Relay controls](relay_seal.md)

**Answer.** An alternative is committed, for a given group, when someone is still owed an answer about it and nothing the group can do would restore its interference while that answer is kept. This fits Paper 3's calculations and most of Paper 0. It required changes in Papers 0, 2 and 3, now made. Section 3 describes their earlier text. It does not say when a commitment happens, and it does not make one outcome occur.

## 1. Definition

Consider two alternatives *b* = 0, 1, such as two paths of a mass.

- A **promise about *b*** is a holder, the question "which *b*?", an error *e* < 1/2 and a time until which the answer must stay available. This is the promise used in the cost scale.
- The **reach** of a group is the set of systems it can act on, signals it can receive and holders who agree to take part, up to a deadline.
- The **remaining visibility** *V* is the best interference the group can restore within its reach. It equals 2*F* − 1, where *F* is Paper 3's best Bell overlap. *V* = 1 means full recovery and *V* = 0 means none.

These give three separate notions.

| Term | Condition |
|---|---|
| **Lost** for a group | *V* ≤ ν within its reach, for a stated tolerance ν < 1. |
| **Committed** for a group | At least one promise about *b* is in force, and *V* ≤ ν for every operation that keeps the promises in force. |
| **Sealed** at a local record *r* | *b* is committed in every history compatible with *r*. This is Paper 3's certificate applied to commitment. |

A holder inside the group may release its promise. A holder outside must join before its copy can be erased.

**Why loss and commitment differ.** An earlier working version said that a promised answer depends on a record nobody within reach can erase. It left open what to say when no promise exists. Radiation that crosses a horizon can destroy the interference while leaving nobody able to answer "which *b*?". That is loss without a public record. This definition was drafted after reading the three papers, so the tests below check consistency and are not blind predictions.

## 2. A kept answer limits interference

**Proposition.** Suppose a holder keeps an answer about *b* with error at most *e*, for equally likely alternatives, on systems separate from the restored qubit. Then
$$V\le 2\sqrt{e(1-e)}.$$

*Proof.* A Bell pair is uncorrelated with everything else, so by Uhlmann's theorem and monotonicity of fidelity, *V* is at most the fidelity of the holder's two conditional states. Paper 3, Section 3.3 gives the steps. Their trace distance is at least 1 − 2*e*. The Fuchs–van de Graaf inequality gives the bound. Two pure holder states with no other record attain it. ∎

This is standard wave–particle complementarity applied to promises. An exact promise forces *V* = 0. An answer kept with 10% error allows at most 0.6, and one with 1% error at most 0.199. Two consequences follow.

1. **Full recovery means nobody can still answer better than chance.** Promises about *b* and a promise of full interference cannot be kept together. Law 1 should therefore count them as incompatible.
2. **Copies protect a record.** With exact copies held separately, interference returns only if every holder takes part.

Reach matters in one direction only: a larger reach can restore at least as much. A commitment for a large group is therefore one for every smaller group, given the same promises. For a group whose reach covers every system and every holder, a reversible world contains no commitments at all.

## 3. Tests

### Paper 3: fits, with one term to change

| Case | Definition gives |
|---|---|
| 90% readable probe, all of it still in reach, no promise kept | *V* = 1. Not committed. Readability alone is not commitment. |
| Same probe, laboratory must keep its 90% answer | *V* ≤ 0.6 |
| Partial copy escapes (overlap 1/2) | *V* = 0.553 |
| Exact copy of the outcome escapes | *V* = 0.274 |
| Flat space with collectors in place | *V* = 1. Never committed. |
| Horizon, long hold, no interception | *V* → 0 for the allowed corrections. Lost. Committed only if someone still holds an answer. |
| Relay example at ν = 0.66 | Lost if the laboratory accelerates or the report is dropped, not if it is delivered. No verdict at recombination. |

The first, third and fourth rows reproduce Paper 3's *F* = 1, 0.776703 and 0.636941.

**Needed change.** Paper 3 calls a "locally certified, irreversible commitment" a seal and pictures horizons as the place where alternatives enter *public* history. Its calculations establish certified **loss**. Public history also needs a holder who can answer.

### Paper 0: one sentence fails

Losing access to a record, erasing the text and keeping the consequences of an earlier reading all fit. The conflict is the statement that commitment does not prevent recovering coherence. By the proposition, if coherence between the alternatives is fully restored, no trace of *which* one occurred remains. The history can record that a reading took place and was undone. It cannot record what was read.

Paper 0 also uses one history *H* and says additions are irreversible. Under this definition a history belongs to a group, and a commitment lasts only while its promises are in force and its reach is unchanged. The text can be repaired by writing *H* for a stated group and deadline, and reserving "irreversible" for commitments with no deadline.

### Paper 2: the conflict with quantized gravity becomes optional

If spacetime geometry means the geometry of *committed* records, it is relative to a group. A mass on two paths, with no path promise in force, contributes no committed geometry that distinguishes them. A quantized gravitational field can carry that uncommitted difference, so Papers 2 and 3 are compatible.

**Needed change.** The title's "is" must then be read as "the shared, committed part is". The stronger claim, that no geometry exists beyond public records, remains possible but is an extra postulate (Section 4).

### The cost scale: no threshold

An exact answer about *b* given to one new holder guarantees one bit and costs one bit. It meets *G* ≥ *K* at any mass. Law 2 with this scale therefore supplies **no mass, size or rate** at which commitment must happen. A promise to preserve interference can block it, through consequence 1.

## 4. What an absolute reading would have to add

An absolute reading comes in two versions, and only one of them rules out entanglement through gravity.

| Reading | Extra postulate | Entanglement through gravity |
|---|---|---|
| **Relative** (this definition) | None | Allowed, as in standard quantum gravity |
| **Absolute events** | Some alternatives are sealed for every group, at a rate Γ | Allowed only if it forms faster than sealing |
| **Absolute geometry** | The metric is always a classical record | Excluded, if gravity acts only through that record and local operations |

Any absolute version must name the alternatives it seals and their rate. It must use only the past, act linearly on unconditioned states so that it cannot signal, and meet ΓD ≥ g²/4 where a classical variable responds to the alternatives. The two laws supply neither the preferred alternatives nor Γ.

**When sealing wins.** Let two masses, each on two paths, start in equal superpositions. Let gravity supply a phase *Z*⊗*Z* at rate ω while the coherence of each path pair decays as exp(−Γ*t*). Partial transposition gives lowest eigenvalue ¼(1 − d² − 2d sin ω*t*), with d = exp(−Γ*t*). For 0 < ω*t* ≤ π/2 the pair is therefore entangled exactly when
$$\sin\omega t>\sinh\Gamma t .$$
If Γ ≥ ω, no entanglement ever forms. For masses of 10⁻¹⁴ kg, path separation 250 μm and centres 450 μm apart, on one line,
$$\omega=\frac{Gm^2}{2\hbar}\left(\frac1{L-d}+\frac1{L+d}-\frac2L\right)=0.063\ \mathrm{s^{-1}}.$$
Seeing entanglement through gravity in that setup would exclude the absolute-geometry reading under its stated assumption, and any sealing of these paths faster than about once per 16 s. Not seeing it would not establish sealing, since ordinary noise has the same effect. This is a constraint on an added postulate, not a prediction of the two laws.

## 5. Verdict and open points

**Decision:** the papers adopt the relative reading. It needs no new physics, removes the conflict between Papers 2 and 3, and uses the promise already defined for Law 2. Its price is that the series gives up a single history shared by every possible group, and gains no distinctive prediction here.

Still open:

1. **The tolerance ν and the reach are inputs.** Paper 3 shows that finite radiation never gives exactly *V* = 0.
2. **Groups with different reach may not share one history.** Promises in force together obey the proposition. Whether a rule can join histories after some promises have been erased is not shown.
3. **Which outcome occurs.** Paper 3's relay controls show that a reversible copy and a random selection can look identical within a restricted reach. The definition does not choose between them.
4. **When commitment occurs.** The scale makes it permitted, not required or timed.

**Checked:** 4,000 random recordings against the bound; Paper 3's recovery values and relay rows; copies held by 1–6 parties; the entanglement condition in 320 cases. **Not checked:** the horizon and collector rows use Paper 3's results without recomputing them, and nothing here is formalized in Agda or included in the 121-target replay.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_commitment.py
~~~
