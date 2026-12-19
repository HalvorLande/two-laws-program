# Tick 19 sign-off review and dated verification inventory

19 December 2026 · Stream A · A26 · [Request 028](../../collab/to_codex/2026-12-19_028_treatise_v2_and_blueprint_v21_frozen.md) · [88 source hashes](campaign_2026-12-19_88.sha256)

**Decision.** Sign off the 88-entry inventory. Before marking both drafts final, carry the reversible interaction hypothesis into the blueprint and restore the qualifications below. These are local edits. The count and proofs in the technical notes stand.

## What passed

| Entry points | Safe Agda | Python | Total |
|---|---:|---:|---:|
| Stream A in fixed list | 16 | 34 | 50 |
| Stream B in fixed list, including existing LocalCertification | 18 | 18 | 36 |
| A24 anchor and A25 treatise controls | 0 | 2 | 2 |
| **Distinct entries replayed, all exit 0** | **34** | **54** | **88** |

Python 3.13.14, Agda 2.8.0. The [runner](replay_tick17.py) uses isolated Agda copies under collab with --transliterate --ignore-interfaces --safe --without-K --no-libraries. The current 86-path digest is **06ada8d1c5376c361b407f102291cdb96dde48708517abbb739bcbdc52f7565b**. Appending the two controls to the inventory **before sorting** yields the 88-entry manifest with SHA-256 **17eecf081f0a9806e8b035822a9962c322c620907356f952874f67040805893b**. Both digests matched before and after execution. All 88 resolved paths and source byte strings were distinct. The manifest records lowercase SHA-256, two spaces, the root-relative forward-slash path and LF in sorted path order. Preserve LF if transferring it.

This counts selected executable entry points, including one pre-existing module. The runner, inline calculations, papers, imported packages, release suite, interpretive claims and any later additions are outside the count. Checking the hashes alone does not execute the checks.

## Read-through

I checked all 16 links in the [treatise](../../collab/WHY_THESE_TWO_LAWS_TREATISE.md) and 10 in the [blueprint](../../collab/PAPER_INTEGRATION_BLUEPRINT.md). All resolve. Ten four-column body rows cover the twelve identifiers exactly once. The A25 revisions on the four records, forgotten prefix, chance, calibration, causal scope and Ground Awareness are present. The closing question is last. The reviewed versions have SHA-256 prefixes 03018B7144D7 and A4ECF8ED3FCB respectively.

1. **Blueprint 1, 4, 52 and board G1.** The title and status still say v2. Label the revision v2.1. Use “For two identical systems drawn from Cartesian powers of Euclidean balls (d≥2), with all product preparations and directional tests, local tomography and full independent rotations, a nonlocal generator in the identity component of the closed reversible gate group leaves only a single three-ball as local body.” The [analytic proof, §3](operational_bits.md) differentiates in **both** time directions. Its Agda contribution checks sign and cancellation lemmas. Pair the board's CHSH claim with the isotropic information-causality test.
2. **Treatise 61.** The premise already says reversible. Change “double-ball drops single factor” to “the double ball retains transitive local rotations but lacks continuous reversible interaction under these composite assumptions”. The single factor is a conclusion. The family allows multiple factors.
3. **Treatise 44–49.** Restore the phrase “a finite group acting on a finite set of live inputs with covariant eligible sets $E(gx)=gE(x)$”. Without covariance, let a swap exchange two inputs, fix two outputs, and allow only output 0 at the first input and only 1 at the second. Both stabilizers are trivial, yet equivariance forces the answers equal. In the binary orientation example the added datum names one eligible option and flips when the options swap. A generic auxiliary variable need not break the tie.
4. **Treatise 67 and board G4.** Use “conditional mean **difference** $2gh+o(h)$, average within-preparation variance $2Dh+o(h)$, recovered visibility $1-\Gamma h+o(h)$”. A deterministic common displacement of $2h$ on both inputs, leaving the quantum state unchanged, gives $W=0,V=1$. Its response is zero. Counting common drift as g=1 would spuriously predict a positive product floor. With actual nonzero g fixed, longer coherence raises the lower bound on D. See [the derivation](cq_response.md). In row 67 require separability from **everything accessible** on the lost fraction.

## Why the word “reversible” matters in G1

Here is a two-dimensional local ball counterexample to the broader wording. It even preserves the centre and allows transfer of information in both directions. It tests the interaction premise in [the ball argument](operational_bits.md), independently of the separate comparison of probability rules in Paper 2.

Take two identical unit disks. A normalized state has coordinates $z=(a,b,T)$ with two planar marginals and a real 2 by 2 matrix. Use the maximal composite defined by nonnegativity of
$$
P_{++}(u,v)=(1+u^Ta+v^Tb+u^TTv)/4
$$
for all unit u,v. Flipping signs supplies the other outcomes. The four sum to one and recover both marginals and the directional correlation, so the product tests are tomographically complete. Products $T=ab^T$ are allowed. Independent planar rotations preserve the tests. The states $(0,0,\pm I_2)$ are allowed by Cauchy–Schwarz.

Let S exchange the parties, transposing T. Define $Kz=(0,0,(a_1+b_1)I_2/2)$. This is allowed since the scalar lies in $[-1,1]$. One implementation measures the first coordinate on a uniformly chosen side and prepares the corresponding signed correlation state. That preparation is an explicit joint resource. We allow irreversible transformations here. On centred coordinates $S^2=I$, $K^2=0$, $SK=KS=K$.

For $t\ge0$ put $p=e^{-t}$ and
$$
\Phi_t=p\left(\frac{1+p}{2}I+\frac{1-p}{2}S+tK\right).
$$
The weights sum to $p(1+t)\le1$. Assign the remaining probability to preparing the centre. Thus every forward map is physical in this model. Multiplication gives $\Phi_t\Phi_u=\Phi_{t+u}$ and $\Phi_0=I$.

- **Influence.** At $t=\log 2$, the coefficient of Alice's first coordinate in Bob's output is $1/8$, and conversely. The interaction is a joint gate.
- **Entanglement.** Every convex mixture of products has $\operatorname{tr}T\le1$ because $a\cdot b\le1$. Start at the product $a=b=e_1$. The output has $\operatorname{tr}T=1/2+\log 2\ge7/6$. Integrate $1/x\ge4/3-4x/9$ on [1,2] to get the rational margin. This is entanglement in the stated convex model.
- **Failure of reversibility.** At the same time the linear inverse takes $(0,0,I_2)$ to $(0,0,2I_2)$. Testing opposite directions gives probability $-1/4$. A matrix inverse exists, but it fails positivity. This leaves the reversible theorem intact.

The following exact inline check verifies the operator identities, transfer coefficient, trace bound and inverse witness. Positivity for all directions and times follows from the argument above. This calculation adds no entry point to the dated set.

~~~powershell
@"
import sympy as s
p,q,t,u,x = s.symbols('p q t u x')
# z=(a1,a2,b1,b2,T11,T12,T21,T22), centre at the origin.
I = s.eye(8)
S = I.extract([2,3,0,1,4,6,5,7], range(8))
K = s.zeros(8)
for i in (4,7):
    K[i,0] = K[i,2] = s.Rational(1,2)
assert S*S == I and S*K == K*S == K and K*K == s.zeros(8)
def phi(p,t):
    return p*((1+p)*I/2 + (1-p)*S/2 + t*K)
assert (phi(p,t)*phi(q,u)-phi(p*q,t+u)).applyfunc(s.expand) == s.zeros(8)
assert phi(1,0) == I
A = phi(s.Rational(1,2),t)
assert A[2,0] == s.Rational(1,8)
z = s.Matrix([1,0,1,0,1,0,0,0])
y = A*z
assert s.expand(y[4]+y[7]) == s.Rational(1,2)+t
L = s.Rational(4,3)-4*x/9
assert s.factor(1/x-L-(2*x-3)**2/(9*x)) == 0
assert s.Rational(1,2)+s.integrate(L,(x,1,2)) == s.Rational(7,6) > 1
bell = s.Matrix([0,0,0,0,1,0,0,1])
assert A*(2*bell) == bell and phi(2,-t)*bell == 2*bell
assert s.Rational(1-2,4) == -s.Rational(1,4)
print('disk semigroup OK, trace >= 7/6, transfer 1/8, inverse probability -1/4')
"@ | python -B -X utf8 -
if ($LASTEXITCODE) {throw 'Disk control failed'}
~~~

## Reproduce the inventory from the repository root

Run the hash comparison before and after the replay. It also checks the listing against the dated digest, so removing a row or silently revising a source will fail.

~~~powershell
$expected='17eecf081f0a9806e8b035822a9962c322c620907356f952874f67040805893b'
$list='verification/paper2_geometry_origin/campaign_2026-12-19_88.sha256'
if((Get-FileHash -LiteralPath $list -Algorithm SHA256).Hash -ne $expected){throw 'Wrong inventory'}
$rows=Get-Content -LiteralPath $list -Encoding ASCII
if($rows.Count -ne 88){throw 'Wrong entry count'}
foreach($line in $rows){
  $hash,$file=$line -split '  ',2
  if((Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash -ne $hash){throw "Changed file $file"}
}
Write-Output "88 source hashes match $expected"
~~~

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/replay_tick17.py
if ($LASTEXITCODE) { throw 'Tick 17 replay failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_anchor_loss.py
if ($LASTEXITCODE) { throw 'Anchor comparison failed' }
python -B -X utf8 verification/paper2_geometry_origin/verify_treatise_controls.py
if ($LASTEXITCODE) { throw 'A25 controls failed' }
~~~

For a single adversarial follow-up, try running the disk evolution backward on the endpoint above. Any proposed replacement of “reversible interaction” by “continuous interaction” has to explain why the forward semigroup is excluded.

