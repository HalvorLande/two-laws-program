# Which budget does a nonlocal box break?

19 December 2026 · A8.1 · [Exact controls](verify_box_inventory.py) · [Partner budget](partner_budget.md) · [B7 proof](../../proofs/agda/SelectionDepth/PRBillingAndGHZ.agda) · [B7 probe](../probes_b/pr_box_billing_and_ghz_probe.py)

B7's three finite Agda statements hold. The share identity assumes the two parity relations. The equality lemma concerns a deterministic one-way bit. The GHZ contradiction concerns local tables with no communication. The physical and economic conclusions depend on how those resources are obtained.

## 1. Equality with a finite inventory

Take fresh $n$-bit strings, exact output at Bob, a cut of length $L>0$, $c$ worst-case signalling bits, and at most $m$ independent binary PR boxes. Price the signal at $L$ per bit and the box at $\beta\ge0$. Assume a publicly ordered sequence of box slots with local adaptive inputs and an ordinary public communication tree. No uncharged input-dependent timing, box identities or speaker choices. Count local work separately.

* A perfect box has a fair Alice output $p$ and Bob output $q=p\oplus xy$. B7's input-dependent masks suffice to check a parity identity, but would signal if used as the physical box distribution. The [independent test](verify_box_inventory.py) exhausts all input pairs **and all fair-mask paths** for $n=2,3,4$ (64, 1,024 and 16,384 paths). B7's tree sends one final bit and uses $2(n-1)$ boxes and $7n-5$ local operations by its own convention. The bit still travels $L$ hops.
* To lower-bound inventory, simulate each PR slot with a shared fair mask and one extra bit from Alice carrying the box input. Fix the randomness on a successful branch for all inputs, possible for exact finite protocols. The ordinary deterministic rectangle argument gives $c+m\ge n$. Also $c\ge1$ by no signalling. Thus with a fixed stock $M$, $c\ge\max(1,n-M)$. A one-shot panel with enough perfect boxes can still win. A fixed finite stock cannot collapse the marginal scaling for arbitrarily large panels.
* Consequently $Lc+\beta m\ge L+(n-1)\min(L,\beta)$. For $\beta=\gamma L$ with **any fixed** $\gamma>0$, optimal cost is $\Theta(nL)$ in this model, including $\gamma<1/2$. The B7 tree and plain transmission cross at $L/2$ for $n>1$. This is a comparison of two constructions. The general bound guarantees no saving for $\beta\ge L$ and leaves optimality in between unresolved. End-to-end marginal price $2\beta$ need not be zero. Local gate costs and replenishment can move the comparison.
* Any $\epsilon<1$ in the nonnegative isotropic PR family has full output support. For exact finite protocols the history of all-zero box outputs has positive probability on every input, even with adaptive choices. Replace all boxes by those local constants. One recovers an exact ordinary protocol, so $c\ge n$. The discontinuity at a perfect box concerns **zero error**. A small permitted error changes the question.

**Independent check of the entanglement-assisted comparator.** Allow shared finite-dimensional entanglement and classical messages only. At a fixed accepting transcript, local instruments with the transcript hardwired give subnormalized Bob states $0\le X_x\le\rho_B$ from Alice's branch and effects $0\le F_y\le I$ for Bob's branch ending in acceptance. Indeed Alice's branch is trace nonincreasing, and all Bob operations commute past it at fixed transcript. Exactness gives $\mathrm{tr}(X_x F_y)=0$ for $x\ne y$, hence their supports are orthogonal. Order the strings, let $P_i$ project onto the span of the first $i$ state supports, and $P_0=0$. Then $F_i\le I-P_{i-1}$ and
$$
\mathrm{tr}(X_i F_i)\le \mathrm{tr}(X_i(P_i-P_{i-1}))\le\mathrm{tr}(\rho_B(P_i-P_{i-1})).
$$
Summing gives at most one unit of diagonal acceptance per transcript. Exact equality needs $2^n$ units across at most $2^c$ transcripts, proving $c\ge n$. This proof allows feedback in a binary communication tree. Quantum messages, hidden timing and errors are separate models.

## 2. Information causality and the choice of channel

Write $F(z)=\ln 2-h((1+z)/2)$ in nats for binary entropy $h$. Integrating the power series of $\operatorname{atanh}$ gives
$$
F(z)=\sum_{j\ge1}\frac{z^{2j}}{2j(2j-1)},\qquad
z^2/2\le F(z)\le(\ln 2)z^2\quad(0\le z\le1).
$$
The sum of the coefficients is $\ln2$. The noiseless one-bit random access tree scores $2^kF(\epsilon^k)$ versus $\ln2$. This proves the all-depth threshold analytically. At $2\epsilon^2\le1$ it never exceeds capacity. Above that boundary the lower bound eventually exceeds it. The sum refers to alternative choices of index, not simultaneous decoding. Requiring this inequality is an extra principle. A finite bit pipe alone does not impose it.

Rational upper and lower remainders in the script avoid subtracting near-equal floats. For $\epsilon=0.80,0.75,0.72,0.71,0.708$ the first violating depths are **1, 3, 10, 40, 130** respectively. The last needs $2^{130}-1$ boxes for this tree. A 40-step loop cannot certify the general threshold. The independent-copy majority recursion instead has derivative $3\epsilon^2/2$ at zero. Its gain threshold is for that amplifier. Failure of this recursion does not exclude other bounded-error protocols.

**One-box control.** [Miklin and Pawłowski, Information Causality without Concatenation](https://arxiv.org/abs/2101.12710) allow a noisy classical channel. Given bits $u,v$, input $u\oplus v$ and index $y$ to a noisy PR box, send $u\oplus p$ through an independent symmetric channel of bias $\delta$, and decode with $q$. Each requested bit has bias $\epsilon\delta$. The comparison is now $2F(\epsilon\delta)$ versus $F(\delta)$. The ratio tends to $2\epsilon^2$ as $\delta\to0$ by the positive series. One box suffices for any strictly superquantum bias given a suitably weak channel and a **capacity** budget. The exact check certifies a violation at $\delta=1/16$ for both 0.72 and 0.708. This changes the benchmark. It does not reduce the number of physical hops, and certifying small biases experimentally requires repetitions.

## 3. What GHZ separates

Under the even-parity promise the settings are $(a,b,a\oplus b)$, independent of the hidden state but mutually constrained. The target output XOR is $a\lor b$. The local ceiling is 3/4 for uniform promised settings. The eight supports in the actual toy calculation give all positive parities before relabeling. Three independent controls reach 4/4.

1. Alice sends her setting to Bob, who outputs $a\lor b$, with both other outputs zero. One directed bit suffices at cost $L$ for that link. This is the parity task, with no demand for additional receipts.
2. A perfect PR box on $a,b$ gives outputs $p,q$. Announce $a\oplus p,b\oplus q,0$ locally. The XOR is $a\oplus b\oplus ab$.
3. Three **real** two-level systems in $(|000\rangle-|011\rangle-|101\rangle-|110\rangle)/2$ with setting zero measuring Z and one measuring X give eigenvalues $+1,-1,-1,-1$ for ZZZ, ZXX, XZX, XXZ. Integer signed permutations verify all components. The complex Y representation in B7 is sufficient, but the game itself does not require complex amplitudes. Real quantum composition still lacks local tomography.

Thus GHZ excludes local tables under the stated isolation conditions. A choice among winning realizations needs more structure, even with a posted parity obligation.

Run from the repository root with Python 3.10+.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_box_inventory.py
~~~
