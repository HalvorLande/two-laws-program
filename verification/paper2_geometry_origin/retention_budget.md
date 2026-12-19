# How many bits must survive between reports?

19 December 2026 · A21.1 · [Exact enumeration](verify_retention_budget.py) · [Gemini B20](../probes_b/narrow_bandwidth_and_retention_probe.py) · [A20 actuator](actuator_memory.md)

**A four-report window does not specify a storage budget.** With a live five-bit display, a three-bit shift register suffices to recover the rotating eight-bit word continuously from the fourth observation onward. Cover the display before asking and the observer needs eight retained bits. A one-bit summary can still answer a question about all eight bits.

## 1. Count the bits at the query

Let X be a uniform eight-bit word. At each step read the low five bits, then rotate right once. Fix a known horizon $L\ge1$ and an M-bit register. Count the entire persistent data-dependent state. The measurement schedule and query time are public, with no external notes or action channel. The goal is exact recovery of the current word, equivalently X by a known inverse rotation. We count the live input separately from the stored bits.

The reports reveal exactly $d=\min(8,4+L)$ independent bits, since each new window contributes one fresh bit up to saturation. Each final decoder input can name at most one initial word correctly. Even with private coins the following optima hold by fixing the coins and averaging.

| At answer time | Maximum probability of exact recovery |
|---|---:|
| Report gone, M bits remain | $2^{\min(M,d)-8}$ |
| Current report visible in addition to M bits | $2^{\min(5+M,d)-8}$ |

**Attainment after erasure.** Keep the first M of the d revealed bits, up to availability. Take the initial low five and append the high bit of each later report until full. Guess zero for missing bits. This schedule uses an external phase. A hidden counter would have to be charged.

**Attainment with live input.** Save the most recent $\min(3,M)$ departing low bits in order. They fill slots immediately above the live window, newest at bit 7, next at bit 6, oldest at bit 5. Unavailable positions are guessed zero. This rule needs no counter. The three-bit implementation plus the live display uses eight bits at the query. Under a strict five-bit total cap even arbitrarily many reports cannot give perfect post-query recall of a fair eight-bit word.

**One forecast versus continual forecasting.** At the fourth report, the first report's low bit is the only extra bit needed to predict the fifth report. A different one-bit strategy stores the XOR of the first three departing bits, then combines it with the fourth report's parity to recover the parity of X. These are separate designated queries. For uninterrupted exact next-report prediction from the fourth report on, fix the current display. Its eight possible completions generate eight distinct next-three-report sequences. If two completions shared the same retained state, the same next prediction must be right for both. Feeding this correct report back gives the same next state, forcing identical forecasts thereafter, a contradiction. Hence three retained bits are necessary and sufficient for the continuous task too.

## 2. Audit of the four B20 curves

For deterministic dynamics, the next report is fixed given X. The entropy chain rule gives
$$
H(Y_L\mid Y_{<L})=H(X\mid Y_{<L})-H(X\mid Y_{\le L}).
$$
Thus these two plotted quantities are linked. They would differ by a conditional noise term for genuinely stochastic emissions. For uniform initial data the four B20 examples give the following residual ambiguity for every $L\ge1$.

| Dynamics | Bits remaining | Reason |
|---|---:|---|
| Increment mod 64 | 1 | Initial words 32 apart never separate on the display |
| Exchange high and low bits | $\max(0,2-L)$ | The second report shows the hidden bit |
| Rotate eight | $\max(0,4-L)$ | Three new bits become visible |
| Fixed high bit and rotate seven | $1+\max(0,3-L)$ | Two new bits become visible, the eighth never does |

The script checks integer fiber cardinalities and equal branch sizes through L=9, and both streaming constructions for all 256 words, M=0 through 8 and L=1 through 12. The all-horizon argument uses the explicit permutations. No generic delay-embedding assumption is needed.

## 3. Which wire is the bottleneck?

B20's Agda inequalities compare the stated traffic counts. The experiment must additionally specify which transmissions take place.

- **Shared reduction and distribution.** An associative five-bit aggregate sent up and down a tree costs $2(K-1)B$ bit-hops. A separate hub costs $2KB$ on a star. A participating module can also serve as the root. Traffic alone leaves depth, parallel links and fan-out open.
- **Private payloads.** For a single serial uncoded forwarding channel of B bits per round, $K(K-1)$ independent directed packets of B bits require that many slots. The same lower bound applies to a single input cut that must convey the complete packet collection to a previously uninformed hub.
- **Broadcast control.** Give the hub the packets in advance, count only outbound broadcasts and let each receiver know its outgoing packets. For each pair broadcast $m_{ij}\oplus m_{ji}$. Both endpoints can decode. This takes exactly $K(K-1)/2$ slots for independent uniform packets. To see optimality, give a decoder all messages from larger to smaller indices. It can simulate the largest receiver, then the next largest, and so on, because at each step all of that receiver's outgoing messages are known. Thus the broadcast must distinguish all remaining packets. This example assumes no additional confidentiality requirement and does not make the input traffic free.

**Five-bit aggregate.** The implemented local statistic is popcount modulo 32. Modulo addition commutes with summing the local counts, so all inputs give the exact same global decision. The 2,000 sampled trials are a check. Reducing 64-bit input and 64-bit return to five bits each gives $128/10=12.8$ times lower traffic. If both hubs already send only the same five-bit decision back, the ratio is $(64+5)/(5+5)=6.9$. Local reduction also works on the tree. The 59-bit width difference is not a measurement of Shannon entropy lost.

## 4. What if the polarity estimate is wrong?

For B20's uniform independent goal and polarity, compare the same fixed four observed goal bits with an independent symmetric estimate error q. Trusting the estimate costs $1/2+4q$ expected Hamming errors, with exact match probability $(1-q)/2$. Inverting it when $q>1/2$ replaces q by $\min(q,1-q)$. The observed bits are optimally corrected coordinate by coordinate, and the unseen fifth bit is fair. At zero error this gives 90% accuracy and a tie at 50% whole-word success against the five-bit direct map. At $q=1/2$ the split loses on whole words, 25% versus 50%, and ties on per-bit score. The test assumes a separately acquired estimate. A sensor with direct access to both p and g could deliver the correct five-bit command itself. The architectural boundary determines the comparison.

~~~powershell
python -B -X utf8 verification/paper2_geometry_origin/verify_retention_budget.py
if ($LASTEXITCODE) { throw 'A21 retention failed' }
~~~
