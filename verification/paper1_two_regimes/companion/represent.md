# What survives when a client receives a projected answer?

This [native replay](represent.rs) continues the [indexed projection probe](project.md). In the reference extension a matching call returns the first input. In the archived checker $R$ is an opaque declaration. We compare two assignments to the same slot and test what happens after separately supplying an implementation for $R$. The checker receives no new computation rule.

## Three contexts and two assignments

Take $A=P(\star)$ and share the declarations

$$
P:[U]\mathcal U_0,\quad v,w:A,\quad Q:[A]\mathcal U_0,\quad
d:[a:A]Q(a),\quad h:[A,A]A.
$$

The [generic context](represent.rs#L94) adds a payload $X:A$. The mixed context adds $z:U$ and $R:[U,A]A$ to the shared declarations. The old target adds only $z:U$.

Put $T_i(x,y)=R(i,C_i(x,y))$ where $C_i$ is the [function-valued code](fun-index.md). For each $(x,y)$ in $(v,w),(w,v)$ and each $i$ in $z,E(\lambda t.U,\star,\star),\star$ use [typed maps](represent.rs#L134) sending $X$ to $T_i(x,y)$ or to $x$ in the mixed context. The two normalized maps differ in all six cases.

As a positive control, sending $X$ to $x$, $(\lambda a:A.a)(x)$ or $\mathrm{fst}(x,d(x))$ yields identical normalized maps, including digests. The pair has type $\Sigma(a:A).Q(a)$. Replacing $x$ by its beta expansion inside the opaque packet also preserves its map.

## Eight clients

The [driver](represent.rs#L359) applies each map both to the original generic judgment and to its normalized result. Both routes check against the independently written client at the actual input. The [stock comparison](represent.rs#L253) then asks whether the two assignments give the same output in the mixed context. At a common type it checks equality and transfer of evidence at a fresh predicate in both directions. When the types differ, it tests the types at a fresh predicate and checks that each value fails at the other type.

Write $p(t)=(t,d(t))$ at the dependent pair type above. Here are the [client expressions](represent.rs#L159) and the counts across the six cases.

| Expression | Equal result types | Equal normalized replies |
|---|---:|---:|
| $(\lambda a:A.h(a,a))(X)$ | 6 | 0 |
| $(\lambda a:A.w)(X)$ | 6 | 6 |
| $\mathrm{fst}(p(X))$ | 6 | 0 |
| $\mathrm{snd}(p(X))$ | 0 | 0 |
| $\mathrm{snd}((X,w):A\times A)$ | 6 | 6 |
| $\lambda a:A.d(h(a,X))$ | 0 | 0 |
| $\lambda b:Q(X).w$ | 0 | 0 |
| $\lambda a:A.\mathrm{snd}(p(h(a,X)))$ | 0 | 0 |

The two discard cases account for all 12 stock agreements in 48 trials. In particular a constant function body can leave a difference in the domain of its binder. The public spelling of the packet requires Functions. All four pair clients require Sums as written, even the one that discards $X$.

[Assigning](represent.rs#L143) $R$ to $\lambda i:U.\lambda u:A.x$ in each case makes every client agree with the direct assignment $X\mapsto x$ in the old target. Assigning the opposite constant $y$ leaves only the 12 discard agreements. The successful constant depends on the first input. It supplies the answer in advance and does not implement a uniform reader.

## Dependent cuts and lifts

The [cut test](represent.rs#L290) adds $e:Q(X)$ and eliminates the new variable with $e\mapsto d(X)$. This cut followed by $X\mapsto T_i(x,y)$ agrees with lifting that assignment and then cutting with $d(T_i(x,y))$. Each of the six pairs of composites has equal normalized images, source, target and digest.

The [lift test](represent.rs#L312) instead extends the generic context successively by

$$
e:Q(X),\qquad B:[Q(X)]\mathcal U_0,\qquad b:B(e).
$$

At each depth, the lifted assignment $X\mapsto T_i(x,y)$ followed by the lifted constant implementation for $x$ equals the lifted direct assignment $X\mapsto x$ in the old target. All 18 comparisons include equality of digests. At the deepest level both routes give the same checked judgment for $b:B(e)$.

Keeping $R$ opaque, the contexts obtained by assigning $X$ to $T_i(x,y)$ or to $x$ already differ at $e$. At all 18 levels the identity images between those contexts give `Unknown(KernelCouldNotCertify)` in each direction. These are failures of the specific identity assignments. The experiment does not classify all possible maps between the contexts.

## Reproduction

Run [represent.ps1](represent.ps1) from the workspace root.

~~~powershell
& .\verification\paper1_two_regimes\companion\represent.ps1 -Repository 'C:\DEV\old atomic folders\atomic-m1-integrated'
~~~

The launcher builds core commit `2f7145be3ce89fa282378fb5fd59014fc309363a` with Rust 1.88.0 offline using locked dependencies. It checks companion source hashes and [reopens the archived inputs](generic.rs#L94). The [driver](represent.rs#L5) issues and replays in separate processes and confirms the public worlds are unchanged. Two clean builds produced byte-identical files.

| Artifact | SHA-256 |
|---|---|
| `source.json` | `B4C1E45B6F14BF660475EB85D12C28334213B1FCDF417D9E34648AB329BF608B` |
| `represent.json` | `44EF7F5EF8BE5D19E0B94DC26C9D9BB1FD37AB12115E6A22DD27D0CCC8504077` |
