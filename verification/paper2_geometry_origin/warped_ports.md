# When a change in record load bends a port metric

19 December 2026 · A8.2 · [Exact checks](verify_warped_ports.py) · [Rigidity lemma](../../proofs/agda/RecordGeometry/WarpedPorts.agda) · [Common-cone criterion](port_cones.md)

**Result.** Put the same set of positive conductances on the same square torus in two ways. Varying the delay of a vertical port along the vertical direction gives a flat metric. Varying it across the horizontal direction produces a signed angular defect at some vertex for **every nonconstant periodic profile** under the face rule below. Two fields can see exactly the same curved low-frequency cone while differing in their first possible signal arrival and even in their massive free fall.

## 1. From records to an optical metric

Use an $N\times N$ periodic grid of spacing $h=2/N$, unit inertia, and positive symmetric stiffness per undirected edge. A vertical edge with load $H$ carries $c_y=(1+H)^{-2}$, while $c_x=1$. Each of two scheduled local seals adds $b(s)/4$ to the affected record, with
$$
b(s)=\max(1-4s^2,0)^4,\qquad f(s)=1+\lambda b(s),\qquad
\lambda=0,\ 1/4,\ 1/2.
$$
The coordinate $s$ runs from $-1$ to $1$ periodically. This is a $C^3$ stripe, localized in one direction. The sites can store their increments in advance. Synchronization, the price-to-stiffness formula and the stripe are inputs. No global feedback or selection of this profile is inferred.

The frozen massless symbol on a locally uniform patch is
$$
\ell(q)=4\sin^2(q_x/2)+4c_y\sin^2(q_y/2).
$$
Thus for $q=hk$, the quadratic coefficient of $\ell/h^2$ is $A=\mathrm{diag}(1,c_y)$ and $g=A^{-1}=\mathrm{diag}(1,f^2)$. This is a local principal symbol, not the homogenized response of an entire periodic cell. Across a varying edge field use one stiffness shared by both endpoints in the divergence stencil. Treat $h/\sqrt{c_e}$ as the optical length of a port. We specify a piecewise Euclidean face rule to transport directions between edges. Graph hop distance by itself gives neither this angle nor this metric. The unit-inertia divergence operator need not equal the metric Laplacian in its lower-order terms.

**Flat control.** On the edge from row $j$ to row $j+1$, take $s=jh-1$. Rectangles have width $h$ and height $h f_j$. The Euclidean development $(ih,Y_j)$ with $Y_{j+1}-Y_j=h f_j$ gives zero angular defect everywhere, and $Y(y)=\int^y f(t)\,dt$ flattens the smooth metric. The period in Y can change. Flatness is local, and this need not preserve the moduli of the original square torus.

**Curved experiment.** On all vertical edges in column $i$ take $s=ih-1$. The graph and the multiset of conductances match the control exactly. The metric is $dx^2+f(x)^2dy^2$. With the orthonormal coframe $dx,f\,dy$, the rotation connection has component $-f'(x)dy$ in the convention giving
$$
K=-f''/f,\qquad \int_{[a,b]\times[0,w]} K\,dA=w[f'(a)-f'(b)].
$$
The second expression gives the signed return angle modulo a full turn. At the crest $K(0)=32\lambda/(1+\lambda)$. This curvature cannot be removed by changing coordinates.

## 2. Exact finite mesh holonomy

Glue an isosceles trapezoid per cell with vertical parallel sides $h f_i,h f_{i+1}$ and two legs of length $h$. This choice fixes a diagonal metric absent from the bare graph. Set $z_i=(f_{i+1}-f_i)/2$ and require $|z_i|<1$. Horizontal separation in the developed face is $h\sqrt{1-z_i^2}$. The tilt $\beta_i=\arcsin z_i$ gives the left corner angles $\pi/2+\beta_i$ and right angles $\pi/2-\beta_i$. The four incident corners yield the signed deficit
$$
D_i=2(\beta_{i-1}-\beta_i),\qquad
\operatorname{sign}D_i=\operatorname{sign}(2f_i-f_{i-1}-f_{i+1}).
$$
It is also the frame rotation around that vertex modulo $2\pi$. The sum over the torus telescopes to zero. Every nonconstant periodic profile has defects of both signs. Indeed, at a maximum zero defect forces both neighbors to tie. Continue around the cycle. [WarpedPorts](../../proofs/agda/RecordGeometry/WarpedPorts.agda) checks this maximum propagation on the unrolled sequence for rational widths after clearing denominators. The trigonometry and the passage to a smooth limit are external arguments.

Assign one quarter of each incident trapezoid to the vertex. At the symmetric peak $z=z_{i-1}=-z_i>0$, the density is
$$
K_h=\frac{4\arcsin z}{h^2(f_i+f_{i-1})\sqrt{1-z^2}/2}.
$$
At general smooth points $z_i=O(h)$, so the derivative of arcsine between adjacent tilts is $1+O(h^2)$. Then $D_i=-h^2 f''(x_i)+o(h^2)$ and vertex area is $h^2 f_i+o(h^2)$. The defect shrinks, but the curvature density tends to $-f''/f$.

The [rational checks](verify_warped_ports.py) use seven positive arcsine terms with omitted tail bounded by $z^{15}/(1-z^2)$ and $1-z^2\le\sqrt{1-z^2}\le1-z^2/2$. These are outward-rounded **enclosures** at load $1/2$.

| N | Lower | Upper | Flat control |
|---:|---:|---:|---:|
| 16 | 10.11212 | 10.12854 | 0 |
| 64 | 10.63196 | 10.63205 | 0 |
| 512 | 10.66612413 | 10.66612416 | 0 |
| Smooth limit | $32/3$ | $32/3$ | 0 |

## 3. What changes when the records change?

Let $L_t$ be the dimensionless weighted graph Laplacian just after the current seals. With $\nu=\Delta t/h=1/4$, evolve
$$
u_{t+1}=2u_t-u_{t-1}-\nu^2 L_t u_t.
$$
This is reversible on pairs given the recorded stiffness history. It leaves the seals intact. For fixed $L$ the staggered energy
$$
E_L(u,v)=\frac{\|u-v\|^2}{2\nu^2}+\tfrac12 u^T L v
$$
is conserved by symmetry of $L$. Substituting the recurrence gives the exact switch work
$$
E_{L_t}(u_{t+1},u_t)-E_{L_{t-1}}(u_t,u_{t-1})
=\tfrac12 u_t^T(L_t-L_{t-1})u_{t-1}.
$$
Starting with the same unit impulse at the crest on both initial slices of a $16^2$ grid, the two updates and one hold give $-9/25,-1661/11250,0$. A closed model would have to account for the opposite balance. The identity supplies no rule for which records get written and no source equation analogous to Einstein's.

## 4. Three distinct tests of universality

1. **Principal cone.** Scaling both stiffness and inertia by three keeps the normalized quadratic form. With identical clocks, changing the vertical coupling from $c_y$ to $c_y^2$ instead gives squared vertical speeds $4/9$ and $16/81$ at the loaded crest, although the unloaded species agree. The common record alone does not determine how each species couples.
2. **Dispersion and strict reach.** On the *same* variable operator compare $L$ with $L+L^2/4$. For a frozen eigenvalue $\ell$, $4\sin^2(\omega\Delta t/2)=\nu^2(\ell+\alpha\ell^2)$ for $\alpha=0,1/4$. Since $0\le L\le8I$, both stay below the high-frequency stability threshold 4 at fixed load. The correction in the continuum spatial operator is order $h^2$ on smooth fields. Both share the same quadratic cone. They split at finite frequency, and at the site two horizontal hops from a unit impulse the first tick gives exactly $0$ versus $-1/64$ with zero previous slice. This is a wider stencil. Stability for arbitrary switching does not follow from frozen stability.
3. **Weak equivalence.** Even exact null agreement leaves the lapse unspecified. In the static smooth model consider two possible species metrics $G_s=N_s(x)^2(-dt^2+dx^2+f^2dy^2)$ with $N_1=1,N_2=f$. They have identical null cones. Assuming geodesic motion, at initial rest $d^2x/dt^2=-\partial_x\log N_s$ since $\Gamma^x_{tt}=\partial_x\log N_s$. At $x=1/4,\lambda=1/2$ this gives $0$ and $864/593$ in the same coordinates. Equivalently a massive ray Hamiltonian has $\omega^2=k_x^2+k_y^2/f^2+m^2 N_s^2$. This is a separate analytic countermodel, not a massive trajectory measured in the stencil. A shared light cone alone cannot fix relative clocks or universal free fall.

**Next test.** Require the same local transaction to set both the mass scale and the clock used by two species, then test whether the relative lapse can still vary. Compare against a constant-ratio control, which gives identical accelerations. Separately price the switch work in the record ledger. These are independent constraints on a candidate gravity bridge.

Run from the repository root with Agda 2.8.0 and Python 3.10+.

~~~powershell
agda --transliterate --ignore-interfaces --safe --without-K --no-libraries -i proofs/agda proofs/agda/RecordGeometry/WarpedPorts.agda
python -B -X utf8 verification/paper2_geometry_origin/verify_warped_ports.py
~~~
