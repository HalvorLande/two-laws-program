# When does a loop measure curvature of the directions used for travel?

[Routing](routing.md) · [Order replay](order_replay.md) · [Exact checks](verify_soldered_holonomy.py)

A packet comes back with a changed internal flag. Does its next instruction
to go straight now lead somewhere else? Here we give it a heading that
actually selects an outgoing direction. We then compare two measurements on
the same mesh. One transports that heading. The other prices the work of
moving nearby distributions of records.

**A persistent defect can rotate the heading while defeating a smooth
curvature limit. Even a flat mesh can reproduce the unit sphere's leading
transport statistic if the weights change slightly.**

## The edge shared by two triangles identifies the same physical direction

Glue $q$ sectors of an equilateral triangular lattice around an apex $o$.
Each triangle owns a local frame. Its three oriented boundary edges have
headings $0,2,4$ in sixth-turns. To cross an edge, express the same directed
edge in both frames and add the difference to the packet's heading. Opposite
traversals cancel. Changing a frame adds opposite offsets to the two adjacent
transitions around a loop, leaving the final turn unchanged.

An oriented circuit around one vertex unfolds one 60-degree corner per
incident triangle. With $q$ such corners the returned heading differs by
$-q$ sixth-turns modulo six. The signed angle defect is $(6-q)\pi/3$.
The program uses the two edge headings at each crossing and checks this
result at every interior vertex. In particular it gives zero around all
ordinary vertices. Equilateral angles and this identification of actual
ports are additional inputs. A permutation of private states alone supplies
neither.

## Moving uniform records gives different costs on the three cones

Use unit graph steps. Put the second center $b$ at step $r$ on a radial
ray. Take uniform probability on the closed radius-$r$ balls $A,B$ about
$o,b$. Define $W_1$ as the least total mass times travel distance among
transfers from one distribution to the other. The dimensionless comparison
is $\kappa=1-W_1/r$. It uses the graph distance, even though an individual
triangle also has a Euclidean interior.

The script clears denominators and routes the surplus over unit-cost
edges. It checks the resulting cost against an independently verifiable
lower bound. For any function changing by at most one per edge, the change
of its mean cannot exceed the cost of the transfers. The final potential
attains equality. Truncating the mesh at radius $3r$ is harmless. A route
through the apex costs at most $3r$, and leaving this mesh costs more.

| Apex degree | Turn | $\kappa(1)$ | $\kappa(2)$ | $\kappa(4)$ | $\kappa(8)$ |
|---|---:|---:|---:|---:|---:|
| 5 | $+60^\circ$ | 5/42 | 65/608 | 205/2074 | 7395/78554 |
| 6 | $0$ | 0 | 0 | 0 | 0 |
| 7 | $-60^\circ$ | −9/56 | −125/836 | −1215/8662 | −14739/109802 |

### Finer steps need not remove the defect

For seven sectors give the radial unit vectors, starting at the ray to $b$,
the respective values $(1,1,0,-1,-1,0,1)$. Interpolate linearly in each
sector from zero at the apex. This function changes by at most one along
each edge. On shell $j$ its sum is $j^2$, by summing the linear progressions.
Thus its sum over $A$ is $M=\sum_{j=1}^r j^2$.

Unfold the two sectors adjoining the ray to $b$ into lattice coordinates
$(a,t)$ with steps $(1,0),(0,1),(1,-1)$ and their negatives. The center
is $(r,0)$. Reaching either outer boundary $a=0$ or $a+t=0$ takes at least
$r$ steps. Thus $B$ is the ordinary lattice ball in these sectors. Here
the function equals $a+\max(t,0)$. The $t$-th row has $2r+1-|t|$ sites,
so its total over $B$ is $r|B|+2M$. Consequently

$$
W_1\ge r+\frac{2M}{1+3r(r+1)}-\frac{M}{1+7r(r+1)/2},
\qquad \limsup_{r\to\infty}\kappa\le-8/63 .
$$

For physical edge length $h$ put $\varepsilon=rh$. Even if $r$ tends to
infinity while $\varepsilon$ tends to zero, $\kappa/\varepsilon^2$ diverges
to negative infinity here. The angle defect stays concentrated at a point.

## A sphere gives a smooth benchmark, and a flat control can imitate it

On the unit round sphere use **geodesic distance and uniform area** on
two caps of angular radius $\varepsilon$ with centers $\varepsilon$ apart.
Reflection across the bisecting great circle interchanges the caps.
Leave their overlap in place and reflect only the surplus. Each moved
point travels twice its unsigned latitude relative to that circle. Signed
latitude changes by at most the distance traveled, so the plan is optimal.
Hence $W_1=2\,\mathbb E[\arcsin z]$ in the positive cap, where

$$
z=\sin(a)t+\cos(a)\sqrt{1-t^2}\cos\theta,\qquad
a=\varepsilon/2,\quad t\sim U[\cos\varepsilon,1],\quad \theta\sim U[0,2\pi).
$$

These variables are independent. Averaging gives
$\mathbb E z=a-a^3/6-a\varepsilon^2/4+O(\varepsilon^5)$ and
$\mathbb E z^3=a^3+3a\varepsilon^2/4+O(\varepsilon^5)$.
The arcsine expansion then gives $\kappa/\varepsilon^2=1/8+O(\varepsilon^2)$.
The script encloses the moments through degree 23 by rational integration
and bounds the remaining series using $|z|\le3\varepsilon/2$. The ratio
falls from about 0.1259903 to 0.1250038 for radii $1/4$ through $1/64$.

On the flat lattice, translation costs exactly $r$ by the matching lower
bound from a lattice coordinate. Replace a fraction $\alpha$ of each
distribution by the same point mass at $o$, already in both supports.
Moving the rest by translation and testing the same coordinate give exactly
$(1-\alpha)r$. Choosing $\alpha=\varepsilon^2/8$ reproduces the sphere's
limiting ratio at every scale with zero heading rotation.

An inference of smooth curvature must therefore justify the distance and
the weights to the relevant order. At separation $\varepsilon$, an error
of order $\varepsilon^3$ in $W_1$ can already change the limiting coefficient.
These tests supply neither a derivation of the angular rule from the two laws
nor a continuum theorem for general meshes.

Run from the repository root with Python 3.10 or later and assertions enabled.

~~~powershell
python verification/paper2_geometry_origin/verify_soldered_holonomy.py
~~~
