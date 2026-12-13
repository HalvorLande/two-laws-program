# What the tight diamond measures

For the symmetric uniform spheres in [Paper 3](../../papers/paper_3_the_two_sides_of_the_turnstile.tex), let
$z=\Delta x/(2a)$, $D=R/a$, and $\lambda=D-z$. Geometric enclosure requires
$\lambda\ge1$. Choosing $\lambda=2$ leaves one additional sphere radius of clearance.

For the quadratic relative-shear functional used by
[the original quadrature](verify_convergence.py), the two large-separation limits differ.
All logarithms here are natural.

$$
\begin{aligned}
K(z,z+\lambda)&=\frac{\pi}{2}\log z+O_\lambda(1)
  &&(\lambda\ge1\text{ fixed}),\\
K(z,\kappa z)&\sim9\pi(\kappa-1)^2 z^2
  &&(\kappa>1\text{ fixed}).
\end{aligned}
$$

The reported value near 85 is a finite-geometry example. The first limit rules
out interpreting it as a universal constant even within the area model.

## The functional

Consider the outgoing null cone from the midpoint in the static weak-field
model. Work in units of $a$ and factor $Gm/c^2$ out of the linear shear.
For $\mu=\cos\vartheta\ge0$ set $p=z\mu$, $b=z\sqrt{1-\mu^2}$ and
$d_\pm^2=b^2+(r\mp p)^2$. The Weyl source difference and the resulting
difference of the two $11$ shear components are

$$
\Delta C=-3b^2\left(\frac{\mathbf1_{d_+\ge1}}{d_+^5}
                   -\frac{\mathbf1_{d_-\ge1}}{d_-^5}\right),\qquad
S(r)=-\frac{1}{r^2}\int_0^r t^2\Delta C(t)\,dt.
$$

Inside each uniform sphere its own Weyl source vanishes. The trace-free
screen tensor has diagonal entries $S,-S$, so its squared norm is $2S^2$.
Exchanging the two Raychaudhuri integrals gives

$$
\begin{aligned}
K(z,D)
 &= \frac{D^2}{4}\int d\Omega \int_0^D \frac{dr}{r^2}
      \int_0^r 2t^2 S(t)^2\,dt\\
 &= \frac{D}{2}\int d\Omega\int_0^D r(D-r)S(r)^2\,dr .
\end{aligned}
$$

The full angular integral equals $4\pi\int_0^1 d\mu$ by reflection.
Restoring units gives the area proxy divided by $4\ell_P^2$ as
$K(m/m_P)^2$. Reflection also implies equal scalar areas for the two
individual branches. Squaring the difference of their directional shears
gives a separate positive functional. It supplies neither the quantum
states of accessible modes nor the probabilities of detector outcomes.
The calculation covers this perturbative functional only.

## A positive logarithmic lower bound

Take $D=z+\lambda$ with fixed $\lambda\ge1$ and $z>32$. Restrict to rays
$2\le b\le z/16$ and radii $p-2b\le r\le p-b$. Both sources are exterior.
The integrand of $S$ is nonnegative along the full ray. Over the final
interval $r-b\le t\le r$ we have $t\ge z/2$, $d_+(t)\le\sqrt{10}\,b$
and $d_-(t)\ge z$. Thus

$$
-\Delta C(t)\ge c_0 b^{-3},\qquad
c_0=3(10^{-5/2}-16^{-5})>0,\qquad S(r)\ge\frac{c_0}{4b^2}.
$$

Using $r\ge z/2$, $D-r\ge b$, a radial interval of width $b$,
and both polar caps with $d\Omega=4\pi b\,db/(zp)\ge4\pi b\,db/z^2$,
we obtain

$$
K(z,D)\ge \frac{\pi c_0^2}{16}\int_2^{z/16}\frac{db}{b}
          =\frac{\pi c_0^2}{16}\log(z/32).
$$

This bound already disproves convergence to a finite constant. It uses
only shear accumulated **before** closest approach. Replacing the whole
profile by an instantaneous kick at $r=z$ loses this contribution.

## The leading coefficient

On $1\le b\le z/2$ put $x=b/z$, $u=(r-p)/b$ and
$U=(D-p)/b=\lambda/b+b/(z+p)$. Define
$f(v)=3(1+v^2)^{-5/2}$ and

$$
H(u)=\int_{-\infty}^u f(v)\,dv
    =2+\frac{3u}{\sqrt{1+u^2}}-\frac{u^3}{(1+u^2)^{3/2}} .
$$

The contribution from these annuli is

$$
2\pi\frac{D}{z}\int_1^{z/2}\frac{db}{b}
\int_{-p/b}^U \frac{r}{p}(U-u)\,[b^2 S(p+bu)]^2\,du .
$$

The inner integral is $J+O_\lambda(x+1/b)$, where
$J=\int_{-\infty}^0(-u)H(u)^2\,du$. To see the error bound, write the
near contribution to $b^2S$ exactly as

$$
\int_{-\infty}^u \left[1-\frac{b(u-v)}{r}\right]_+^2 f(v)\,dv,
\qquad [w]_+=\max(w,0).
$$

The opposite source subtracts at most
$\int_0^\infty 3b^4/(t+p)^5\,dt=O(x^4)$ and $0\le b^2 S\le H$.
For $r\ge p/2$, replacing the bracket by one therefore changes $b^2 S$
by at most
$O(x)\int_{-\infty}^u (u-v) f(v)\,dv+O(x^4)$ including that subtraction.
The first moment is bounded for $u\le U\le\lambda+1$.
The error in the square is bounded by twice $H$ times the error in the
amplitude. Since $H(u)=O(|u|^{-4})$ as $u\to-\infty$, the resulting
weighted error is integrable and $O_\lambda(x)$. The omitted incoming
tail $u<-p/(2b)$ contributes $O(x^6)$ to either integral.
Finally $r/p=1+bu/p$ and $U=O_\lambda(x+1/b)$, which gives the stated
error upon replacing $r/p$ by one and $U$ by zero.

Both error terms integrate to $O_\lambda(1)$ against $db/b$.
For $b<1$, the core cutoff bounds $|S(r)|$ by
$C b^2(1+\max(p-r,0))^{-4}$ and $D-p\le\lambda+1$, so the core
also contributes $O_\lambda(1)$. For $b>z/2$ we have
$|\Delta C|=O(z^{-3})$, $|S|=O_\lambda(z^{-2})$ and a bounded total
contribution. The factor $D/z=1+\lambda/z$ does not affect the leading term.

Substituting $v=-u/\sqrt{1+u^2}$ yields

$$
J=\int_0^1 \frac{v(1-v)^2(v+2)^2}{(1+v)^2}\,dv=\frac14.
$$

Hence the coefficient of $\log z$ is $2\pi J=\pi/2$.

## The large lever arm

For fixed $\kappa=D/z>1$ the leading term instead comes from the full
integrated shear. Let $\Gamma(b)$ be the integral of
$3b^2/(b^2+t^2)^{5/2}$ over $t\in\mathbb R$ excluding $b^2+t^2<1$.
At fixed $b$ and $v=r/z>0$ away from $v=1$,
$S(zv)\to\mathbf1_{v>1}\Gamma(b)/v^2$. This follows by translating the
near source by $p$ and using $p/z\to1$. The opposite source vanishes in
this limit. For $b\le z/2$, the angular Jacobian factor $z/p$ is bounded
and $|S|\le C\min(b^2,b^{-2})$, providing an integrable majorant after
squaring against $b\,db$. Rays with $b>z/2$ still contribute only $O_\kappa(1)$
to $K$. Dominated convergence therefore gives

$$
\lim_{z\to\infty}\frac{K(z,\kappa z)}{z^2}
 =2\pi\kappa\int_0^\infty b\Gamma(b)^2\,db
    \int_1^\kappa\frac{\kappa-v}{v^3}\,dv
 =9\pi(\kappa-1)^2 .
$$

Indeed $\Gamma=4/b^2$ for $b\ge1$ and
$\Gamma=2(1-s)(2+s)/(1+s)$ for $s=\sqrt{1-b^2}$ inside the grazing
circle. These give $8$ and $4J=1$ respectively for the transverse integral.
For $R=\Delta x$ this limit gives $K/(\Delta x/a)^2\to9\pi/4$.
It cannot be used with $\kappa=1+\lambda/z$ at fixed $\lambda$.

## Reproduction

Run [verify_area_tail.py](verify_area_tail.py) from the repository root
with Python and NumPy.

~~~sh
python verification/paper3_horizon_turnstile/verify_area_tail.py
~~~

The script evaluates the shear moment analytically on each ray, splitting
at both core crossings. It uses $s=\sqrt{1-b^2}$ for the inner rays,
dyadic panels in $b$ from 1 to $z/2$, and $\mu$ on the remaining angular
interval. The radial panels expand geometrically away from closest
approach. This resolves the intermediate scales as the core shrinks in
angle. A fixed number of nodes beyond the last grazing panel can miss them.

| $\Delta x/a$ | $K$ at $\lambda=1$ | $\lambda=2$ | $\lambda=3$ | $K(R=\Delta x)/(\Delta x/a)^2$ |
|---:|---:|---:|---:|---:|
| 20 | 20.728266 | 74.396164 | 173.104506 | 5.525614 |
| 250 | 26.494046 | 85.517272 | 195.058131 | 6.913707 |
| 500 | 27.652712 | 86.880301 | 196.848178 | 6.989860 |
| 2,000 | 29.881928 | 89.260184 | 199.544066 | 7.048610 |
| 32,000 | 34.253071 | 93.677869 | 204.059610 | 7.067328 |
| 256,000 | 37.520379 | 96.947882 | 207.335315 | 7.068426 |

Checks compare the analytic moment against direct quadrature, refine
the panel order from 12 to 20, and test the two scalings. The finite
differences $\Delta K/\Delta\log z$ over the last two rows are 1.571243,
1.572544 and 1.575281 for the three fixed clearances. The analytic limit
is $\pi/2\simeq1.570796$. The refinement check measures numerical
agreement and does not certify a rigorous rounding interval.
