"""Sprint 21, turn 1 (Opus). G1: the sum behind *faint*, its units, strings, and what Casini's bound does not say.
Run: python -B -X utf8 -W error s21_t001_faint_and_strings.py"""
import sys
import numpy as np
from scipy.special import erf, gammaln
pi = np.pi; ok = tot = 0
def check(name, cond, info=""):
    global ok, tot
    tot += 1; ok += bool(cond); print(f"[{'PASS' if cond else 'FAIL'}] {name}  {info}")
S = lambda M, Q2: pi*(M+np.sqrt(np.maximum(M*M-Q2, 0)))**2          # Q2 = charge squared, Gaussian units
def count(M, g, w=1.):                                               # g in Heaviside-Lorentz units
    n = int(np.sqrt(4*pi)*M/g); q = np.arange(-n, n+1); return np.exp(w*(S(M, g*g*q*q/4/pi)-4*pi*M*M)).sum()
print("--- A. The exact sum")
rat = {(M, g): count(M, g)*g/np.sqrt(2*pi) for M in (.5, 1, 2, 3, 4) for g in (.01, .1, .3028, 1.)}
check("A1 sum over all loads = sqrt(2 pi)/g up to 1 - 3/(64 pi M^2)", all(abs(r-1+3/(64*pi*M*M)) < .012/M**4 for (M, g), r in rat.items()),
      {M: round(rat[M, .1], 4) for M in (.5, 1, 3)})
check("A2 units: with g^2 q^2 in place of g^2 q^2/4pi (as in our charter) the sum is 1/(sqrt2 g), 3.54 times less",
      abs(np.exp(S(3, (.01*np.arange(-300, 301))**2)-36*pi).sum()*.01*np.sqrt(2)-1) < .01)
check("A3 cutting off at the heaviest load costs e^(-3 pi M^2)", np.isclose(S(2, 4)-S(2, 0), -12*pi), f"at M = 1: {np.exp(-3*pi):.1e}")
check("A4 steps of charge show only for g above about 2", abs(count(4, 1.)/np.sqrt(2*pi)-1) < .002 and count(4, 5.)*5/np.sqrt(2*pi) > 1.5)
for M in (3, 4):
    allq = 2*np.sqrt(4*pi)*M/.001; dR = 2*(np.sqrt(M*M+np.log(allq/count(M, .001))/pi)-M)
    print(f"     M = {M}: counting all loads alike moves the radius by {dR:.2f}")
check("A5 'larger by 0.2 at most' holds near radius 8, not quite at 6", dR < .2)
print("--- B. By merging, the sum is over pairs")
r = count(4, .01, 2)*.01/np.sqrt(pi)
check("B1 two holes into one: g >= sqrt(pi) e^(-b pi M^2), a factor sqrt 2 less", abs(r-1) < .01, f"{r:.4f}")
print("--- C. Several fields")
G = np.array([[.3, 0], [.12, .2]]); q = np.arange(-60, 61); a, b = np.meshgrid(q, q); v = a[..., None]*G[0]+b[..., None]*G[1]
s = np.exp(-(v**2).sum(-1)/2).sum()
check("C1 k kinds, k fields: (2 pi)^(k/2) / volume of the charges", abs(s*abs(np.linalg.det(G))/(2*pi)-1) < 1e-9)
eps = [np.exp(-np.arange(-400, 401)**2*(.09+e*e*.0917)/2).sum() for e in (1e-3, 1e-30, 0)]
check("C2 a second field hides a faint charge", np.ptp(eps) < 1e-3*eps[0], f"{eps[0]:.2f} values, whatever the faint one")
print("--- D. Strings (Krauss and Wilczek): sea of charge n, strength g, field longer than the hole")
def veff(n, g): q = np.arange(n)-(n-1)//2; return np.exp(-g*g*q*q/2).sum()
rows = []
for ng in (.5, 1, 2.5066, 5, 25):
    n = 20001; v = veff(n, ng/n)/n; form = np.sqrt(2*pi)/ng*erf(ng/np.sqrt(8)); rows.append((ng, v, form))
    print(f"     n g = {ng:6.2f}: values that count = {v:.3f} n")
check("D1 share that counts = sqrt(2 pi)/(n g) erf(n g/sqrt 8)", all(abs(v-f) < 1e-3 for _, v, f in rows))
check("D2 2.5 is sqrt(2 pi), where n and sqrt(2 pi)/g cross. It is no sharp threshold", abs(rows[2][1]-erf(np.sqrt(pi)/2)) < 1e-3,
      f"at 2.5 already {1-rows[2][1]:.0%} do not count, at 1 {1-rows[1][1]:.0%}")
need = lambda n, X: next(ng for ng in np.arange(.01, 200, .01)*np.maximum(1, n/X) if np.sqrt(2*pi)/ng*erf(ng/np.sqrt(8)) <= X/n)
print("     n g needed when n is larger than the room X of the hole by a factor:", {f: round(float(need(f, 1)), 2) for f in (1.05, 1.5, 2, 10, 100)})
check("D3 for n far above the room: n g >= 2.5 n/X, much more than 2.5", abs(need(100, 1)/(100*np.sqrt(2*pi))-1) < .01)
print("--- E. Casini's bound alone gives no number of ways")
out = []
for lN in (0, 5, 10, 15, 20, 25, 40, 80):                            # N sorts near an edge, each there with odds e^-20
    e = 20.; f = 1/(np.exp(e)+1); lam = np.exp(lN)*f                  # one thing of unknown sort is put in: p = p0 k/(N f)
    if lam < 1e3:                                                     # relative openness = mean of log(k/(N f)), k = 1+Poisson
        j = np.arange(0, 3000); from_ = np.exp(-lam+j*np.log(lam)-gammaln(j+1)); rel = (from_*np.log((1+j)/lam)).sum()
    else: rel = 1/(2*lam)
    dS = (1-f)*e-rel; out.append((lN, dS)); print(f"     log N = {lN:3d}, price {e:.0f}: extra openness {dS:.3f}")
check("E1 extra openness never exceeds the price, for any N: so Casini's theorem cannot bound N. The finite price of area (J) does",
      all(d <= 20+1e-9 for _, d in out) and abs(out[2][1]-10) < 1e-3 and out[-1][1] > 19.99)
print(f"{ok}/{tot}"); sys.exit(ok != tot)
