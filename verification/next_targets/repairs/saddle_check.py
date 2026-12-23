"""Is the 'exact saddle' in paper2_parity_and_continuum/critical_point_audit.py converged?

Reruns its minimization as published, then with an exact gradient, several starts and larger lattices.
"""
import json, math
import numpy as np, torch
from scipy.optimize import minimize
torch.set_num_threads(1)
K, C = 3.0, 6.0

def value(a, N):
    v = (a*a)*np.abs(a)+1e-12; V = N*v/v.sum(); n = np.roll(V, -1)
    return (K*np.sum((n-V)**2/(n+V))+C*np.sum(V**(1/3)))/math.sqrt(N)

def value_grad(a, N):
    x = torch.tensor(a, dtype=torch.float64, requires_grad=True)
    v = x*x*x.abs()+1e-12; V = N*v/v.sum(); n = torch.roll(V, -1)
    f = (K*((n-V)**2/(n+V)).sum()+C*(V**(1/3)).sum())/math.sqrt(N)
    f.backward(); return f.item(), x.grad.numpy()

def width(a, T):
    p = (a*a)*np.abs(a); p = p/p.sum(); t = np.arange(T)-T//2
    m = (p*t).sum(); return math.sqrt((p*t**2).sum()), math.sqrt((p*(t-m)**2).sum())

def run(N, T, exact, w=1.8):
    t = np.arange(T)-T//2; w0 = .7*N**.25
    a = np.maximum(0, np.cos(np.clip(t/(w*w0), -math.pi/2, math.pi/2)))
    if not exact:
        o = minimize(value, a, args=(float(N),), method="L-BFGS-B", options=dict(ftol=1e-15, gtol=1e-12, maxiter=5000))
        calls, x = o.nfev, o.x
    else:
        calls, x = 0, a
        for _ in range(20):                       # restarts clear stale curvature pairs
            o = minimize(value_grad, x, args=(float(N),), jac=True, method="L-BFGS-B",
                         options=dict(ftol=1e-16, gtol=1e-13, maxiter=20000, maxfun=200000, maxcor=40))
            calls += o.nfev; done = np.max(np.abs(o.x-x)) < 1e-9; x = o.x
            if done: break
    f, g = value_grad(x, float(N)); s, sc = width(x, T)
    return dict(N=N, T=T, start=w, sigma=s, sigma_centred=sc, ratio=s/N**.25, loss=f, grad=float(np.abs(g).max()),
                calls=calls, message=str(o.message))

def fit(rows, key="sigma"):
    return 1/np.polyfit(np.log([r["N"] for r in rows]), np.log([r[key] for r in rows]), 1)[0]

if __name__ == "__main__":
    out = {}; Ns = [1000, 4000, 16000, 64000]
    for name, spec in dict(published=(False, 160, 1.8), exact=(True, 160, 1.8), exact_wide=(True, 160, 2.4),
                           exact_narrow=(True, 160, 1.3), exact_T320=(True, 320, 1.8)).items():
        ex, T, w = spec; rows = [run(N, T, ex, w) for N in Ns]
        out[name] = dict(rows=rows, d_H=fit(rows), d_H_centred=fit(rows, "sigma_centred"))
        print(name, "d_H", round(out[name]["d_H"], 4), "centred", round(out[name]["d_H_centred"], 4))
        for r in rows: print("   ", r["N"], "ratio %.5f centred %.5f loss %.10f grad %.1e calls %d %s" %
                             (r["ratio"], r["sigma_centred"]/r["N"]**.25, r["loss"], r["grad"], r["calls"], r["message"][:45]))
    big = [run(N, 640, True) for N in (16000, 64000, 256000, 1024000)]
    out["exact_large"] = dict(rows=big, d_H=fit(big)); print("large N", out["exact_large"]["d_H"], [round(r["ratio"], 5) for r in big], [r["grad"] for r in big])
    json.dump(out, open("saddle_check.json", "w"), indent=1)
