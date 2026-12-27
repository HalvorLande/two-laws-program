"""Exploratory pilot. "long" is token accuracy at length vocab/2. pilot.py NAME updates batch vocab width seeds arm [arm ...]; an arm is a line of ARMS. Seeds start at 99000."""
import json, os, sys, time, torch
from model import accuracy, factors, initial, rescale, train
# name: (sigma layer 1, sigma layer 2, query-key factors, value-output factors)
ARMS = {"base": (.01, .01, (1, 1), (1, 1)), "big2": (.01, .013, (1, 1), (1, 1)), "big1": (.012, .01, (1, 1), (1, 1))}
for l in (1, 2):
    for c in (2.5, 4, 8):
        t = (c, 1) if l == 1 else (1, c)
        inv = tuple(1/q for q in t)
        ARMS |= {f"qk{l}x{c:g}": (.01, .01, t, (1, 1)), f"kq{l}x{c:g}": (.01, .01, inv, (1, 1)),
                 f"vo{l}x{c:g}": (.01, .01, (1, 1), t), f"ov{l}x{c:g}": (.01, .01, (1, 1), inv)}

for l, t in ((1, lambda c: (c, 1)), (2, lambda c: (1, c)), (12, lambda c: (c, c))):
    for c in (2.5, 4):
        ARMS[f"all{l}x{c:g}"] = (.01, .01, t(c), t(c))
# An arm name ending in "=" is trained with the exactly compensated optimizer.

if __name__ == "__main__":
    name, (steps, B, V, D, S), arms = sys.argv[1], map(int, sys.argv[2:7]), sys.argv[7:]
    ps = [rescale(initial(range(99000, 99000+S), V, D, ARMS[a.rstrip('=')][:2]), factors(*ARMS[a.rstrip('=')][2:])) for a in arms]
    p = {k: torch.cat([q[k] for q in ps]).to("mps") for k in ps[0]}
    comp = {b: torch.tensor([factors(*ARMS[a.rstrip('=')][2:])[b] if a.endswith('=') else 1. for a in arms for _ in range(S)])
            for b in factors()}
    span = float(os.environ.get("SPAN", 2))   # length of the cosine schedule over the updates run
    t = time.time()
    def watch(step, p):
        full, cut, long = accuracy(p, V), accuracy(p, V, drop=(1,)), accuracy(p, V, length=V//2, size=64)
        r = dict(step=step, token=full[0], seq=full[1], cut=cut[1], cut_token=cut[0], long=long[0])
        print(name, step, f"{time.time()-t:.0f}s", flush=True)
        for i, a in enumerate(arms):
            s = slice(i*S, (i+1)*S)
            print("  ", a.ljust(7), "seq", [round(v, 2) for v in r["seq"][s]], "without attn 2", [round(v, 2) for v in r["cut"][s]], "long", [round(v, 2) for v in r["long"][s]], flush=True)
        return r
    log = train(p, steps, int(span*steps), size=B, comp=comp, vocab=V, seeds=S, watch=watch, every=max(steps//int(os.environ.get("LOOKS", 4)), 1))[1]
    json.dump(dict(arms=arms, seeds=S, args=sys.argv[1:], log=log), open(f"pilot_{name}.json", "w"))
