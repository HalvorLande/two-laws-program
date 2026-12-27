"""Share of networks on the two-stage solution: removing the second attention layer costs at least half of the sequence accuracy."""
import json, sys
for f in sys.argv[1:]:
    d = json.load(open(f)); S = d["seeds"]
    for i, a in enumerate(d["arms"]):
        out = []
        for r in d["log"]:
            q = [(r["cut"][j]/max(r["seq"][j], 1e-9)) for j in range(i*S, (i+1)*S)]
            out.append(f"{r['step']}: {sum(v < .5 for v in q)}/{S}")
        amb = [round(v, 2) for v in q if .3 < v < .7]
        print(f.replace("pilot_", "").replace(".json", ""), a.ljust(9), " ".join(out), "| last, seeds two-stage", [j for j, v in enumerate(q) if v < .5], "between .3 and .7:", amb, "| mean seq", round(sum(d["log"][-1]["seq"][i*S:(i+1)*S])/S, 2))
