"""Sprint 9. Writes all_rows.tex, the table of all 79 results in Physics IV, from the frozen chain and row_map.csv.

Run:  python -B -X utf8 -W error make_table.py [--check]
"""
import csv
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ns = {"__file__": str(HERE / "fill_basis.py")}
exec((HERE / "fill_basis.py").read_text(encoding="utf-8").split("bad = 0")[0], ns)
chain, number, needs, place = (ns[k] for k in ("chain", "number", "needs", "place"))
title = {r["row"]: r["title"] for r in csv.DictReader((HERE / "row_map.csv").read_text(encoding="utf-8").splitlines(), delimiter=";")}
title |= {"J": "The price of a cut is a multiple of its area", "20": "Antimatter and Pauli's principle for all charged things",
          "15": "Dark energy that gets denser must be paid for in openness", "18b": "What fell in comes back with the radiation"}
assert set(title) == set(chain) == set(number) and len(chain) == 79


def below(n):
    return set(chain[n]["rests"]).union(*[below(r) for r in chain[n]["rests"]])


under = {n: below(n) for n in chain}
out = [r"\begingroup\footnotesize\setlength{\tabcolsep}{3.5pt}\setlength{\LTpre}{8pt}",
       r"\begin{longtable}{@{}r l >{\RaggedRight}p{67.5mm} >{\RaggedRight}p{29mm} l r@{}}\toprule",
       r"No. & Name & Result & Clauses & Facts & Carries\\\midrule\endhead\bottomrule\endfoot"]
paper = 0
for n in sorted(chain, key=place):
    if place(n)[0] != paper:
        out += [r"\addlinespace[3pt]"] if paper else []
        paper = place(n)[0]
    carries = sum(n in under[m] for m in chain)
    facts = " ".join(x for x in ("(E)", "(L)") if x in needs(n)) or "--"
    out.append(rf"{number[n]} & \emph{{{n}}} & {title[n]} & {chain[n]['laws'] or '--'} & {facts} & {carries}\\")
out += [r"\end{longtable}", r"\endgroup", ""]
new, path = "\n".join(out), HERE / "all_rows.tex"
if "--check" in sys.argv:
    ok = path.read_text(encoding="utf-8") == new
    print(f"[{'PASS' if ok else 'FAIL'}] all_rows.tex agrees with the frozen chain, 79 rows")
    sys.exit(not ok)
path.write_text(new, encoding="utf-8", newline="\n")
