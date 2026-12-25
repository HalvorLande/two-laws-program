"""Sprint 9. Writes the line "Laws, Rests on, Needs, Notes, Agda" under each result, from the frozen chain.

The line stands right after \\begin{result}{row} and its statement, as %BASIS or as an older \\basis line.
"Needs" lists (E) and (L) also when they come in through an earlier result.

Run:  python -B -X utf8 -W error fill_basis.py [--check] paper.tex ...
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
text = (HERE.parents[1] / "docs/toe_sprint8_2026_12/frozen_s8/1_chain.md").read_text(encoding="utf-8")
number = {m[1]: m[2] for m in re.finditer(r"\\defrow\{(.+?)\}\{.+?\}\{(.+?)\}", (HERE / "row_numbers.tex").read_text(encoding="utf-8"))}
roman = {"I": 1, "II": 2, "III": 3, "IV": 4}
chain = {}
for line in text[text.index("## 3. The chain"):text.index("## 4. What carries")].splitlines():
    c = [x.strip() for x in line.strip().strip("|").split("|")]
    if line.startswith("|") and len(c) == 8 and c[0] != "Id" and not set(c[0]) <= set("-: "):
        chain[c[0].rstrip(" *")] = dict(laws=c[2], rests=c[3].split(), own=set(re.findall(r"\([EL]\)", c[4])), status=c[5], proof=c[7])


def needs(n):
    return chain[n]["own"].union(*[needs(r) for r in chain[n]["rests"]])


def place(n):
    p, k = number[n].split(".")
    return roman[p], int(k)


def basis(n):
    c = chain[n]
    rests = ", ".join(rf"\res{{{r}}}" for r in sorted(c["rests"], key=place))
    cond = " and ".join({"(E)": r"\condE{}", "(L)": r"\condL{}"}[x] for x in sorted(needs(n)))
    notes = c["proof"].replace("Agda, ", "").replace("§", r"\S\,")
    agda = ", ".join(rf"\agda{{{a.split(':')[0]}}}" for a in re.findall(r"`([^`]+)`", c["status"]))
    return rf"\basis{{{c['laws']}}}{{{rests}}}{{{cond}}}{{{notes}}}{{{agda}}}"


bad = 0
for name in [a for a in sys.argv[1:] if a != "--check"]:
    path = Path(name)
    tex, n, out, count = path.read_text(encoding="utf-8"), None, [], 0
    for line in tex.splitlines():
        m = re.match(r"\\begin\{result\}\{(.+?)\}", line)
        n = m[1] if m else n
        if line.startswith((r"\basis{", "%BASIS")):
            line, count = basis(n), count + 1
        out.append(line)
    new = "\n".join(out) + "\n"
    if "--check" in sys.argv:
        ok = new == tex and count == tex.count(r"\begin{result}")
        bad += not ok
        print(f"[{'PASS' if ok else 'FAIL'}] {path.name}: {count} lines agree with the frozen chain")
    else:
        path.write_text(new, encoding="utf-8", newline="\n")
        print(f"{path.name}: {count} lines written")
sys.exit(bool(bad))
