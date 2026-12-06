#!/usr/bin/env python
# -*- coding: ascii -*-
"""Shared helper for the independent lemma drivers run_lemma_a.py, run_lemma_b.py
and run_lemma_c.py.

Each lemma is attacked by three lab parts.  Every part is a stand-alone script
obeying one contract:

    python <part>.py --quick | --standard | --full  [--workers N] [--output PATH]

    default receipt:  full     -> <stem>_results.json          (canonical)
                      standard -> <stem>_results_standard.json
                      quick    -> <stem>_results_quick.json

    receipt keys:     meta, claims, checks, dimension_inputs, caveats, not_done,
                      open_statements, disputes  (plus the part's own data)

    exit status:      non-zero if and only if a hard check failed

A driver either RUNS its three parts (as subprocesses, one after another) or, with
--collect, only reads the receipts already on disk.  In both cases it writes one
merged receipt per lemma:

    lemma_<x>_independent_results.json            (full / collect)
    lemma_<x>_independent_results_<mode>.json     (quick / standard)

The merged receipt contains, per part: receipt path, receipt sha256, script sha256
(recomputed here and compared with the one recorded in the receipt), meta, the
graded claims, the checks, and a summary.  Nothing is recomputed or reinterpreted
here: the driver is bookkeeping only, and it fails loudly.

The drivers never touch the files of the earlier, separate deliverable in this
directory (LEMMAS_REPORT.md, lemma_a_frg.py, lemma_b_simplicial.py,
lemma_c_unfoliated.py, lemma_{a,b,c}_results.json).
"""
from __future__ import print_function

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
GRADES = ("THEOREM", "NUMERICAL", "LITERATURE", "REFUTED_OR_OBSTRUCTION", "OPEN")
REQUIRED_KEYS = ("meta", "claims", "checks")


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for block in iter(lambda: fh.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def receipt_path(stem, mode):
    if mode == "full":
        return os.path.join(HERE, stem + "_results.json")
    return os.path.join(HERE, "%s_results_%s.json" % (stem, mode))


def merged_path(lemma, mode):
    if mode in ("full", "collect"):
        return os.path.join(HERE, "lemma_%s_independent_results.json" % lemma)
    return os.path.join(HERE, "lemma_%s_independent_results_%s.json" % (lemma, mode))


def run_part(stem, mode, workers):
    """Run one part as a subprocess.  Returns (exit_code, seconds)."""
    script = os.path.join(HERE, stem + ".py")
    cmd = [sys.executable, script, "--" + mode, "--workers", str(workers)]
    print("[driver] running: %s" % " ".join(os.path.basename(c) if c == script else c
                                           for c in cmd[1:]))
    sys.stdout.flush()
    t0 = time.time()
    proc = subprocess.run(cmd, cwd=HERE)
    return proc.returncode, time.time() - t0


def summarise_part(stem, mode_for_receipt):
    """Read a part receipt and return (entry, problems)."""
    problems = []
    script = os.path.join(HERE, stem + ".py")
    rpath = receipt_path(stem, mode_for_receipt)
    entry = {"stem": stem, "script": os.path.basename(script),
             "receipt": os.path.basename(rpath)}
    if not os.path.isfile(script):
        problems.append("%s: script missing" % stem)
        return entry, problems
    entry["script_sha256_now"] = sha256_of(script)
    if not os.path.isfile(rpath):
        problems.append("%s: receipt %s missing" % (stem, os.path.basename(rpath)))
        return entry, problems
    entry["receipt_sha256"] = sha256_of(rpath)
    entry["receipt_bytes"] = os.path.getsize(rpath)
    with open(rpath, "r", encoding="utf-8") as fh:
        rec = json.load(fh)
    for key in REQUIRED_KEYS:
        if key not in rec:
            problems.append("%s: receipt lacks required key '%s'" % (stem, key))
    meta = rec.get("meta", {}) if isinstance(rec.get("meta", {}), dict) else {}
    entry["meta"] = meta
    recorded = None
    for k in ("script_sha256", "sha256", "script_hash"):
        if k in meta:
            recorded = meta[k]
            break
    entry["script_sha256_in_receipt"] = recorded
    entry["receipt_matches_current_script"] = (recorded == entry["script_sha256_now"])
    if recorded is None:
        problems.append("%s: receipt meta has no script sha256" % stem)
    elif recorded != entry["script_sha256_now"]:
        problems.append("%s: receipt was produced by a different version of the script"
                        % stem)
    claims = rec.get("claims", [])
    checks = rec.get("checks", [])
    if isinstance(claims, dict):
        claims = [dict(v, id=k) if isinstance(v, dict) else {"id": k, "statement": v}
                  for k, v in claims.items()]
    if isinstance(checks, dict):
        checks = [dict(v, name=k) if isinstance(v, dict) else {"name": k, "passed": v}
                  for k, v in checks.items()]
    bad_grades = [c.get("id") for c in claims if c.get("grade") not in GRADES]
    if bad_grades:
        problems.append("%s: claims with a grade outside the vocabulary: %s"
                        % (stem, bad_grades))
    hard_fail = [c.get("name") for c in checks
                 if c.get("hard") and c.get("passed") is False]
    soft_fail = [c.get("name") for c in checks
                 if not c.get("hard") and c.get("passed") is False]
    entry["claims"] = claims
    entry["checks"] = checks
    entry["summary"] = {
        "n_claims": len(claims),
        "claims_by_grade": dict((g, sum(1 for c in claims if c.get("grade") == g))
                                for g in GRADES),
        "n_checks": len(checks),
        "hard_passed": sum(1 for c in checks if c.get("hard") and c.get("passed") is True),
        "hard_failed": hard_fail,
        "soft_passed": sum(1 for c in checks
                           if not c.get("hard") and c.get("passed") is True),
        "soft_failed": soft_fail,
        "informational": sum(1 for c in checks if c.get("passed") is None),
    }
    for key in ("dimension_inputs", "caveats", "not_done", "open_statements", "disputes"):
        entry[key] = rec.get(key)
    if hard_fail:
        problems.append("%s: hard checks failed: %s" % (stem, hard_fail))
    return entry, problems


def main(lemma, title, stems):
    ap = argparse.ArgumentParser(description="Independent driver for Lemma %s: %s"
                                 % (lemma.upper(), title))
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--quick", action="store_true", help="run the three parts in quick mode")
    g.add_argument("--standard", action="store_true", help="run the three parts in standard mode")
    g.add_argument("--full", action="store_true", help="run the three parts in full (production) mode")
    g.add_argument("--collect", action="store_true",
                   help="do not run anything; merge the canonical receipts on disk (default)")
    ap.add_argument("--workers", type=int, default=3)
    args = ap.parse_args()
    mode = "quick" if args.quick else "standard" if args.standard else \
           "full" if args.full else "collect"
    receipt_mode = "full" if mode == "collect" else mode

    t0 = time.time()
    runs = {}
    problems = []
    if mode != "collect":
        for stem in stems:
            code, secs = run_part(stem, mode, args.workers)
            runs[stem] = {"exit_code": code, "seconds": round(secs, 1)}
            if code != 0:
                problems.append("%s: exit code %d in %s mode" % (stem, code, mode))

    parts = []
    for stem in stems:
        entry, probs = summarise_part(stem, receipt_mode)
        if stem in runs:
            entry["driver_run"] = runs[stem]
        parts.append(entry)
        problems.extend(probs)

    merged = {
        "lemma": lemma.upper(),
        "title": title,
        "driver_mode": mode,
        "driver": os.path.basename(sys.argv[0]),
        "driver_seconds": round(time.time() - t0, 1),
        "python": sys.version.split()[0],
        "grades_vocabulary": list(GRADES),
        "note": ("Bookkeeping only: this file merges the receipts of the three lab parts. "
                 "Every number and every graded claim lives in the part receipts named here."),
        "problems": problems,
        "ok": not problems,
        "totals": {
            "claims_by_grade": dict((g, sum(p.get("summary", {}).get("claims_by_grade", {}).get(g, 0)
                                            for p in parts)) for g in GRADES),
            "hard_passed": sum(p.get("summary", {}).get("hard_passed", 0) for p in parts),
            "hard_failed": sum(len(p.get("summary", {}).get("hard_failed", [])) for p in parts),
            "soft_failed": sum(len(p.get("summary", {}).get("soft_failed", [])) for p in parts),
        },
        "parts": parts,
    }
    out = merged_path(lemma, mode)
    with open(out, "w", encoding="ascii") as fh:
        json.dump(merged, fh, indent=1, ensure_ascii=True, default=str)

    print("")
    print("Lemma %s (%s) -- driver mode: %s" % (lemma.upper(), title, mode))
    for p in parts:
        s = p.get("summary")
        if not s:
            print("  %-28s NO RECEIPT" % p["stem"])
            continue
        print("  %-28s claims %3d  hard %3d ok / %d failed  soft failed %d  info %d  %s"
              % (p["stem"], s["n_claims"], s["hard_passed"], len(s["hard_failed"]),
                 len(s["soft_failed"]), s["informational"],
                 "receipt==script" if p.get("receipt_matches_current_script")
                 else "RECEIPT/SCRIPT MISMATCH"))
        for name in s["soft_failed"]:
            print("      soft failure: %s" % name)
    print("  claims by grade: %s" % merged["totals"]["claims_by_grade"])
    print("  merged receipt: %s" % os.path.basename(out))
    if problems:
        print("PROBLEMS:")
        for pr in problems:
            print("  - %s" % pr)
        return 1
    print("OK")
    return 0
