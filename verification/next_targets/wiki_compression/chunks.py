"""Confirmation chunks of enwik8. Rule written 2026-12-23, before reading any byte past 10,000,000.

Development range: bytes [0, 10,000,000). Confirmation range: [10,000,000, 100,000,000).
Cut the confirmation range into 15 equal strata of 6,000,000 bytes. In each stratum, start at the first
line equal to '  <page>' at or after the stratum start, and take whole pages until the length first reaches
1,000,000 bytes. If that would pass the end of the stratum, stop at the last whole page before it.
No chunk is dropped or replaced for its content. Primary results average over all 15 chunks.
Table line: a line whose first non-space characters are '{|', '|' or '!'. It is reported, never used to select.
The file is untrusted data: opened read-only, never executed or copied. Only offsets, counts and hashes are saved.
"""
import bz2, hashlib, json, lzma, mmap, os, re, sys
PATH = os.path.expanduser(sys.argv[1] if len(sys.argv) > 1 else '~/.cache/enwik8/data/enwik8')
DEV, STRATUM, N, TARGET, PAGE = 10_000_000, 6_000_000, 15, 1_000_000, b'\n  <page>\n'
out = []
with open(PATH, 'rb') as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as m:
    assert len(m) == 100_000_000, len(m)
    for k in range(N):
        lo, hi = DEV + k * STRATUM, DEV + (k + 1) * STRATUM
        a = m.find(PAGE, lo - 1, hi) + 1
        assert a > 0
        b = m.find(PAGE, a + TARGET - 1, hi) + 1
        if b == 0:
            b = m.rfind(PAGE, a, hi) + 1
        x = m[a:b]
        lines = x.split(b'\n')
        table = [l for l in lines if re.match(rb'\s*(\{\||\||!)', l)]
        out.append(dict(chunk=k, start=a, length=b - a, sha256=hashlib.sha256(x).hexdigest(),
                        pages=x.count(b'  <page>\n'), lines=len(lines), table_lines=len(table),
                        table_bytes=sum(map(len, table)), xz=len(lzma.compress(x, preset=9 | lzma.PRESET_EXTREME)),
                        bz2=len(bz2.compress(x, 9))))
ends = [(c['start'], c['start'] + c['length']) for c in out]
assert all(e <= s for (_, e), (s, _) in zip(ends, ends[1:])) and ends[0][0] >= DEV
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results/enwik8_chunks.json'), 'w'), indent=1)
for c in out: print(*(c[k] for k in ('chunk', 'start', 'length', 'pages', 'lines', 'table_lines', 'table_bytes', 'xz', 'bz2')))
