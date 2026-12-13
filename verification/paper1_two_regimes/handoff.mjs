// One parameter context on three labelled states. Its permitted changes
// are a unital transformation monoid. Each partition names the complete
// behavior on arbitrary later challenges, up to renaming the answers.
import assert from 'node:assert/strict';

const ids = Array.from({length: 27}, (_, i) => i);
const maps = ids.map(i => [Math.floor(i / 9), Math.floor(i / 3) % 3, i % 3]);
const number = ([x, y, z]) => 9*x + 3*y + z;
const mul = maps.map(f => maps.map(g => number(g.map(x => f[x]))));
const one = number([0, 1, 2]);
const views = maps.filter(([a,b,c]) => a === 0 && b <= 1 && c <= b+1).map(number);
const perm = ids.filter(i => new Set(maps[i]).size === 3);
const inv = perm.map(i => perm.find(j => mul[i][j] === one));

// Repeatedly add a generator and close. Every submonoid is generated
// by its own elements, so breadth-first discovery misses none.
function extend(set, generator) {
  let mask = set;
  const todo = [generator];
  while (todo.length) {
    const g = todo.pop();
    if (mask & (1 << g)) continue;
    mask |= 1 << g;
    for (const f of ids) if (mask & (1 << f)) {
      if (!(mask & (1 << mul[f][g]))) todo.push(mul[f][g]);
      if (!(mask & (1 << mul[g][f]))) todo.push(mul[g][f]);
    }
  }
  return mask;
}
const monoids = new Set([1 << one]);
for (const m of monoids)
  for (const f of ids) if (!(m & (1 << f))) monoids.add(extend(m, f));

// For each reachable behavior choose one old presentation. Test whether
// those choices commute with EVERY allowed change (or just the units).
// Propagate each candidate along its orbit and backtrack on conflict.
function selectors(fibers, changes) {
  function go(chosen) {
    const r = [...fibers.keys()].find(k => !chosen.has(k));
    if (r === undefined) return 1;
    let count = 0;
    candidate: for (const a of fibers.get(r)) {
      const next = new Map(chosen);
      for (const b of changes) {
        const s = mul[r][b], c = mul[a][b];
        if (next.has(s) && next.get(s) !== c) continue candidate;
        next.set(s, c);
      }
      count += go(next);
    }
    return count;
  }
  return go(new Map());
}

function check(M, u) {
  const fibers = new Map();
  for (const g of M) {
    const r = mul[u][g];
    if (!fibers.has(r)) fibers.set(r, []);
    fibers.get(r).push(g);
  }
  const natural = selectors(fibers, M);
  const iso = selectors(fibers, M.filter(g => perm.includes(g)));
  // Independently search the old endomaps for a single normalizer.
  const normal = M.filter(n => mul[u][n] === u && [...fibers.values()].every(xs =>
    xs.every(g => mul[n][g] === mul[n][xs[0]])));
  assert.equal(natural, normal.length);
  assert.ok(natural <= iso);
  assert.ok(normal.every(n => mul[n][n] === n));
  // Can *any* evaluator give a unique parametrization? Separately
  // search both arrows of a splitting through the one available object.
  const rep = [...fibers.keys()].some(v => {
    const images = new Set(M.map(g => mul[v][g]));
    return images.size === M.length && images.size === fibers.size;
  });
  const split = M.some(p => M.some(i => mul[p][i] === one && normal.includes(mul[i][p])));
  assert.equal(rep, split);
  if (rep) assert.ok(natural > 0);
  return rep ? 'represented' : natural ? 'stableOnly' : iso ? 'invertibleOnly' : 'noEquivariant';
}

const totals = {represented:0, stableOnly:0, invertibleOnly:0, noEquivariant:0};
const counts = Array.from({length:3}, () => ({...totals}));
const rows = new Map();
for (const mask of monoids) {
  const M = ids.filter(i => mask & (1 << i));
  assert.ok(M.includes(one) && M.every(x => M.every(y => M.includes(mul[x][y]))));
  for (const u of views) {
    const kind = check(M, u);
    counts[new Set(maps[u]).size-1][kind]++;
    totals[kind]++;
    rows.set(mask+','+u, kind);
  }
}
// Every invertible recoding of the input, with the same recoding on
// allowed changes, preserves the classification.
for (const [key, kind] of rows) {
  const [mask, u] = key.split(',').map(Number);
  perm.forEach((p, i) => {
    const reindexed = ids.filter(g => mask & (1 << g)).reduce((m,g) =>
      m | (1 << mul[p][mul[g][inv[i]]]), 0);
    const answer = maps[mul[u][inv[i]]];
    const blocks = [...new Set(answer)];
    const v = number(answer.map(a => blocks.indexOf(a)));
    assert.equal(rows.get(reindexed+','+v), kind);
  });
}
const report = {monoids:monoids.size, views:views.length, cases:rows.size, totals, byBlocks:counts};
assert.deepEqual([monoids.size, views.length, rows.size], [699, 5, 3495]);
assert.deepEqual(totals, {represented:898, stableOnly:1839, invertibleOnly:699, noEquivariant:59});
if (process.argv.includes('--json')) console.log(JSON.stringify(report, null, 2));
else console.log('Handoff census', JSON.stringify(report));
