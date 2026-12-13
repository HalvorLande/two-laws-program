// Exhaustive finite views on labelled, nonempty rows. A view's symbols
// are precisely its attained values, named in order of first occurrence.
// Repeated views and relabellings of their symbols carry no extra rights.
import assert from 'node:assert/strict';

function* partitions(n, p = [0]) {
  if (p.length === n) {
    yield p;
    return;
  }
  for (let i = 0; i <= Math.max(...p) + 1; i++)
    yield* partitions(n, [...p, i]);
}

// Explicitly construct a decoder. Independent of the kernel calculation.
function factors(t, v) {
  const d = [];
  for (let i = 0; i < t.length; i++) {
    if (d[v[i]] === undefined) d[v[i]] = t[i];
    if (d[v[i]] !== t[i]) return false;
  }
  return true;
}

// Encode the set of unordered pairs the view equates.
function kernel(v) {
  let mask = 0;
  for (let i = 0; i < v.length; i++)
    for (let j = 0; j < i; j++)
      mask = (mask << 1) | Number(v[i] === v[j]);
  return mask;
}

function census(n) {
  const views = [...partitions(n)];
  const ks = views.map(kernel);
  const tests = views.map(v => ({
    size: Math.max(...v) + 1,
    via: views.reduce((m, w, j) => m | (Number(factors(v, w)) << j), 0),
    kernel: kernel(v),
  }));
  // For each pair, find all views that can produce the paired output.
  const upper = views.map(v => views.map(w => {
    const pair = v.map((x, r) => x * n + w[r]);
    assert.equal(kernel(pair), kernel(v) & kernel(w));
    return views.reduce((m, u, j) => m | (Number(factors(pair, u)) << j), 0);
  }));
  const bits = Array.from({length: 1 << n}, (_, t) => {
    const answer = Array.from({length:n}, (_, r) => (t >> r) & 1);
    return views.reduce((m, v, j) => m | (Number(factors(answer, v)) << j), 0);
  });
  const families = (1 << views.length) - 1;
  const firstMiss = Array(n + 1).fill(0);
  let directed = 0, bitClosed = 0;
  for (let mask = 1; mask <= families; mask++) {
    const ids = views.map((_, i) => i).filter(i => mask & (1 << i));
    const common = ids.every(i => ids.every(j => (mask & upper[i][j]) !== 0));
    const all = ids.reduce((k, i) => k & ks[i], ks[0]);
    assert.equal(common, ids.some(i => ks[i] === all));
    const missing = tests.filter(t => (t.kernel & all) === all && !(mask & t.via));
    assert.equal(common, missing.length === 0);
    if (common) directed++;
    else firstMiss[Math.min(...missing.map(t => t.size))]++;
    // Negation is local. Closure under AND therefore tests every Boolean
    // gate. A gate is a curried client at one view applied at another.
    const ok = bits.map(m => Boolean(m & mask));
    const old = bits.map((_, i) => i).filter(i => ok[i]);
    const closed = old.every(a => old.every(b => ok[a & b]));
    assert.equal(closed, !missing.some(t => t.size <= 2));
    if (closed) bitClosed++;
  }
  // All k-way partitions on k+1 rows. Every k-valued answer already
  // factors, yet pairing two available views can recover the row.
  if (n >= 3) {
    const proper = views.filter(v => Math.max(...v) < n - 1);
    assert.ok(proper.every(v => !factors(views.at(-1), v)));
    assert.ok(proper.some(v => proper.some(w => (kernel(v) & kernel(w)) === 0)));
    assert.ok(firstMiss[n] > 0);
  }
  return {n, views:views.length, families, directed, bitClosed, firstMiss:firstMiss.slice(2)};
}

const results = [1, 2, 3, 4].map(census);
assert.deepEqual(results.map(r => [r.views, r.directed, r.bitClosed, r.firstMiss]), [
  [1, 1, 1, []],
  [2, 3, 3, [0]],
  [5, 23, 25, [6, 2]],
  [15, 16495, 25885, [6882, 9134, 256]],
]);
if (process.argv.includes('--json')) console.log(JSON.stringify(results, null, 2));
else console.log('Composition census', JSON.stringify(results));
