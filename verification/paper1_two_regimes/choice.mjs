// The off branch stores a. At (o,on) return the late input v.
// Count all monotone completions on the ordered model's two-slot
// parameter context, and those adding no new individual behavior.
import assert from 'node:assert/strict';

const V = [0,1,2,3,4,5];
const le = (a,b) => a <= b && !(a === 3 && b === 4);
const swap = a => a === 3 ? 4 : a === 4 ? 3 : a;
const below = (f,g) => V.every(v => le(f[v],g[v]));
const key = f => f.join('');
const constant = a => V.map(() => a);
const original = [...V.map(constant),V];
const oldKeys = new Set(original.map(key));
const recode = f => V.map(v => swap(f[swap(v)]));
const report = {monotone:0, completions:0, symmetric:0, byExtraRows:{},
  exactNormalizers:0,extraStates:0};

// Enumerate all endomaps by tables. An on-row at a must dominate
// the identity and the constant a, as well as each earlier on-row.
const choices = V.map(() => []);
for (let k=0; k<6**6; k++) {
  const f = V.map(v => Math.floor(k / 6**v) % 6);
  if (V.some(a => V.some(b => le(a,b) && !le(f[a],f[b])))) continue;
  report.monotone++;
  if (below(V,f)) for (const a of V) if (below(constant(a),f)) choices[a].push(f);
}
const rows = [V];
let unique;
function visit(a) {
  if (a === 6) {
    report.completions++;
    const extra = new Set(rows.map(key).filter(x => !oldKeys.has(x))).size;
    report.byExtraRows[extra] = (report.byExtraRows[extra] ?? 0) + 1;
    if (V.every(x => key(rows[swap(x)]) === key(recode(rows[x])))) report.symmetric++;
    if (!extra) {
      assert.equal(unique,undefined);
      unique = rows.slice();
    }
    return;
  }
  for (const r of choices[a]) {
    if (rows.every((s,b) => !le(b,a) || below(s,r))) {
      rows.push(r);
      visit(a+1);
      rows.pop();
    }
  }
}
visit(1);
assert.deepEqual(unique,[V,...V.slice(1).map(() => constant(5))]);

// Independent count via cell-wise constraint propagation, using only
// the covering relations of the domain. No row classification here.
const pred = [[],[0],[1],[2],[2],[3,4]];
const table = V.map(() => []);
table[0] = V;
function fill(n) {
  if (n === 36) return 1;
  const a = Math.floor(n/6), v = n % 6;
  let total = 0;
  for (const t of V) if (le(a,t) && pred[a].every(x => le(table[x][v],t))
                              && pred[v].every(z => le(table[a][z],t))) {
    table[a][v] = t;
    total += fill(n+1);
  }
  return total;
}
assert.equal(fill(6),report.completions);

// Select one representative per behavioral class. Does the resulting
// endomap of the 12 preparations preserve order and standards?
const states = V.flatMap(a => [0,1].map(bit => ({a,bit,f:bit ? unique[a] : constant(a)})));
const before = (x,y) => le(x.a,y.a) && x.bit <= y.bit;
const groups = original.map(f => states.filter(s => key(s.f) === key(f)));
report.extraStates = states.length - groups.length;
const representatives = [];
function choose(n) {
  if (n === groups.length) {
    const norm = x => representatives.find(y => key(y.f) === key(x.f));
    if (states.some(x => (x.a === 0 && norm(x).a !== 0) ||
        states.some(y => before(x,y) && !before(norm(x),norm(y))))) return;
    for (const x of states) {
      assert.equal(norm(norm(x)),norm(x));
      for (const y of states) assert.equal(before(norm(x),norm(y)),below(x.f,y.f));
    }
    assert.deepEqual([representatives[5].a,representatives[5].bit],[5,1]);
    report.exactNormalizers++;
    return;
  }
  for (const x of groups[n]) { representatives.push(x); choose(n+1); representatives.pop(); }
}
choose(0);
assert.deepEqual(report,{monotone:496,completions:3342,symmetric:100,
  byExtraRows:{0:1,1:81,2:809,3:1390,4:1061},exactNormalizers:1,extraStates:5});
if (process.argv.includes('--json')) console.log(JSON.stringify(report,null,2));
else console.log('Projection choice census', JSON.stringify(report));
