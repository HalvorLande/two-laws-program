// All growing subsets of the upper fork on the ordered Unit context.
// Compute on whole input environments, then compare with endpoint tests.
import assert from 'node:assert/strict';

const stages = [0,1,2,3,4,5];
const values = [0,1,2];
const prior = (x,y) => x <= y && !(x === 3 && y === 4);
const le = (a,b) => a === b || b === 2;
const has = (mask,v) => Boolean(mask & (1 << v));
const fiber = mask => values.filter(v => has(mask,v));
const swap = v => v === 2 ? 2 : 1-v;
const rename = mask => fiber(mask).reduce((m,v) => m | (1 << swap(v)),0);

// For each environment find candidates in the old fiber. At the
// constructor keep the exact input. 'recover' asks for every old
// generated payload at every stage. Here the forward map is inclusion.
// 'lower' solves the one dependent client C(x,d)={a old | a <= d}.
function search(D,kind) {
  const env = stages.flatMap(i => fiber(D[i]).map(d => [i,d]));
  const answer = [];
  function walk(j) {
    if (j === env.length) return true;
    const [i,d] = env[j];
    const locked = i === 0 || (kind === 'recover' && has(D[0],d));
    candidate: for (const a of locked ? [d] : fiber(D[0])) {
      if (kind === 'lower' && !le(a,d)) continue;
      for (let k = 0; k < j; k++) {
        const [h,b] = env[k];
        if (prior(h,i) && le(b,d) && !le(answer[k],a)) continue candidate;
      }
      answer[j] = a;
      if (walk(j+1)) return true;
    }
    return false;
  }
  if (!walk(0)) return null;
  return new Map(env.map(([i,v],k) => [i*3+v,answer[k]]));
}

function greatest(A,d) {
  const lower = fiber(A).filter(a => le(a,d));
  return lower.find(a => lower.every(b => le(b,a)));
}

const report = {families:0, seeded:0, returns:0, recover:0, dependent:0,
  extraFailures:0, varyingDependent:0, renameChecks:0};
for (let n = 0; n < 8**6; n++) {
  const D = stages.map(i => (n >> (3*i)) & 7);
  if (stages.some(i => stages.some(j => prior(i,j) && (D[i] & ~D[j])))) continue;
  const A = D[0], F = D[5];
  const back = search(D,'return');
  const generated = search(D,'recover');
  const lower = search(D,'lower');
  const renamed = search(D.map(rename),'lower');
  report.families++;
  if (A) report.seeded++;
  if (back) report.returns++;
  if (generated) report.recover++;
  if (lower) report.dependent++;
  if (back && !lower) report.extraFailures++;
  if (lower && A !== F) report.varyingDependent++;
  assert.equal(Boolean(back), !((!A && F !== 0) || (A === 3 && F === 7)));
  assert.equal(Boolean(generated), Boolean(back)); // particular to this palette
  assert.equal(Boolean(lower), fiber(F).every(d => greatest(A,d) !== undefined));
  assert.equal(Boolean(renamed), Boolean(lower));
  if (lower) for (const i of stages) for (const d of fiber(D[i])) {
    const a = lower.get(i*3+d);
    assert.equal(a,greatest(A,d));
    assert.equal(renamed.get(i*3+swap(d)),swap(a));
    report.renameChecks++;
  }
}

// In the fully inhabited counterexample the later fork alone obstructs
// a section. Confirm all its possible choices, including both upper ones.
const atFork = [[0],[1],[0,1]];
assert.ok(atFork.every(xs => xs.length));
assert.ok(atFork[2].every(t => !le(0,t) || !le(1,t)));
assert.deepEqual(report,{families:512, seeded:169, returns:164, recover:164,
  dependent:20, extraFailures:144, varyingDependent:12, renameChecks:178});
if (process.argv.includes('--json')) console.log(JSON.stringify(report,null,2));
else console.log('Dependent input census', JSON.stringify(report));
