// All monotone families over the six-stage poset with fibers drawn
// from the three top colors. Values 0 and 1 in a fiber are incomparable.
// Each is below 2. Their three-bit masks are ordered by inclusion.
import assert from 'node:assert/strict';

const vertices = [0,1,2,3,4,5];
const edges = [[0,1],[1,2],[2,3],[2,4],[3,5],[4,5]];
const le = (i,j) => i <= j && !(i === 3 && j === 4);
const below = (a,b) => a === b || b === 2;
const subset = (a,b) => (a & b) === a;
const elements = mask => [0,1,2].filter(k => mask & (1 << k));

// Direct search for a monotone section of the *constant* initial fiber
// with prescribed restriction at zero. Index the test environment by
// (stage, payload) and propagate all lower constraints.
function direct(D) {
  const env = D.flatMap((m,i) => elements(m).map(x => [i,x]));
  const choices = elements(D[0]), back = [];
  function fill(n) {
    if (n === env.length) return true;
    const [i,x] = env[n];
    tryValue: for (const v of i === 0 ? [x] : choices) {
      for (let m=0; m<n; m++) {
        const [j,y] = env[m];
        if (le(j,i) && below(y,x) && !below(back[m],v)) continue tryValue;
      }
      back[n] = v;
      if (fill(n+1)) return true;
    }
    return false;
  }
  return fill(0);
}

// Independent endpoint test. At the last stage the map must dominate
// the identity on old values. Equality there would be stronger.
function endpoint(A,B) {
  const a = elements(A), b = elements(B);
  for (let j=0; j < a.length ** b.length; j++) {
    const f = [];
    b.forEach((x,i) => { f[x] = a[Math.floor(j / (a.length ** i)) % a.length]; });
    if (a.every(x => below(x,f[x])) &&
        b.every(x => b.every(y => !below(x,y) || below(f[x],f[y])))) return true;
  }
  return false;
}

const report = {families:0, unchanged:0, returns:0, seeded:0, seededFailure:0, emptyFailure:0};
for (let digits=0; digits < 8**6; digits++) {
  const D = vertices.map(i => (digits >> (3*i)) & 7);
  if (!edges.every(([i,j]) => subset(D[i],D[j]))) continue;
  const A = D[0], B = D[5];
  const works = direct(D);
  assert.equal(works, endpoint(A,B));
  // The only inhabited-point obstruction is a fork with no old upper bound.
  assert.equal(!works, (!A && !!B) || (A === 3 && B === 7));
  report.families++;
  if (A === B) report.unchanged++;
  if (works) report.returns++;
  if (A) report.seeded++;
  if (!works) report[A ? 'seededFailure' : 'emptyFailure']++;
}

// On the displayed owner, also check every subcode isomorphism and
// pair of such isomorphisms compatible across two stages, both ways.
const codes = [...Array.from({length:8}, (_,i) => elements(i).map(x => x+3)), vertices];
const included = (A,B) => A.every(x => B.includes(x));
function* permutations(xs) {
  if (xs.length === 0) yield [];
  for (const x of xs) for (const p of permutations(xs.filter(y => y !== x))) yield [x,...p];
}
const isos = [];
for (const A of codes) for (const B of codes) if (A.length === B.length)
  for (const p of permutations(B)) {
    const f = x => p[A.indexOf(x)], g = y => A[p.indexOf(y)];
    if (A.every(x => A.every(y => le(x,y) === le(f(x),f(y))))) isos.push({A,B,f,g});
  }
const run = (b,z) => z === 0 ? b : Math.max(b,2);
const respects = (A,B,f,g) => A.every(x => B.every(y => !le(x,y) || le(f(x),g(y))));
let pairs = 0, squares = 0;
for (const s of isos) for (const t of isos) {
  if (!included(s.A,t.A) || !included(s.B,t.B)) continue;
  if (!respects(s.A,t.A,s.f,t.f) || !respects(s.B,t.B,s.g,t.g)) continue;
  pairs++;
  for (const b of s.A) for (const z of vertices) {
    assert.equal(t.f(run(b,z)), run(s.f(b),z));
    squares++;
  }
}
Object.assign(report,{isos:isos.length, pairs, squares});
assert.deepEqual(report, {families:512, unchanged:8, returns:164, seeded:169, seededFailure:6,
  emptyFailure:342, isos:20, pairs:77, squares:558});
if (process.argv.includes('--json')) console.log(JSON.stringify(report,null,2));
else console.log('Open Unit census', JSON.stringify(report));
