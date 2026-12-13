// Each matching is a permutation from left slots to right slots. Independent
// coordinates put the labelled private pins first on each side. A recoding
// of one endpoint must fix each of its pins, even if the other side moves.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i) => i)
const fact = n => n ? n * fact(n-1) : 1
const choose = (n,k) => fact(n) / (fact(k)*fact(n-k))
const permutations = xs => xs.length === 0 ? [[]] : xs.flatMap(x =>
  permutations(xs.filter(y => y !== x)).map(ys => [x,...ys]))

function graph(n) {
  const ps = permutations(range(n))
  const index = new Map(ps.map((p,i) => [String(p),i]))
  assert.equal(index.size, fact(n))
  // Adjacent swaps in each unpinned suffix generate its full symmetric
  // group. Precompute all such pre- and post-compositions for this n.
  const left = ps.map(p => range(n-1).map(i =>
    index.get(String(p.with(i,p[i+1]).with(i+1,p[i])))))
  const right = ps.map(p => range(n-1).map(i =>
    index.get(String(p.map(x => x === i ? i+1 : x === i+1 ? i : x)))))
  return {n,ps,left,right}
}

function census({n,ps,left,right}, k,l, shared=false) {
  // A shared pin adds a *constraint* to the matching. Private pins only
  // constrain the relabelings. The control has one shared pin and no others.
  if (shared) assert.ok(k === 1 && l === 1)
  const allowed = p => !shared || p[0] === 0
  const seen = new Set(), signatures = new Set(), byRank = new Map()
  let total = 0
  for (const [start,p] of ps.entries()) {
    if (!allowed(p) || seen.has(start)) continue
    // Compute the entire orbit by graph traversal, without a signature test.
    const orbit = [start]
    seen.add(start)
    function visit(j) {
      if (seen.has(j)) return
      seen.add(j)
      orbit.push(j)
    }
    for (const i of orbit) {
      for (let d=k; d<n-1; d++) visit(left[i][d])
      for (let d=l; d<n-1; d++) visit(right[i][d])
    }

    // Row i records which right pin (if any) receives left pin i.
    const rows = q => q.slice(0,k).map(x => x < l ? x : -1)
    const key = String(rows(p))
    assert.ok(!signatures.has(key), 'One coincidence matrix split into multiple orbits')
    signatures.add(key)
    for (const i of orbit) {
      assert.ok(allowed(ps[i]))
      assert.equal(String(rows(ps[i])),key)
    }
    const r = rows(p).filter(x => x >= 0).length
    const free = n-k-l+r
    assert.ok(free >= 0)
    assert.equal(orbit.length, fact(n-k)*fact(n-l)/fact(free))
    const bucket = byRank.get(r) ?? {r,classes:0,size:orbit.length}
    bucket.classes++
    byRank.set(r,bucket)
    total += orbit.length
  }
  assert.equal(total, fact(shared ? n-1 : n))
  for (let r=0; r<=Math.min(k,l); r++) {
    const possible = r >= k+l-n && (!shared || r===1)
    const count = possible ? choose(k,r)*choose(l,r)*fact(r) : 0
    assert.equal(byRank.get(r)?.classes ?? 0, count)
  }
  if (k===0 || l===0 || shared) assert.equal(signatures.size,1)
  if (k===1 && l===1 && !shared) assert.equal(signatures.size,n===1 ? 1 : 2)
  return {n,k,l,shared,matchings:total,classes:signatures.size,
          byRank:[...byRank.values()].sort((a,b) => a.r-b.r)}
}

const results = []
for (let n=1; n<=7; n++) {
  const g = graph(n)
  for (const k of range(n+1)) for (const l of range(n+1))
    results.push(census(g,k,l))
  results.push(census(g,1,1,true))
}
const cases = results.length
const matchings = results.reduce((s,x) => s+x.matchings,0)
if (process.argv.includes('--json')) console.log(JSON.stringify({cases,matchings,results},null,2))
else {
  console.log(`Reconciliation on 1–7 slots. Checked ${matchings} matching instances across ${cases} cases.`)
  console.table(results.filter(({n,k,l}) =>
    (n===2 && k<=1 && l<=1) || (n===7 && k===l && k>=1 && k<=2))
    .map(({byRank,...row}) => ({...row, 'classes × size':byRank.map(b => `${b.classes}×${b.size}`).join(' + ')})))
}
