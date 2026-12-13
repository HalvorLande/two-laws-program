// Fixed source, target covariance only. A query names a particular
// permutation f and its own partition of possible target pins. Two
// queries are ordered and may name the same f, even with the same view.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i) => i)
const permutations = xs => !xs.length ? [[]] : xs.flatMap(x =>
  permutations(xs.filter(y => y !== x)).map(ys => [x,...ys]))

// Restricted growth strings enumerate partitions once up to view labels.
function partitions(n, prefix = [], blocks = 0) {
  if (prefix.length === n) return [prefix]
  return range(blocks+1).flatMap(b =>
    partitions(n,[...prefix,b],Math.max(blocks,b+1)))
}

// First obtain the orbits of (f,y) under simultaneous target relabeling.
// Search uses only adjacent swaps of target labels. Check the inverse
// image description independently once all orbits have been obtained.
function targetOrbits(n, fs) {
  const id = new Map(fs.map((f,i) => [String(f),i]))
  const swaps = range(n-1).map(i => y => y === i ? i+1 : y === i+1 ? i : y)
  const orbit = fs.map(() => Array(n).fill(-1))
  const sizes = []
  for (const i of fs.keys()) for (let y=0; y<n; y++) {
    if (orbit[i][y] !== -1) continue
    const queue = [[i,y]]
    orbit[i][y] = sizes.length
    for (const [j,z] of queue) for (const b of swaps) {
      const k = id.get(String(fs[j].map(b))), v = b(z)
      if (orbit[k][v] === -1) {
        orbit[k][v] = sizes.length
        queue.push([k,v])
      }
      assert.equal(orbit[k][v],sizes.length)
    }
    sizes.push(queue.length)
  }
  assert.deepEqual(sizes,Array(n).fill(fs.length))
  const roles = orbit[id.get(String(range(n)))]
  for (const [i,f] of fs.entries()) for (let y=0; y<n; y++)
    assert.equal(orbit[i][y],roles[f.indexOf(y)])
  return {orbit,sizes}
}

// Each nonempty union of orbits is one possible Boolean admission policy.
// Compute splits directly by executing all approved permutations at every
// fixed pair of marks, including permutations with no public query.
function policies(n,fs,orbit) {
  return range(2**n-1).map(i => {
    const allow = orbit.map(row => row.map(o => Boolean((i+1) & (1<<o))))
    let split = 0
    for (let x=0; x<n; x++) for (let y=0; y<n; y++) {
      const outcomes = new Set()
      for (const [j,f] of fs.entries()) if (allow[j][y]) outcomes.add(f[x] === y)
      if (outcomes.size === 2) split |= 1 << (n*x+y)
    }
    const source = fs[0].reduce((mask,y,x) => mask | (Number(allow[0][y])<<x),0)
    return {allow,source,split}
  })
}

// Can an exact yes/no decision be implemented using just this view?
function reads(row,view) {
  const answers = []
  for (const [y,b] of view.entries()) {
    if (answers[b] !== undefined && answers[b] !== row[y]) return false
    answers[b] = row[y]
  }
  return true
}

// Compute reachability on source positions by looking forward through
// each named map. This calculation has no access to the policy tables.
function components(n,qs) {
  const reach = range(n).map(x => 1<<x)
  for (const {f,view} of qs)
    for (let u=0; u<n; u++) for (let v=0; v<n; v++)
      if (view[f[u]] === view[f[v]]) reach[u] |= 1<<v
  for (let k=0; k<n; k++) for (let u=0; u<n; u++)
    if (reach[u] & (1<<k)) reach[u] |= reach[k]
  return reach
}

function inspect(n,qs,ps) {
  const reach = components(n,qs)
  const blocks = new Set(reach)
  const allPairs = (1<<(n*n))-1
  const entailed = Array(n).fill((1<<n)-1)
  let compatible = 0, universalSplit = allPairs
  for (const [i,p] of ps.entries()) {
    const visible = qs.every(q => q.readable[i])
    let union = true
    for (const block of blocks)
      if ((p.source & block) && (p.source & block) !== block) union = false
    assert.equal(visible,union)
    if (!visible) continue
    compatible++
    universalSplit &= p.split
    for (let u=0; u<n; u++) if (p.source & (1<<u)) entailed[u] &= p.source
  }
  assert.equal(compatible,2**blocks.size-1)
  assert.equal(universalSplit,blocks.size === 1 ? allPairs : 0)
  // Additional symmetry for a single distinguished source pin.
  // Its stabilizer permutes every other source position freely.
  // Test the full set of such policies against the hidden-hit criterion.
  for (let x=0; x<n; x++) {
    let count = 0
    for (const [i,p] of ps.entries()) {
      const others = ((1<<n)-1) ^ (1<<x)
      const offPin = p.source & others
      if (offPin !== 0 && offPin !== others) continue
      if (qs.every(q => q.readable[i])) count++
    }
    const hidesHit = qs.some(q =>
      q.view.some((v,y) => y !== q.f[x] && v === q.view[q.f[x]]))
    assert.equal(count,hidesHit ? 1 : 3)
  }
  // Which permissions follow from one actual approval?
  assert.deepEqual(entailed,reach)
  const commonHiddenPair = new Set(range(n).map(y =>
    String(qs.map(q => q.view[y])))).size < n
  return {components:blocks.size,compatible,commonHiddenPair}
}

const expectedPermutations = {2:2,3:6,4:24}
const expectedPartitions = {2:2,3:5,4:15}
const results = [], examples = []
for (const n of [2,3,4]) {
  const fs = permutations(range(n)), views = partitions(n)
  assert.equal(new Set(fs.map(String)).size,expectedPermutations[n])
  assert.equal(new Set(views.map(String)).size,expectedPartitions[n])
  const {orbit,sizes} = targetOrbits(n,fs)
  const ps = policies(n,fs,orbit)
  const queries = fs.flatMap((f,i) => views.map(view =>
    ({f,view,readable:ps.map(p => reads(p.allow[i],view))})))
  for (const count of [1,2]) {
    const byComponents = Array(n).fill(0)
    let systems = 0, connectedWithoutCommonPair = 0, compatiblePolicies = 0
    function check(qs) {
      const r = inspect(n,qs,ps)
      systems++
      byComponents[r.components-1]++
      compatiblePolicies += r.compatible
      if (r.components === 1 && !r.commonHiddenPair) connectedWithoutCommonPair++
    }
    for (const q of queries) {
      if (count === 1) check([q])
      else for (const p of queries) check([q,p])
    }
    assert.equal(systems,queries.length**count)
    results.push({n,queries:count,orbitSizes:sizes,systems,byComponents,
      connectedWithoutCommonPair,policyChecks:systems*ps.length,compatiblePolicies})
  }
  if (n === 3) {
    // Same views, no hidden pair common to both. Changing only the second
    // map makes the two hidden pairs pull back to different or equal edges.
    const get = (f,v) => queries.find(q => String(q.f) === f && String(q.view) === v)
    for (const [f,c] of [['1,0,2',1],['0,2,1',2]]) {
      const qs = [get('0,1,2','0,0,1'),get(f,'0,1,0')]
      const result = inspect(n,qs,ps)
      assert.equal(result.commonHiddenPair,false)
      assert.equal(result.components,c)
      examples.push({queries:qs.map(({f,view}) => ({f,view})),...result})
    }
  }
}

const sum = k => results.reduce((s,r) => s+r[k],0)
const totals = {systems:sum('systems'),policyChecks:sum('policyChecks'),
  compatiblePolicies:sum('compatiblePolicies'),
  connected:results.reduce((s,r) => s+r.byComponents[0],0),
  connectedWithoutCommonPair:sum('connectedWithoutCommonPair')}
if (process.argv.includes('--json')) console.log(JSON.stringify({totals,results,examples},null,2))
else {
  console.log(`Occlusion on 2–4 positions. ${totals.policyChecks} policy checks across ${totals.systems} query systems.`)
  console.log(`Connected in ${totals.connected} systems, including ${totals.connectedWithoutCommonPair} without a common hidden pair.`)
}
