// Finite readback diagnostics. Kernels are compared only on actual inputs.
// No claim about a manifest, free fields or which trials are authorized.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i) => i)
const distinct = xs => new Set(xs).size

// Restricted growth strings give each unlabeled partition exactly once.
function* partitions(n, xs = [], blocks = 0) {
  if (xs.length === n) { yield {xs, blocks}; return }
  for (let i=0; i<=blocks; i++) yield* partitions(n, [...xs,i], Math.max(blocks,i+1))
}

// A bit for each pair identified by a reading. Used only up to n=6.
function kernel(xs) {
  let mask = 0
  for (let i=0; i<xs.length; i++) for (let j=0; j<i; j++)
    mask = 2*mask + Number(xs[i] === xs[j])
  return mask
}
const refines = (fine,coarse) => (fine & coarse) === fine

// A tag may depend on the history. Its meaning may change across views.
function width(view, answers) {
  const fibers = new Map()
  const rank = view.map((v,i) => {
    if (!fibers.has(v)) fibers.set(v, [])
    const row = fibers.get(v)
    if (!row.includes(answers[i])) row.push(answers[i])
    return row.indexOf(answers[i])
  })
  for (let i=0; i<view.length; i++) assert.equal(fibers.get(view[i])[rank[i]], answers[i])
  return Math.max(...Array.from(fibers.values(), row=>row.length))
}

function census(n) {
  const all = [...partitions(n)].map(p=>({...p,k:kernel(p.xs)}))
  assert.equal(distinct(all.map(p=>p.k)), all.length)
  const counts = {n, partitions:all.length, tasks:0, triples:0, isolated:0,
    widthHistogram:{}, multipleOptimalTags:0}
  for (const v of all) for (const a of all) {
    counts.tasks++
    const joint = v.k & a.k
    const bound = width(v.xs,a.xs)
    let best = n+1, ways = 0, least = 0
    for (const c of all) {
      counts.triples++
      // As a complete seal c must decode both uses. As an auxiliary
      // message it only has to provide the missing answer together with v.
      if (refines(c.k,v.k) && refines(c.k,a.k)) {
        assert.ok(refines(c.k,joint))
        if (refines(joint,c.k)) least++
      }
      if (!refines(v.k & c.k,a.k)) continue
      if (c.blocks < best) { best = c.blocks; ways = 0 }
      if (c.blocks === best) ways++
    }
    assert.equal(least,1)
    assert.equal(best,bound)
    assert.equal(best===1,refines(v.k,a.k))
    if (best === 1) counts.isolated++
    if (ways > 1) counts.multipleOptimalTags++
    counts.widthHistogram[best] = (counts.widthHistogram[best] ?? 0)+1
  }
  return counts
}

function tables(n, arity) {
  return range(n**arity).map(i=>range(arity).map(j=>Math.floor(i/n**j)%n))
}

// A decoder exists on the image iff all rows at one output agree.
function recovers(y,out,tag,x) {
  const decoded = new Map()
  for (let i=0; i<x.length; i++) {
    const key = [y[i],out[i],tag[i]].join(',')
    if (decoded.has(key) && decoded.get(key)!==x[i]) return false
    decoded.set(key,x[i])
  }
  return true
}

function position(n) {
  const rows = range(n*n), x = rows.map(i=>Math.floor(i/n)), y = rows.map(i=>i%n)
  const all = tables(n,n*n), maps = tables(n,n)
  const natural = all.filter(out=>maps.every(h=>rows.every(i=>
    out[h[x[i]]*n+h[y[i]]] === h[out[i]])))
  // Just one observable t=0 and the substitutions through that test,
  // evaluated on the one generic pair u=0, v=1.
  const local = all.filter(out=>rows.every(i=>out[i] === (out[1]===0 ? x[i] : y[i])))
  assert.deepEqual(natural,local)
  assert.equal(natural.length,2)
  const totals = {n, outputs:all.length, natural:natural.length, extras:0, trials:0,
    possible:0, positionEssential:0, extraEssential:0, neitherEssential:0, fixedTags:0}
  for (const {xs:tag} of partitions(rows.length)) {
    totals.extras++
    const stable = maps.every(h=>rows.every(i=>tag[h[x[i]]*n+h[y[i]]]===tag[i]))
    if (stable) totals.fixedTags++
    const viaTag = recovers(y,y,tag,x)
    for (const out of natural) {
      totals.trials++
      if (!recovers(y,out,tag,x)) continue
      totals.possible++
      const delivered = out.every((v,i)=>v===x[i])
      const direct = recovers(y,out,y,x)
      assert.equal(delivered,direct)
      assert.ok(delivered || viaTag)
      // Inputs (0,1) and (1,1) have identical non-position data.
      if (tag[1]===tag[n+1] || stable) assert.ok(delivered)
      if (!viaTag) totals.positionEssential++
      else if (!direct) totals.extraEssential++
      else totals.neitherEssential++
    }
  }
  assert.equal(totals.fixedTags,1)
  assert.equal(totals.positionEssential+totals.neitherEssential,totals.extras)
  assert.equal(totals.extraEssential,totals.neitherEssential)
  return totals
}

function routes(n) {
  const ys = range(n)
  const paths = tables(n,n).filter(p=>distinct(p)===n)
  const inverse = paths.map(p=>ys.map(y=>p.indexOf(y)))
  const labelClass = inverse.map(xs=>xs.join(','))
  let min = paths.length
  for (const {xs,blocks} of partitions(paths.length)) {
    const works = ys.every(y=>paths.every((_,i)=>paths.every((_,j)=>
      xs[i]!==xs[j] || inverse[i][y]===inverse[j][y])))
    if (works) min = Math.min(min,blocks)
  }
  assert.equal(min,distinct(labelClass))
  const conditional = width(paths.flat(),paths.flatMap(()=>ys))
  assert.equal(conditional,n)
  return {n, routes:paths.length, routeOnly:min, viewDependent:conditional}
}

// Direct exchange and the two-edge identity. Read the first OLD value.
function triangle() {
  const inputs = tables(2,2)
  const ends = inputs.map(([x,y])=>[y,x]).concat(inputs).map(p=>p.join(','))
  const answers = [...inputs,...inputs].map(p=>p[0])
  const sizes = Object.fromEntries([...new Set(ends)].map(y=>
    [y,distinct(answers.filter((_,i)=>ends[i]===y))]))
  assert.deepEqual(sizes,{'0,0':1,'1,1':1,'0,1':2,'1,0':2})
  return {sizes, width:width(ends,answers)}
}

const tasks = [1,2,3,4,5,6].map(census)
const positions = [2,3].map(position)
const examples = [2,3].map(routes)
const totals = Object.fromEntries(['tasks','triples','isolated','multipleOptimalTags'].map(k=>
  [k,tasks.reduce((s,t)=>s+t[k],0)]))
const result = {totals,tasks,positions,routes:examples,triangle:triangle()}
assert.deepEqual(totals,{tasks:44168, triples:8509544, isolated:2905, multipleOptimalTags:40991})
assert.deepEqual(positions.map(p=>[p.trials,p.positionEssential,p.extraEssential]),
  [[30,8,7],[42294,18176,2971]])
if (process.argv.includes('--json')) console.log(JSON.stringify(result,null,2))
else console.log('Receiver checks.',totals.tasks,'observation pairs,',totals.triples,
  'storage trials,',totals.isolated,'readable from the view alone.',
  positions.reduce((s,p)=>s+p.trials,0),'uniform position and auxiliary combinations.',
  'Three values under all permutations require',examples[1].routeOnly,
  'route-only labels or',examples[1].viewDependent,'view-dependent labels.')
