// A separate post-seal cone, no changes to model.mjs, its scoring
// function, or the founding grammar. States are 2*visible + hidden.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {mode, sieve, dominates} from './model.mjs'
import {generate} from './generate.mjs'

const states = [0,1,2,3]
const visible = [0,0,1,1]
const flip = [1,0,3,2]
const all = Array.from({length:256}, (_,i) => states.map(k => (i >> (2*k)) & 3))
const permutations = all.filter(f => new Set(f).size === 4)
const key = f => f.join('')
const pre = (f,t) => f.map(i => t[i])
const descends = f => states.every(i => visible[f[i]] === visible[f[flip[i]]])

// Score all attainable Boolean readings, by exact truth table. Closure
// under every finite word in the old and offered commands. One proposed
// table per transaction. No mark, privileged transposition or hit bonus.
function closure(ops) {
  const tests = new Map([[key(visible),visible]])
  for (const t of tests.values()) for (const op of ops) {
    const u=pre(op,t)
    tests.set(key(u),u)
  }
  return new Set(tests.keys())
}
const prior = closure([flip])
const agenda = mode({covered:true, entries:['old']})
function grade(maps, cost, scale, spectator=false) {
  const offers = maps.map(f => {
    const tests = closure([flip,f])
    const gain = new Set([...tests].filter(t => !prior.has(t)))
    return {items:[f],id:key(f),cost:cost(f),gain}
  })
  // An unrelated productive singleton test at the same burden.
  if (spectator) offers.push({id:'external',items:['external'],cost:1,gain:new Set(['external'])})
  return sieve(agenda,offers,scale)
}

// Diagnostics below are downstream of selection. Keep exactly the
// archived input 3, its other presentation 2, and swap-read test 0101.
const exposes = o => [...o.gain].some(t => t !== 'external' && t[3] !== t[2])
const exact = o => o.gain.has('0101')
const uniform = () => 1
function audit(maps,cost,scale,spectator=false) {
  const {prime,eligible} = grade(maps,cost,scale,spectator)
  for (const o of prime) for (const r of prime)
    if (dominates(r,o) && exposes(o)) assert.ok(exposes(r))
  assert.equal(prime.some(exposes),eligible.some(exposes))
  assert.equal(eligible.every(exposes),prime.every(o =>
    exposes(o) || prime.some(r => dominates(r,o))))
  // Conjugate the whole experiment by all permutations fixing the
  // old visible bit. Offer set, burden, grades and gain tables agree.
  for (const a of permutations.filter(f => key(pre(f,visible))===key(visible))) {
    assert.deepEqual(pre(a,flip),pre(flip,a))
    const inv = states.map(i => a.indexOf(i))
    for (const o of eligible.filter(o => o.id!=='external')) {
      const id = key(pre(pre(inv,o.items[0]),a))
      const r = eligible.find(w => w.id===id)
      assert.ok(r && r.cost===o.cost)
      assert.deepEqual(new Set([...o.gain].map(t => key(pre(inv,t)))),r.gain)
    }
  }
  return {offers:maps.length+Number(spectator),prime:prime.length,eligible:eligible.length,
          expose:eligible.filter(exposes).length,exact:eligible.filter(exact).length,
          profiles:new Set(eligible.map(o=>[...o.gain].sort().join('|'))).size}
}

assert.equal(permutations.length,24)
assert.ok(prior.size===1 && prior.has('0011'))
const moved = f => Math.max(1,states.filter(i=>i!==f[i]).length)
const results = {
  reversible:audit(permutations,uniform,1),
  deterministic:audit(all,uniform,1),
  coarseReversible:audit(permutations.filter(descends),uniform,1),
  coarseDeterministic:audit(all.filter(descends),uniform,1),
  commute:audit(permutations.filter(f=>key(pre(f,flip))===key(pre(flip,f))),uniform,1),
  spectator:audit(permutations,uniform,1,true),
  supportCost:audit(permutations,moved,4),
  tooCostly:audit(permutations,uniform,0)
}
assert.deepEqual(Object.values(results).map(r =>
  [r.offers,r.prime,r.eligible,r.expose,r.exact,r.profiles]),[
  [24,20,8,8,8,1], [256,240,40,40,24,3],
  [8,4,4,0,0,1], [64,48,48,0,0,3],
  [8,4,4,0,0,1], [25,21,9,8,8,2], [24,20,12,12,10,3], [24,0,0,0,0,0]
])

// Test the named command, independently of the closure of its language.
// Each old fiber has exactly one point with new immediate reading 1.
const winners = grade(permutations,uniform,1).eligible
function mark(g,v) {
  const matches = states.filter(i=>visible[i]===v && visible[g[i]]===1)
  assert.equal(matches.length,1)
  return matches[0]
}
const symmetries = permutations.filter(a=>key(pre(a,visible))===key(visible))
const conjugate = (g,a) => pre(pre(states.map(i=>a.indexOf(i)),g),a)
const orbits = new Set()
const rows = winners.map(o=>{
  const g=o.items[0]
  const points=[0,1].map(v=>mark(g,v))
  for(const a of symmetries) for (const v of [0,1])
    assert.equal(mark(conjugate(g,a),v),a[points[v]])
  orbits.add(symmetries.map(a=>key(conjugate(g,a))).sort()[0])
  assert.equal(o.gain.size,5)
  return [o.id,key(points)]
})
assert.equal(new Set(rows.map(r=>r[1])).size,4)
assert.equal(orbits.size,2)
// Separate sensitivity run. Count one gain per orbit of Boolean
// readings under the old private recodings. Keep commands distinct
// until the post-run check. Compare immediate marks after selection.
const quotient = t => symmetries.map(a => key(pre(a,t))).sort()[0]
const orbitOffers = permutations.map(f=>{
  const readings = closure([flip,f])
  const gain = new Set([...readings].filter(t=>!prior.has(t)).map(quotient))
  return {id:key(f),items:[f],cost:1,gain,readings}
})
const orbitWinners = sieve(agenda,orbitOffers,1).eligible
const orbitScores = {
  eligible:orbitWinners.length,
  gainClasses:[...new Set(orbitWinners.map(o=>o.gain.size))],
  immediate:orbitWinners.filter(o=>!descends(o.items[0])).length,
  exact:orbitWinners.filter(o=>o.readings.has('0101')).length,
  commandOrbits:new Set(orbitWinners.map(o =>
    symmetries.map(a=>key(conjugate(o.items[0],a))).sort()[0])).size
}
assert.deepEqual(orbitScores,{eligible:16,gainClasses:[2],immediate:16,exact:12,commandOrbits:4})
const swapOffer=grade(permutations,uniform,1).prime.find(o=>o.id==='0213')
assert.ok(swapOffer && winners.every(o=>dominates(o,swapOffer)))
console.log(JSON.stringify({results,rows,orbits:orbits.size,orbitScores,swap:[...swapOffer.gain]}))

// Inspect the actual founding receipt separately. Check every generated
// schema shape, rather than inferring a port from 'motion' or F2.
const receipt=JSON.parse(readFileSync(new URL('results.json',import.meta.url)))
const shapes = {repair:'arities cost id kind',prefix:'cost id keep kind',
  finite:'cost id kind size',tree:'arities cost id kind',graph:'cost id kind ranks'}
const inventory=new Map()
for (const {config} of Object.values(receipt.runs)) {
  for (const a of generate(receipt.boundary,config).list) {
    assert.equal(Object.keys(a).sort().join(' '),shapes[a.kind])
    inventory.set(a.id,a)
  }
}
assert.deepEqual([...inventory.keys()].sort(),receipt.catalog.list.map(a=>a.id).sort())
console.log('Founding grammar:',Object.keys(receipt.runs).length,'profiles,',inventory.size,'schema shapes/instances, no old-fiber address field.')
