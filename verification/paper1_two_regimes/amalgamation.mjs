// Downstream audit of the 20 fixed runs. An edge is one eligible package.
// Ask whether a different eligible package can still be used unchanged.
// Never equate having the same tests with sharing an installed basis.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {explore} from './explore.mjs'
import {laboratory} from './model.mjs'

const read = file => JSON.parse(readFileSync(new URL(file, import.meta.url),'utf8'))
const acts = read('b3.json')
const {runs} = read('results.json')
const subset = (a,b) => [...a].every(t => b.has(t))
const intersects = (a,b) => [...a].some(t => b.has(t))
const minus = (a,b) => new Set([...a].filter(t => !b.has(t)))
const meet = (a,b) => new Set([...a].filter(t => b.has(t)))
const join = (a,b) => new Set([...a,...b])
const sorted = a => [...a].sort()
const key = xs => sorted(xs).join('|')
const fields = s => new Set(s.split('|').filter(Boolean))
const sum = xs => xs.reduce((m,n) => m+n,0)

function audit(r) {
  const {dag,censusSHA256} = explore(acts,r.config)
  assert.equal(censusSHA256,r.censusSHA256)
  const {space,all,obs} = laboratory(acts,r.config)
  const atoms = new Map(space.list.map(a => [a.id,a]))
  const packages = new Map(all.map(o => [o.id,{id:o.id,cost:o.cost,items:new Set(o.items.map(t=>t.id))}]))
  const profile = base => obs([...base].map(id => atoms.get(id)))
  const {scale,denominator=1} = r.config
  const sufficient = (gain,cost) => gain.size>0 && scale*gain.size>=cost*denominator

  // Reconstruct all marginal judgments from executable sets rather than
  // taking the cause of rejection from an edge label.
  const records = new Map()
  for (const v of dag.values()) {
    if (!v.id) continue // the unique debt payment has no competing edge
    const base = fields(v.id), before = profile(base)
    assert.ok(base.has('E'))
    assert.equal(key(before),v.profile)
    const tests = new Map()
    for (const p of packages.values()) if (!intersects(base,p.items)) {
      const after = profile(join(base,p.items))
      assert.ok(subset(before,after))
      const gain = minus(after,before)
      tests.set(p.id,{...p,gain,suff:sufficient(gain,p.cost)})
    }
    const enough = [...tests.values()].filter(t => t.suff)
    for (const t of enough) {
      t.part = enough.find(p => p.id!==t.id && subset(p.items,t.items))?.id
    }
    const primes = enough.filter(t => !t.part)
    for (const t of primes) {
      t.rival = primes.find(p => p.cost<=t.cost && subset(t.gain,p.gain) &&
                               (p.cost<t.cost || !subset(p.gain,t.gain)))?.id
    }
    const winners = primes.filter(t => !t.rival)
    // Sufficient test independent of any status in the selection chain.
    // Each singleton must have one service worth its whole cost that
    // every at-most-as-cheap implementation must contain it to supply.
    for (const t of tests.values()) {
      t.protected = t.items.size===1 && scale>=denominator*t.cost &&
        [...t.gain].some(q => ![...tests.values()].some(p =>
          p.cost<=t.cost && p.gain.has(q) && !subset(t.items,p.items)))
      if (t.protected) assert.ok(winners.includes(t))
    }
    assert.deepEqual(sorted(winners.map(p => p.id)),sorted(v.next.keys()))
    records.set(v,{base,before,tests,winners})
  }

  // Include the state itself. Every transition strictly adds declarations.
  function future(v) {
    const row = records.get(v)
    if (row.reachable) return row.reachable
    const set = new Set([v.id])
    for (const w of v.next.values()) for (const b of future(w)) set.add(b)
    return row.reachable = set
  }
  const counts = {pairs:0,sharedAtom:0,disjoint:0,squares:0,repacked:0,larger:0,
                  testsOnly:0,separate:0,independentGains:0,independentFailed:0,
                  zeroInteraction:0,zeroFailed:0,protectedOrders:0,protectedSquares:0}
  const directions = {kept:0,spent:0,below:0,part:0,rival:0}
  const examples = {}
  function example(tag,w) {
    const len = x => x.base.length + x.first.length + x.second.length
    if (!examples[tag] || len(w)<len(examples[tag])) examples[tag]=w
  }
  for (const [v,{base,before,winners}] of records) {
    for (const [i,x] of winners.entries()) for (const y of winners.slice(i+1)) {
      counts.pairs++
      if (intersects(x.items,y.items)) { counts.sharedAtom++; continue }
      counts.disjoint++
      const a = v.next.get(x.id), b = v.next.get(y.id)
      const allAtoms = join(join(base,x.items),y.items)
      const together = profile(allAtoms)
      const extra = minus(minus(together,before),join(x.gain,y.gain))
      const overlap = meet(x.gain,y.gain)
      const classify = (first,second,next) => {
        const q = records.get(next).tests.get(second.id)
        assert.ok(q)
        assert.deepEqual(q.gain,join(minus(second.gain,overlap),extra))
        const why = !q.gain.size ? 'spent' : !q.suff ? 'below' :
                    q.part ? 'part' : q.rival ? 'rival' : 'kept'
        if (!overlap.size) assert.ok(q.suff)
        assert.equal(next.next.has(second.id),why==='kept')
        directions[why]++
        if (q.protected) counts.protectedOrders++
        const rival=records.get(next).tests.get(q.part ?? q.rival)
        const w = {base:sorted(base),first:first.id,second:second.id,
          firstGain:sorted(first.gain),secondGain:sorted(second.gain),cost:q.cost,
          overlap:sorted(overlap),extra:sorted(extra),remaining:sorted(q.gain),
          why,competitor:q.part ?? q.rival,competitorCost:rival?.cost,
          competitorGain:rival && sorted(rival.gain),protected:q.protected}
        if (why!=='kept') {
          example(why,w)
          if (!overlap.size) example('noOverlap-'+why,w)
          if (!overlap.size && !extra.size) example('zero-'+why,w)
        }
        return w
      }
      const xy = classify(x,y,a), yx = classify(y,x,b)
      const square = xy.why==='kept' && yx.why==='kept'
      if (xy.protected && yx.protected) counts.protectedSquares++
      const union = key(allAtoms)
      const type = square ? 'squares' :
        future(a).has(union) && future(b).has(union) ? 'repacked' :
        intersects(future(a),future(b)) ? 'larger' :
        intersects(a.tip,b.tip) ? 'testsOnly' : 'separate'
      if (square) {
        assert.equal(a.next.get(y.id),b.next.get(x.id))
        assert.equal(a.next.get(y.id).id,union)
      } else example(type,xy.why==='kept'?yx:xy)
      counts[type]++
      if (!overlap.size) {
        counts.independentGains++
        if (!square) counts.independentFailed++
        if (!extra.size) {
          counts.zeroInteraction++
          if (!square) counts.zeroFailed++
        }
      }
    }
  }
  assert.equal(counts.pairs,r.pairs)
  assert.equal(counts.squares,r.squares)
  assert.equal(sum(Object.values(directions)),2*counts.disjoint)
  assert.equal(counts.disjoint,sum(['squares','repacked','larger','testsOnly','separate'].map(k=>counts[k])))
  assert.ok(counts.separate<=r.unjoinable)
  return {counts,directions,examples}
}

const rows = Object.fromEntries(Object.entries(runs).map(([k,v]) => [k,audit(v)]))
const total = (group) => Object.fromEntries(Object.keys(Object.values(rows)[0][group]).map(k=>
  [k,sum(Object.values(rows).map(row=>row[group][k]))]))
const counts=total('counts'), directions=total('directions')
// Pin the report, including both failures with completely additive tests.
assert.equal(Object.keys(rows).length,20)
assert.deepEqual(counts,{pairs:38834,sharedAtom:32,disjoint:38802,squares:34797,
  repacked:2,larger:14,testsOnly:3921,separate:68,independentGains:36916,
  independentFailed:2885,zeroInteraction:33543,zeroFailed:1565,
  protectedOrders:71380,protectedSquares:33256})
assert.deepEqual(directions,{kept:73119,spent:452,below:350,part:20,rival:3663})
const rival = rows.ordinary.examples['zero-rival']
assert.deepEqual([rival.base,rival.first,rival.second,rival.competitor,rival.competitorGain],
  [['E'],'D1','F4','F2',['F2','F4','F8']])
const part = rows['cost-8-scale-3'].examples['zero-part']
assert.deepEqual([part.base,part.first,part.second,part.competitor,part.competitorGain],
  [['E'],'F2','F3+G(1)','G(1)',['G(1)','motion']])
if (process.argv.includes('--json')) console.log(JSON.stringify({counts,directions,rows},null,2))
else console.log('Checked disjoint forks in',Object.keys(rows).length,'runs.',counts,directions)
