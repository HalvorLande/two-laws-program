// Uses the original selector and manifests. All goals are read AFTER
// selection. Costs, burden thresholds and declarations stay unchanged.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {explore} from './explore.mjs'
import {laboratory,dominates,sieve,table} from './model.mjs'
import {checkContinuation} from './continuation.mjs'
import {checkSubstitution} from './substitution.mjs'
import {checkEvaluation} from './evaluation.mjs'
import {checkOpenNormalization} from './open-normalization.mjs'
import {checkContextualReceipt} from './contextual-receipt.mjs'
import {checkDirectedEvidence} from './directed-evidence.mjs'
import {checkObservation} from './observation.mjs'
import {checkRetention} from './retention.mjs'
import {checkPositive} from './positive.mjs'
import {checkConsumer} from './consumer.mjs'
import {checkBranches} from './branches.mjs'
import {checkSpecialize} from './specialize.mjs'
import {checkFork} from './fork.mjs'
import {checkGeneric} from './generic.mjs'
import {checkTransport} from './transport.mjs'
import {checkPointReturn} from './point-return.mjs'
import {checkReflection} from './reflect.mjs'
import {checkCoverage} from './coverage.mjs'
import {checkReadout} from './readout.mjs'
import {checkFunIndex} from './fun-index.mjs'
import {checkProject} from './project.mjs'
import {checkRepresent} from './represent.mjs'
import {checkBehave} from './behave.mjs'
const receipt=JSON.parse(readFileSync(new URL('results.json',import.meta.url)))
const acts=receipt.boundary

// Independent check of the four-state group action. Keep the original
// visible reading, the hidden flip and a named integrated operation.
function* perms(xs) {
  if (!xs.length) yield []
  for (const i of xs) for (const tail of perms(xs.filter(x=>x!==i))) yield [i,...tail]
}
const four=[0,1,2,3], maps=[...perms(four)]
const q=[1,0,3,2], read=[0,0,1,1], key=g=>g.join('')
const then=(f,g)=>f.map(i=>g[i])
const inverse=f=>four.map(i=>f.indexOf(i))
const commute=(f,g)=>key(then(f,g))===key(then(g,f))
const changes=maps.filter(h=>key(then(h,read))===key(read) && commute(h,q))
const moved=(g,h)=>then(then(inverse(h),g),h)
function observations(g) {
  const ts=new Set([key(read)])
  for (const t of ts) for (const op of [q,g]) ts.add(key(then(op,t)))
  ts.delete(key(read))
  return ts
}
const all=maps.map(g=>({id:key(g),items:[g],cost:1,gain:observations(g)}))
const {eligible}=sieve('open',all,1)
const byId=new Map(all.map(o=>[o.id,o]))
const orbit=new Map()
for(const x of all) {
  const [g]=x.items
  const siblings=new Set()
  for (const h of changes) {
    const y=byId.get(key(moved(g,h)))
    assert.equal(eligible.includes(x),eligible.includes(y))
    assert.deepEqual(y.gain,new Set([...x.gain].map(t=>key(then(inverse(h),t)))))
    assert.equal(x.id===y.id,commute(g,h))
    // The same h preserves all inherited data and the new named action.
    assert.deepEqual(then(g,h),then(h,y.items[0]))
    if (eligible.includes(x)) {
      assert.deepEqual([...x.gain].sort(),['0101','0110','1001','1010','1100'])
      siblings.add(y.id)
      assert.ok(!dominates(x,y) && !dominates(y,x))
      assert.equal(x.id===y.id,key(h)===key(four))
    }
  }
  if (siblings.size) orbit.set([...siblings].sort()[0],[...siblings].sort())
}
assert.deepEqual([changes.length,eligible.length,orbit.size],[4,8,2])
for (const group of orbit.values()) assert.equal(group.length,4)
console.log('Covariant integration',JSON.stringify([...orbit.values()]))

// Read one state repeatedly, keeping the chosen command fixed. Do not
// feed the traces or the orbit labels back into the original selection.
const prefixSets = [], parityClasses = new Set(), replay = new Map()
for (const group of orbit.values()) {
  const parity = new Set(), pairs = new Set()
  for (const id of group) {
    const [g] = byId.get(id).items
    const pair = x => [read[x], read[g[x]]]
    const triple = x => [...pair(x), read[g[g[x]]]]
    assert.equal(new Set(four.map(x => key(pair(x)))).size, 4)
    for (const x of four) {
      const [u,v,w] = triple(x), e = u ^ v ^ w
      pairs.add(key([u,v]))
      parity.add(e)
      const code = key([u,v,e])
      // Checking the two generators closes the simulation for every word.
      const row = {read:u, q:key(triple(q[x])), g:key(triple(g[x]))}
      assert.equal(row.q, key([u,1-v,1-w]))
      assert.equal(row.g, key([v,w,u]))
      if (replay.has(code)) assert.deepEqual(row,replay.get(code))
      replay.set(code,row)
    }
  }
  assert.equal(parity.size,1)
  parityClasses.add([...parity][0])
  prefixSets.push(pairs)
}
assert.deepEqual(prefixSets[0],prefixSets[1])
assert.equal(parityClasses.size,2)
assert.equal(replay.size,8)
console.log('Orbit history: 32 starts, 4 shared pairs, 2 parities, 8 replay classes')

// Store a prefix before either its future suffix or the input is known.
// Compute the entire action from the original permutations on 8 x 4 starts.
// Reading now and reading after appending one g already separate the actions.
const identity = eligible.flatMap(() => four)
const appendQ = t => t.map(x => q[x])
const appendG = t => t.map((x,i) => eligible[Math.floor(i/4)].items[0][x])
const actions = new Map([[key(identity),identity]])
for (const t of actions.values()) {
  for (const next of [appendQ(t),appendG(t)]) actions.set(key(next),next)
}
const finalRow = t => key(then(t,read))
const extensions = new Map()
for (const t of actions.values()) {
  const now = finalRow(t), later = finalRow(appendG(t))
  if (!extensions.has(now)) extensions.set(now,new Set())
  extensions.get(now).add(later)
}
assert.equal(finalRow(identity),finalRow(appendQ(identity)))
assert.notEqual(finalRow(appendG(identity)),finalRow(appendG(appendQ(identity))))
assert.equal(actions.size,12)
assert.equal(extensions.size,6)
for (const options of extensions.values()) assert.equal(options.size,2)
console.log('Word actions: 6 final answers, 12 extendible prefixes, 2 per answer')
checkContinuation(eligible.map(o=>o.items[0]))
checkSubstitution(eligible.map(o=>o.items[0]))
checkEvaluation()
checkOpenNormalization()
console.log('Contextual receipt', JSON.stringify(checkContextualReceipt()))
console.log('Directed evidence', JSON.stringify(checkDirectedEvidence()))
console.log('Endpoint observation', JSON.stringify(checkObservation()))
console.log('Retention', JSON.stringify(checkRetention()))
console.log('Positive obligations', JSON.stringify(checkPositive()))
console.log('Consumer access', JSON.stringify(checkConsumer()))
console.log('Branch menus', JSON.stringify(checkBranches()))
console.log('Authenticated replay', JSON.stringify(checkSpecialize()))
console.log('Shared commitment', JSON.stringify(checkFork()))
console.log('Generic access', JSON.stringify(checkGeneric()))
console.log('Certified transport', JSON.stringify(checkTransport()))
console.log('Free return', JSON.stringify(checkPointReturn()))
console.log('Reflection', JSON.stringify(checkReflection()))
console.log('Coverage', JSON.stringify(checkCoverage()))
console.log('Readout', JSON.stringify(checkReadout()))
console.log('FunIndex', JSON.stringify(checkFunIndex()))
console.log('Project', JSON.stringify(checkProject()))
console.log('Represent', JSON.stringify(checkRepresent()))
console.log('Behave', JSON.stringify(checkBehave()))

// D0 + F2 with public nested cases. Six codes are built as two
// copies of (2 + 1). Compare the same 24 offers to this richer old basis.
const states=table(0,[2,2]), three=table(0,[2,1]), codes=table(0,[3,3])
const tests=['0011','1100','0101','1010','1001','0110']
const dispatch=([i,j],[v,h])=>tests[three.length*i+j][2*v+h]
const present=new Set(codes.map(c=>states.map(z=>dispatch(c,z)).join('')))
assert.deepEqual(present,new Set(tests))
const expanded=all.map(o=>({...o,gain:new Set([...o.gain].filter(t=>!present.has(t)))}))
assert.equal(sieve('open',expanded,1).result,'relative-stop')

const goals={
  alternative:t=>/^F\d+$/.test(t)&&t!=='F1',
  plural:t=>/^F\d+$/.test(t)&&Number(t.slice(1))>=2,
  binary:t=>t==='F2', four:t=>t==='F4', six:t=>t==='F6'
}
const empty=()=>({possible:0,forced:0,eventual:0,never:0})
const summary=Object.fromEntries(Object.keys(goals).map(k=>[k,empty()]))
let fourWithSix=0,fourWithoutSix=0,both=0
let nodes=0, histories=0n
for(const [name,row] of Object.entries(receipt.runs)){
  const lab=laboratory(acts,row.config)
  const start=lab.frontier([])
  assert.equal(start.which,'debt')
  assert.deepEqual(start.eligible.map(o=>o.id),['E'])
  const post=start.eligible[0].items
  assert.deepEqual(lab.obs([]),lab.obs(post))
  const first=lab.frontier(post)
  assert.equal(first.which,'open')
  assert.deepEqual(first.eligible.map(o=>o.id),row.firstOpen)
  const together=first.eligible.some(o=>o.gain.has('F4') && o.gain.has('F6'))
  const apart=first.eligible.some(o=>o.gain.has('F4') && !o.gain.has('F6'))
  fourWithSix+=Number(together)
  fourWithoutSix+=Number(apart)
  both+=Number(together && apart)
  const run=explore(acts,row.config)
  assert.equal(run.censusSHA256,row.censusSHA256)
  assert.equal(run.histories,row.histories)
  nodes+=run.nodes
  histories+=BigInt(run.histories)
  const report={}
  for(const [goal,criterion] of Object.entries(goals)){
    const creates=o=>[...o.gain].some(criterion)
    const possibilities=first.eligible.filter(creates)
    const forced=first.eligible.length>0 && first.eligible.every(creates)
    assert.equal(possibilities.length>0,first.prime.some(creates))
    assert.equal(first.eligible.every(creates),first.prime.every(x=>
      creates(x) || first.prime.some(y=>dominates(y,x))))
    // Count first gains over complete histories, preserving multiplicities
    // at converging nodes. Distance zero is the state immediately after E.
    const cache=new Map()
    function visits(node) {
      if(cache.has(node))return cache.get(node)
      const dist=new Map()
      if(node.profile.split('|').some(criterion)) dist.set(0,node.histories)
      else if(!node.next.size) dist.set(Infinity,1n)
      else for(const next of node.next.values()) for(const [d,n] of visits(next))
        dist.set(d+1,n+(dist.get(d+1)??0n))
      cache.set(node,dist)
      return dist
    }
    const paths=visits(run.dag.get('E'))
    assert.equal([...paths.values()].reduce((a,b)=>a+b,0n),BigInt(row.histories))
    assert.equal(paths.has(1),possibilities.length>0)
    assert.equal(paths.size===1 && paths.has(1),forced)
    assert.equal(!paths.has(Infinity),row.endpoints.every(e=>e.profile.some(criterion)))
    const s=summary[goal]
    s.possible+=Number(possibilities.length>0)
    s.forced+=Number(forced)
    s.eventual+=Number(!paths.has(Infinity))
    s.never+=Number(paths.get(Infinity)===BigInt(row.histories))
    report[goal]={first:possibilities.length,histogram:Object.fromEntries(
      [...paths].map(([d,n])=>[d,n.toString()]))}
  }
  if(process.argv.includes('--detail'))console.log(name,first.eligible.length,JSON.stringify(report))
}
console.log('Original census',nodes,histories.toString(),JSON.stringify(summary))
assert.equal(nodes,5133)
assert.equal(histories,5523888n)
assert.deepEqual(summary,{
  alternative:{possible:19,forced:10,eventual:19,never:1},
  plural:{possible:18,forced:0,eventual:18,never:2},
  binary:{possible:18,forced:0,eventual:18,never:2},
  four:{possible:13,forced:0,eventual:18,never:2},
  six:{possible:9,forced:0,eventual:18,never:2}
})
assert.deepEqual([fourWithSix,fourWithoutSix,both],[8,11,6])

// All nonnegative scales at the first open decision. A sufficient
// offer must first cross cost/gain. No rounding or sample grid.
for(const width of [6,8,12]) {
  const cfg={...receipt.runs['cost-7-scale-1'].config,width}
  const lab=laboratory(acts,cfg)
  const first=lab.frontier(lab.frontier([]).eligible[0].items)
  const above=first.candidates.filter(x=>x.gain.size>x.cost)
  assert.deepEqual(above.map(o=>[o.id,o.cost,o.gain.size]),width===6?[]:[['D0+F2',7,width]])
  if(width>=8)for(const t of ['F2','F4','F6'])assert.ok(above[0].gain.has(t))
  const cuts=[[0,1],...first.candidates.filter(o=>o.gain.size).map(o=>[o.cost,o.gain.size])]
  for(const [a,b] of cuts){
    const names=sieve('open',first.candidates,a,b).eligible.map(o=>o.id)
    if(a>=b) assert.ok(names.includes('F0'))
    else assert.deepEqual(names, a*width>=7*b?['D0+F2']:[])
  }
  const half=explore(acts,{...cfg,scale:7,denominator:8})
  console.log('Scale 7/8, width',width,'first:',half.firstOpen,'histories:',half.histories)
}

const short=laboratory(acts,receipt.runs['cost-6-scale-1'].config)
const tiny=short.frontier(short.space.list.filter(o=>['E','F0'].includes(o.id)))
assert.equal(tiny.result,'relative-stop')
assert.deepEqual([...tiny.before].sort(),['F0','F1'])
assert.equal(tiny.candidates.length,18)
