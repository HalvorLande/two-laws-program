// Uses the original selector and manifests. All goals are read AFTER
// selection. Costs, burden thresholds and declarations stay unchanged.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {explore} from './explore.mjs'
import {laboratory,dominates,sieve,table} from './model.mjs'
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
