import fs from 'node:fs'
import assert from 'node:assert/strict'
import {test} from 'node:test'
import {parse,generate,graph,polynomial} from './generate.mjs'
import {finiteClosure,mode,sieve,table} from './model.mjs'
import {explore} from './explore.mjs'
import {assess} from './assess.mjs'
import {replay} from './emit.mjs'

const receipt=JSON.parse(fs.readFileSync(new URL('results.json',import.meta.url)))
const acts=receipt.boundary
const canonical = xs => [...xs].sort().join('|')
const configs = Object.values(receipt.runs).map(r=>r.config)

test('unknown, altered levels and infeasible debt cannot enter open selection or halt',()=>{
  for(const input of [acts.slice(1),[{sort:0,in:0},...acts.slice(1)],
                    [...acts.slice(0,2),{...acts[2],arguments:[0]}]]) assert.throws(()=>parse(input))
  for(const agenda of [{covered:false,entries:[]},{covered:true,entries:['missing','?']}])
    assert.equal(sieve(mode(agenda),[],1).result,'pending')
  const unrelated={cost:1,items:[],gain:new Set(['u']),fills:false}
  assert.equal(sieve('debt',[unrelated],100).result,'blocked')
  assert.equal(sieve('open',[{...unrelated,gain:new Set()}],100).result,'relative-stop')
  assert.equal(sieve('open',[unrelated],1).result,'advance')
})

test('aliases, relabelings, orientation and forest subdivision',()=>{
  assert.deepEqual(polynomial([1,0,2]),polynomial([2,1,0]))
  assert.deepEqual(polynomial([3,1]),polynomial([]))
  assert.deepEqual(graph(2,[[0,1],[1,0]]),graph(1,[[0,0]]))
  assert.deepEqual(graph(4,[[1,0],[0,1],[3,2]]),graph(2,[[1,1]]))
  assert.throws(()=>graph(2,[[0,2]]))
  assert.deepEqual(table(0,[0,3,1]),[[1,0],[1,1],[1,2],[2,0]])
  assert.deepEqual(table(1,[]),[[]])
  assert.deepEqual(table(0,[]),[])
  assert.deepEqual(table(1,[1,0]),[])
})

// Independent normal form enumeration via arbitrary ordered compositions,
// then sort and discard duplicates. A rank-r component costs 1+2r.
function catalog(c) {
  const prices=new Map([['E',1]])
  function insert(id,n) { if(n<=c.budget) prices.set(id,n) }
  if(c.prefixes) { insert('D0',4); insert('D1',3) }
  function words(xs,price,stride) {
    const w=[...xs].sort((a,b)=>a-b)
    if (stride===1) {
      if (!w.length) insert('F0',1)
      else if (w[0]===0 && w.at(-1)>0) insert('T('+w+')',price)
      else if (w.length>1 && !w.at(-1)) insert('F'+w.length,price)
    } else if(w.some(Boolean)) insert('G('+w+')',price)
    for(let x=0;price+1+x*stride<=c.budget;x++)
      words([...xs,x],price+1+x*stride,stride)
  }
  if(c.data) words([],1,1)
  if(c.cells) words([],1,2)
  return prices
}

test('free grammar and all certificate schemas agree with independent counts',()=>{
  const verified=new Map(receipt.catalog.list.map(a=>[a.id,a]))
  for(const c of configs) {
    const {list}=generate(acts,c)
    assert.deepEqual(new Map(list.map(x=>[x.id,x.cost])),catalog(c))
    for(const a of list) assert.deepEqual(verified.get(a.id),a)
  }
  assert.equal(replay([...verified.values()]).payments,receipt.agda.payments)
})

// Direct arithmetic fixed point over exact widths. Grow tuples of
// nondecreasing widths with repetition, independent of the DP recurrence.
function saturate(seed, left, right, limit) {
  const s = new Set(seed)
  if(!left&&!right) return s
  for(let size=-1;size!==s.size;) {
    size=s.size
    const vs=[...s]
    function rows(i,n,sum,prod) {
      if (vs.includes(n)) {
        if (left&&sum<=limit) s.add(sum)
        if (right&&prod<=limit) s.add(prod)
      }
      if(n<limit) for(let j=i;j<vs.length;++j)
        rows(j,n+1,sum+vs[j],prod*vs[j])
    }
    rows(0,0,0,1)
  }
  return s
}
test('all 128 finite seed sets through width seven, all four prefix policies',()=>{
  for(let i=0;i<128;i++) for(let policy=0;policy<4;policy++) {
    const seed=[1,...[0,2,3,4,5,6,7].filter((_,j)=>i&(1<<j))]
    const choices=[0,1].filter(j=>policy&(1<<j))
    const p=finiteClosure(seed,choices,7)
    assert.deepEqual(new Set(p.keys()),saturate(seed,policy&1,policy&2,7))
    for(const [n,w] of p) if(!('leaf' in w)) {
      assert.equal(w.owner,w.fibers.length)
      const codes=table(w.keep,w.fibers)
      assert.equal(codes.length,n)
      assert.equal(new Set(codes.map(row=>row.join(','))).size,n)
    }
  }
})

// An independent breadth-first computation. Encode installations by
// sorted names. Prices, tests and bundles are recomputed from scratch.
function audit(c) {
  const prices=catalog(c), keys=[...prices.keys()]
  const bundles=[]
  function append(i,xs,n) {
    if(i===keys.length) {
      if(xs.length) bundles.push({xs,price:c.budget-n})
      return
    }
    append(i+1,xs,n)
    const p=prices.get(keys[i])
    if(p<=n) append(i+1,[...xs,keys[i]],n-p)
  }
  append(0,[],c.budget)
  const widths=new Map(),profiles=new Map()
  function publicTests(state) {
    if(profiles.has(state)) return profiles.get(state)
    const names=state.split('|').filter(Boolean)
    const letters=new Set(names.filter(x=>x!=='E'&&!x.startsWith('F')))
    const tableKey=canonical(names.filter(n=>/^[DF]/.test(n)))
    const sum=letters.has('D0'), product=letters.has('D1')
    if(!widths.has(tableKey)) widths.set(tableKey,saturate(
      [1,...names.filter(n=>n.startsWith('F')).map(n=>Number(n.slice(1)))],sum,product,c.width))
    const available=widths.get(tableKey)
    for(const n of available) {
      letters.add('F'+n)
      if(c.separate) for(let j=n;j>0;j--) letters.add('S'+j)
    }
    const cycles=names.filter(x=>x.startsWith('G'))
    if(c.univalence && cycles.length && Math.max(...available)>1) letters.add('motion')
    if(c.compiler && sum && product) letters.add('over')
    if(c.regroup && sum && available.has(0)) {
      const ranks=g=>g.slice(2,-1).split(',')
      const can=['0',...cycles.flatMap(ranks)]
      for(const g of keys.filter(n=>n.startsWith('G'))) {
        const rs=ranks(g)
        if(available.has(rs.length)&&rs.every(n=>can.includes(n))) letters.add(g)
      }
    }
    profiles.set(state,letters)
    return letters
  }
  const queue=new Set(['']), edges=new Map()
  for(const id of queue) {
    const basis=id.split('|').filter(Boolean)
    const before=publicTests(id)
    const passing=[]
    for(const {xs,price} of bundles) {
      if(xs.some(x=>basis.includes(x))) continue
      const next=canonical([...basis,...xs]), after=publicTests(next)
      for(const q of before) assert.ok(after.has(q))
      const delta=after.size-before.size
      const pass=id==='' ? xs.includes('E') : delta>0 && delta*c.scale>=c.denominator*price
      if(pass) passing.push({xs,price,next,after})
    }
    const prime=passing.filter(x=>!passing.some(y=>y!==x && y.xs.every(n=>x.xs.includes(n))))
    const best=prime.filter(x=>!prime.some(y=>y.price<=x.price &&
      (y.price<x.price || y.after.size>x.after.size) && [...x.after].every(q=>y.after.has(q))))
    edges.set(id,new Set(best.map(x=>x.next)))
    for(const x of best) queue.add(x.next)
  }
  return {edges,profiles}
}

test('independent breadth-first replay checks every state and eligible edge',()=>{
  for(const c of configs) {
    const {dag,histories}=explore(acts,c)
    const {edges,profiles}=audit(c)
    assert.equal(dag.size,edges.size)
    for(const [s,v] of dag) {
      assert.equal(v.profile,canonical(profiles.get(s)))
      assert.deepEqual(new Set([...v.next.values()].map(w=>w.id)),edges.get(s))
    }
    assert.equal(assess({dag,common:[]}).historyCount,histories)
  }
})

test('observational convergence, path dependence and sensitivity',()=>{
  const r=receipt.runs
  assert.equal(r.ordinary.common.includes('motion'),false)
  assert.equal(r['full-budget-5'].profiles,1)
  assert.equal(r['cost-7-scale-2'].profiles,4)
  assert.equal(r['cost-7-scale-3'].profiles,1)
  assert.equal(r['compiler-false'].assessment.firstOpenJoint,'0')
  assert.equal(r['compiler-true'].assessment.firstOpenJoint,'7')
  for(const trial of Object.values(r)) assert.deepEqual(trial.debtChoices,['E'])
})
