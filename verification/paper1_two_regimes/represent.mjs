// A finite comparison of two independent criteria for mixed KTm.
// One constructs certificates using only old reductions of representatives.
// The other explores all actual extended reductions from each example.
// Neither traversal assumes termination. The chosen cones are finite graphs.
import assert from 'node:assert/strict'
import {app, lam, pi, pair, fst, snd, E, R, C, assign, steps, key} from './project.mjs'

const sigma=(A,b)=>['sigma',A,b], id=t=>app(lam('A',0),t)
const node=t=>Array.isArray(t)&&t[0]==='app'&&t[1][0]==='app'&&t[1][1]==='R'
const old=t=>!key(t).includes('"R"')
const unique=ts=>[...new Map(ts.map(t=>[key(t),t])).values()]
const children=t=>node(t)?[t[1][2],t[2]]:Array.isArray(t)?t.slice(1):[]
const product=lists=>lists.reduce((rows,xs)=>rows.flatMap(row=>xs.map(x=>[...row,x])),[[]])

// Decode candidate codes from reducts of an old payload. Reconstruct
// the whole term to check both motives, the constant body and weakening.
function decode(t) {
  if(t[0]!=='app'||t[1][0]!=='app'||t[2][0]!=='app') return null
  const inner=t[2][1]
  if(inner[0]!=='app'||inner[1][0]!=='app'||inner[1][2][0]!=='lam') return null
  const A=inner[1][2][1], r=inner[2], x=t[1][2], y=t[2][2]
  return key(t)===key(C(A,r,x,y))?{r,x}:null
}

function experiment() {
  const oldCones=new Map(), reps=new Map(), graph=new Map(), certificates=new Map()
  let calls=0, noNormalForm=0, alternatives=0, compositions=0
  function oldCone(t) {
    assert(old(t))
    const k=key(t)
    if(oldCones.has(k)) return oldCones.get(k)
    const cone=new Map([[k,t]])
    for(const v of cone.values()) for(const w of steps(v,'old')) cone.set(key(w),w)
    oldCones.set(k,cone)
    return cone
  }
  // Enumerate finite witnesses from forward paths, without enumerating
  // all convertible expansions of the method, carrier or last letter.
  function erase(t) {
    const k=key(t)
    if(reps.has(k)) return reps.get(k)
    const out=[]
    if(old(t)) out.push(t)
    else if(node(t)) {
      for(const [r,u] of product(children(t).map(erase))) {
        const indices=oldCone(r)
        if(indices.has(key('*'))) out.push(u)
        for(const v of oldCone(u).values()) {
          const hit=decode(v)
          if(hit&&indices.has(key(hit.r))) out.push(hit.x)
        }
      }
    } else if(Array.isArray(t)) {
      for(const row of product(children(t).map(erase))) out.push([t[0],...row])
    }
    const choices=unique(out)
    if(choices.length>1) alternatives++
    reps.set(k,choices)
    return choices
  }
  // Each edge records one rule at one position. Cycles are followed
  // once per distinct source state.
  function cone(t) {
    const found=new Map([[key(t),t]])
    for(const [k,v] of found) {
      if(!graph.has(k)) graph.set(k,steps(v).map(w=>[key(w),w]))
      for(const [j,w] of graph.get(k)) found.set(j,w)
    }
    return found
  }
  // Saturated calls count as binary nodes. Bare or partial R does
  // not count as an old head, even when an enclosing beta discards it.
  function eachCallReachesOld(t) {
    const k=key(t)
    if(certificates.has(k)) return certificates.get(k)
    const ok=t!=='R'&&children(t).every(eachCallReachesOld)&&
      (!node(t)||[...cone(t).values()].some(old))
    assert.equal(erase(t).length>0,ok)
    certificates.set(k,ok)
    return ok
  }
  function test(t,expected) {
    calls++
    const all=cone(t), incoming=new Map()
    for(const k of all.keys()) incoming.set(k,[])
    for(const k of all.keys()) for(const [j] of graph.get(k)) incoming.get(j).push(k)
    // Our looping examples can reach a state with only self-loops.
    // The more general theorem does not need this property.
    const sinks=[...all].filter(([k,v])=>old(v)&&graph.get(k).every(([j])=>j===k))
    assert.equal(sinks.length,1)
    const [[end]]=sinks
    const joinable=new Set([end])
    for(const k of joinable) for(const j of incoming.get(k)) joinable.add(j)
    assert.equal(joinable.size,all.size)
    if([...all.keys()].every(k=>graph.get(k).length>0)) noNormalForm++
    assert(oldCone(expected).has(end))
    for(const v of all.values()) {
      assert(eachCallReachesOld(v))
      for(const a of erase(v)) assert(oldCone(a).has(end))
    }
    return end
  }

  // d' d' and d d' form a two-state cycle. Reducing under the
  // binders reaches d d, whose only step repeats it.
  const self=lam('U',app(0,0)), eta=lam('U',app(self,0))
  const loop=app(eta,eta), cycle=app(self,eta), omega=app(self,self)
  assert(steps(loop).some(t=>key(t)===key(cycle)))
  assert(steps(cycle).some(t=>key(t)===key(loop)))
  assert.deepEqual(steps(omega),[omega])
  const read=(x,r='z')=>R(r,C('A',r,x,'y'))
  const seeds=[
    [read('x'),'x'],
    [R('*',id('x')),'x'],
    [R(id('z'),C('A','z',id('x'),'y')),'x'],
    [R(R('*','z'),R('*',C('A','z','x','y'))),'x'],
    [R('j',C(R('*','A'),'j',read('x'),'w')),'x'],
    [read(0,1),0],
    [read(loop),omega]
  ]
  const contexts=[
    app(lam('A',pair('B',0,0)),'h'),                       // duplicate
    app(lam('A','k'),'h'),                                  // discard
    fst(pair('B','h','k')), snd(pair('B','k','h')),
    sigma('U',pi(app('P',0),app(app('D',1),'h'))),          // open family
    app(lam('A',lam(app('P',0),pair('B',1,0))),'h'),        // beta into a binder
    E(lam('U',app('Q','h')),'k','*'),                       // discarded motive
    R('i',C('A','i','h','y')),                              // enclosing projection
    lam('U',R(0,C(app('P',0),0,'h',0))),                    // bound index and carrier
    app(fst(pair('B',lam('A',pair('T',0,0)),'k')),'h'),     // expose a duplicating function
    lam('U',app(lam(app('P',0),app(app('Q',1),0)),'h')),    // beta below a binder
    app(lam('A',snd(pair(sigma('A',app('P',0)),0,app('w',0)))),'h')
  ]
  for(const [value,witness] of seeds) for(const context of contexts) {
    const instance=assign(context,{h:value})
    const expected=assign(erase(context)[0],{h:witness})
    const end=test(instance,expected)
    if(witness===0&&context===contexts[4])
      assert.equal(end,key(sigma('U',pi(app('P',0),app(app('D',1),2)))))
  }

  // Simultaneous assignments may identify letters, close the index,
  // introduce a new projection or insert open terms underneath binders.
  const templates=[
    read('x'),lam('U',read('x')),app(lam('A',pair('B',0,0)),read('x')),
    sigma('A',app(app('Q',0),read('x'))),lam('U',R(0,C('A',0,'x','y')))
  ]
  const maps=[
    {z:'*',x:'v',y:'v'},
    {z:R('*','i'),x:read('v','j'),y:'w'},
    {z:1,A:app('P',0),x:read(0,1),y:0}
  ]
  for(const t of templates) for(const env of maps) {
    const mixed=assign(t,env)
    const later={P:lam('U','A'),v:R('*','w'),i:'*',j:'k'}
    const composed=Object.fromEntries(Object.entries(env).map(([x,v])=>[x,assign(v,later)]))
    const twice=assign(mixed,later)
    assert.deepEqual(twice,assign(t,{...later,...composed}))
    const rows=product(Object.values(env).map(erase))
    for(const row of rows) for(const a of erase(t)) {
      const plain=Object.fromEntries(Object.keys(env).map((k,i)=>[k,row[i]]))
      test(mixed,assign(a,plain))
      test(twice,assign(assign(a,plain),{...later,v:'w'}))
      compositions++
    }
  }

  const stuck=R('z','u'), mismatch=R('z',C('A','i','v','w'))
  const negatives=['R',app('R','z'),stuck,mismatch,
    app(lam('A','k'),stuck),read('x',stuck),R('z',C('A','z','x',stuck))]
  for(const t of negatives) assert(!eachCallReachesOld(t))
  const stillOld=negatives.filter(t=>[...cone(t).values()].some(old))
  assert.equal(stillOld.length,3)
  // A bad open comparison can become admissible after identifying
  // the two indices. This is not reflection under substitution.
  assert.deepEqual(steps(mismatch),[])
  assert.equal(test(assign(mismatch,{i:'z'}),'v'),key('v'))
  assert(noNormalForm>0&&alternatives>0)
  return {seeds:seeds.length,contexts:contexts.length,calls,compositions,
    states:graph.size,edges:[...graph.values()].reduce((n,xs)=>n+xs.length,0),
    comparisons:certificates.size,alternatives,noNormalForm,
    negativeControls:negatives.length,oldDespiteFailure:stillOld.length}
}

// Independent operational comparison against a common-reduct search.
// The fresh tag must remain bound. Applying the test to a constant
// intentionally destroys the distinction, including on mismatches.
function probes() {
  const self=lam('U',app(0,0)), loop=app(self,self)
  const code=(z,x)=>R(z,C('U',z,x,'y')), stuck=R('z','v')
  const cases=['v','w',id('v'),E('M','v','*'),code('z','v'),code('*','w'),
    R(id('z'),C('U','z','v','w')),stuck,R('*',stuck),id(stuck),
    app(lam('U','v'),stuck),loop,code('z',loop),0,id(0),
    lam('U',code(0,0)),lam('U',0)]
  const template=lam(pi('U','U'),R(app(0,'left'),C('U',app(0,'right'),'*','*')))
  const tag=(a,b)=>assign(template,{left:a,right:b})
  const yes=key(lam(pi('U','U'),'*'))
  const graph=new Map(), plain=new Map()
  function cone(t,mode='exact') {
    const cache=mode==='old'?plain:graph, k=key(t)
    if(cache.has(k)) return cache.get(k)
    const all=new Map([[k,t]])
    for(const v of all.values()) for(const u of steps(v,mode)) all.set(key(u),u)
    cache.set(k,all)
    return all
  }
  const meet=(a,b)=>[...a.keys()].some(k=>b.has(k))
  let positive=0, mixed=0, forks=0
  for(const a of cases) for(const b of cases) {
    const actual=meet(cone(a),cone(b)), probe=tag(a,b)
    const result=cone(probe)
    assert.equal(result.has(yes),actual)
    assert.equal([...result.values()].some(old),actual)
    if(actual) {
      positive++
      if(!old(a)||!old(b)) mixed++
    }
    assert(cone(app(probe,lam('U','*'))).has(key('*')))
  }
  for(const t of [...cases, ...cases.map(a=>tag(a,id(a)))]) {
    for(const l of cone(t,'old').values()) for(const r of cone(t).values()) {
      assert(meet(cone(l),cone(r,'old')))
      forks++
    }
  }
  return {pairs:cases.length**2,positive,mixed,forks}
}

export function checkRepresent() { return {...experiment(),probes:probes()} }
