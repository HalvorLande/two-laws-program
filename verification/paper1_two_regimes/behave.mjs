// Explore actual reference steps, including steps under binders and in
// arguments before beta. The separate infinite example is prefix-only.
import assert from 'node:assert/strict'
import {app,lam,pi,pair,fst,snd,E,R,C,assign,steps,key} from './project.mjs'

const id=t=>app(lam('U',0),t)
const read=(i,x,y='w')=>R(i,C('U',i,x,y))
const delayed=x=>assign(lam('U',R(0,'value')),{value:x})
const constant=x=>assign(lam('U','value'),{value:x})
const delay=delayed('v'), always=constant('v'), gate=delayed('*')
const twice=lam(pi('U','U'),lam('U',app(1,app(1,0))))
const binary=lam('U',lam('U',R(1,R(0,'v'))))
const probe=(x,y)=>assign(lam(pi(pi('U','U'),'U'),
  R(app(0,'left'),C('U',app(0,'right'),'*','*'))),{left:x,right:y})

function finite() {
  // Exhaust each forward cone, keeping cycles. Compute the backward
  // closure of the desired set *within* that cone. Membership of the
  // source tests possibility. Covering the entire cone tests recovery
  // after every finite sequence, even if infinite sequences also exist.
  const graph=new Map()
  function cone(t) {
    const nodes=new Map([[key(t),t]])
    for(const [i,v] of nodes) {
      if(!graph.has(i)) graph.set(i,steps(v).map(w=>[key(w),w]))
      for(const [j,w] of graph.get(i)) nodes.set(j,w)
    }
    return nodes
  }
  function analyze(t,goals) {
    const nodes=cone(t), reverse=new Map(), good=new Set()
    for(const i of nodes.keys()) {
      reverse.set(i,[])
      if(goals.has(i)) good.add(i)
    }
    for(const i of nodes.keys()) for(const [j] of graph.get(i)) reverse.get(j).push(i)
    for(const i of good) for(const j of reverse.get(i)) good.add(j)
    return {may:good.has(key(t)),stable:good.size===nodes.size}
  }
  const reach=(t,x)=>analyze(t,new Set([key(x)]))
  const yes={may:true,stable:true}, no={may:false,stable:false}
  const self=lam('U',app(0,0)), omega=app(self,self)
  const eta=lam('U',app(self,0)), loop=app(eta,eta), cycle=app(self,eta)
  const erased=app(constant('*'),omega)
  const indices=[
    '*',id('*'),E(lam('U','U'),'*','*'),fst(pair('T','*','z')),
    snd(pair('T','z','*')),R('*','*'),read('z','*'),
    read('z','*',R('j','w')),R(id('z'),C('U','z','*','w')),
    C('U','*','*','w'),R('*',id(read('j','*'))),
    erased,app(constant('*'),loop),read('z','*',omega),
    'z',0,id('z'),E(lam('U','U'),'*','z'),R('z','*'),
    R('*','z'),C('U','z','*','w'),R('z',C('U','j','*','w')),
    omega,loop
  ]
  const behavior=indices.map(r=>reach(r,'*'))
  const atPoint=indices.filter((_,i)=>behavior[i].stable)
  const offPoint=indices.filter((_,i)=>!behavior[i].stable)
  assert(atPoint.length>0&&offPoint.length>0)
  assert.deepEqual(reach(erased,'*'),yes)
  assert(steps(erased).some(s=>key(s)===key(erased)))
  assert(steps(loop).some(s=>key(s)===key(cycle)))
  assert(steps(cycle).some(s=>key(s)===key(loop)))

  // The application can reduce its argument, its function or both
  // before the final beta. Check each immediate choice separately.
  const under=lam('U',id(R(0,id('v'))))
  const implementations=[delay,under,id(delay),fst(pair('T',delay,'w')),
    app(lam('A',lam('U',R(0,1))),'v'),lam('U',R(0,read(0,'v')))]
  let calls=0, preBeta=0, higher=0
  for(const [i,r] of indices.entries()) {
    assert.deepEqual(reach(R(r,'v'),'v'),behavior[i])
    assert.deepEqual(reach(app(always,r),'v'),yes)
    for(const f of implementations) {
      assert.deepEqual(reach(app(f,r),'v'),behavior[i])
      calls++
    }
    for(const arg of steps(r)) {
      assert.deepEqual(reach(app(under,arg),'v'),reach(arg,'*'))
      preBeta++
    }
    for(const fn of steps(under)) {
      assert.deepEqual(reach(app(fn,r),'v'),behavior[i])
      preBeta++
    }
    // A higher-order client uses the supplied function twice. Its
    // own beta steps expose fresh delayed reads underneath a lambda.
    const nested=app(app(twice,gate),r)
    assert.deepEqual(reach(nested,'*'),behavior[i])
    assert.deepEqual(reach(app(delay,nested),'v'),behavior[i])
    higher+=2
  }

  // Two argument positions, with no assumption of distinct images.
  let pairs=0, accepted=0
  for(const [i,r] of indices.entries()) for(const [j,s] of indices.entries()) {
    const expected={may:behavior[i].may&&behavior[j].may,
      stable:behavior[i].stable&&behavior[j].stable}
    assert.deepEqual(reach(app(app(binary,r),s),'v'),expected)
    pairs++
    if(expected.stable) accepted++
  }

  // For a general payload, test recovery into its forward cone.
  // An index may match the payload's code and fire a read *before*
  // reaching the point. Replay that branch as well as the reset.
  const payloads=['v',0,id('v'),R('j','v'),omega,loop,delay,
    C('A','*','v','w'),C('A','j','v','w'),read('z','v')]
  let payloadChecks=0
  for(const r of atPoint) for(const x of [...payloads,C('A',r,'v','w')]) {
    const application=app(delayed(x),r), replies=cone(x)
    assert.deepEqual(analyze(application,replies),yes)
    assert(cone(application).has(key(x)))
    payloadChecks++
  }
  // At a free index a matching code can be read instead of returned.
  const payload=C('A','z','v','w')
  assert.deepEqual(reach(app(delayed(payload),'z'),'v'),yes)
  assert.deepEqual(reach(app(delayed(payload),'z'),payload),no)

  // Named assignments introduce external de Bruijn indices. The
  // indices must shift through the body and the dependent codomain.
  const templates=[lam('U',R(0,'v')),pi('U',app('P',app(delay,'r'))),
    lam('U',lam(app('P',0),app(delay,'r'))),app(delay,'r')]
  const substitutions=[{v:0,r:1,P:2},{v:'w',r:'z',P:'Q'},
    {v:0,r:read('j','*'),P:0},{v:read('j','x'),r:id('z'),P:'Q'}]
  const later=[{w:0,z:'*',x:1,Q:2,j:'z'},{w:'v',z:0,x:0,Q:'P',j:'*'}]
  let compositions=0, transported=0
  for(const sigma of substitutions) for(const tau of later) {
    const composite={...tau}
    for(const [n,t] of Object.entries(sigma)) composite[n]=assign(t,tau)
    for(const t of templates) {
      const image=assign(assign(t,sigma),tau)
      assert.deepEqual(image,assign(t,composite))
      compositions++
      for(const u of steps(t)) {
        const v=assign(u,composite)
        assert(steps(image).some(w=>key(v)===key(w)))
        transported++
      }
    }
  }
  assert.deepEqual(assign(templates[0],substitutions[0]),lam('U',R(0,1)))
  assert.deepEqual(assign(templates[2],substitutions[0]),
    lam('U',lam(app(3,0),app(lam('U',R(0,3)),3))))

  // The delayed function and a constant differ at a fresh argument.
  // A bound probe separates them. A supplied constant erases that
  // difference. A supplied evaluator observes exactly its argument.
  const test=probe(gate,constant('*')), result=lam(pi(pi('U','U'),'U'),'*')
  assert.deepEqual(reach(test,result),no)
  assert.deepEqual(reach(probe(gate,gate),result),yes)
  assert.deepEqual(reach(app(test,lam(pi('U','U'),'*')),'*'),yes)
  for(const [i,r] of indices.entries()) {
    const evaluator=assign(lam(pi('U','U'),app(0,'r')),{r})
    assert.deepEqual(reach(app(test,evaluator),'*'),behavior[i])
  }
  return {indices:indices.length,atPoint:atPoint.length,offPoint:offPoint.length,
    calls,preBeta,higher,pairs,accepted,payloadChecks,compositions,transported,
    evaluators:indices.length,states:graph.size,
    edges:[...graph.values()].reduce((n,xs)=>n+xs.length,0)}
}

// Use the two finite branches from Wall1.ProjectKlop. The duplicated
// index below always has its immediate read to the point. A substitution
// can nevertheless introduce a branch that permanently loses that read.
// Check a prefix of the infinite obstruction, without claiming to
// exhaust its cone or to decide general non-reachability by search.
function obstruction() {
  const D=(x,y)=>R(x,C('U',y,'U','*')), self=app(0,0)
  const L=x=>assign(lam('U',D('x',self)),{x}), F=x=>app(L(x),L(x))
  const T=lam('U',F(self)), X=app(T,T), B=F(X), e='U'
  const branch=[B,D(X,B),D(B,B),e], start=[X,...branch]
  const other=[...start.map(x=>app(L(x),L(X))),
    ...start.slice(1).map(x=>app(L(e),L(x)))]
  const input=(p,q)=>R(p,C('U',q,'*','*'))
  const prefix=[...other.map(x=>input(x,B)),...branch.slice(1).map(x=>input(F(e),x))]
  const open=read('z','*','*'), image=assign(open,{z:B})
  assert.deepEqual(steps(open),['*'])
  assert.deepEqual(prefix[0],image)
  assert(steps(image).includes('*'))
  function path(xs) {
    for(let i=1;i<xs.length;i++) assert(steps(xs[i-1]).some(x=>key(x)===key(xs[i])))
  }
  path(prefix)
  path(prefix.map(x=>app(delay,x)))
  path(prefix.map(x=>R(x,'v')))
  path([app(delay,image),app(delay,'*'),R('*','v'),'v'])
  let tower=F(e)
  const depth=24
  for(let i=0;i<depth;i++) {
    const next=D(e,tower)
    const r=input(tower,e), s=input(next,e)
    assert.deepEqual(steps(r),[s])
    assert.deepEqual(steps(R(r,'v')),[R(s,'v')])
    assert.deepEqual(steps(app(delay,r)),[R(r,'v'),app(delay,s)])
    tower=next
  }
  return {lostReadPrefix:prefix.length-1,towerPrefix:depth}
}

export function checkBehave() { return {...finite(),...obstruction()} }
