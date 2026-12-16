// Independent KTm experiment. Globals 0 and 1 are ordinary heads E and R.
// Locals use de Bruijn indices. Other strings stand for named variables.
// Only the specified finite DAGs are exhausted. The final peak is sampled.
import assert from 'node:assert/strict'

const app=(f,x)=>['app',f,x], lam=(A,b)=>['lam',A,b], pi=(A,b)=>['pi',A,b]
const pair=(A,x,y)=>['pair',A,x,y], fst=p=>['fst',p], snd=p=>['snd',p]
const E=(p,m,z)=>app(app(app('E',p),m),z), R=(r,u)=>app(app('R',r),u)
const key=JSON.stringify, same=(x,y)=>key(x)===key(y)
const is=(t,op)=>Array.isArray(t)&&t[0]===op
function map(t,f,depth=0) {
  if(!Array.isArray(t)) return f(t,depth)
  const [op,...xs]=t
  const binding=['pi','sigma','lam'].includes(op)
  return [op,...xs.map((x,i)=>map(x,f,depth+Number(binding&&i===1)))]
}
const shift=(t,n)=>map(t,(x,h)=>Number.isInteger(x)&&x>=h?x+n:x)
const beta=(b,y)=>map(b,(x,h)=>x===h?shift(y,h):Number.isInteger(x)&&x>h?x-1:x)
const assign=(t,env)=>map(t,(x,h)=>Object.hasOwn(env,x)?shift(env[x],h):x)
const motive=A=>lam('U',shift(A,1))
const d=(A,r,y)=>app(E(motive(pi(A,'U')),lam(A,'*'),r),y)
const C=(A,r,x,y)=>E(motive(A),x,d(A,r,y))
const pull=t=>is(t,'app')&&is(t[1],'app')&&is(t[1][1],'app')&&t[1][1][1]==='E'
  ?[t[1][1][2],t[1][2],t[2]]:null

function root(t,mode) {
  if(!Array.isArray(t)) return []
  const [op,f,a]=t
  if(op==='fst'&&is(f,'pair')) return [f[2]]
  if(op==='snd'&&is(f,'pair')) return [f[3]]
  if(op!=='app') return []
  if(is(f,'lam')) return [beta(f[2],a)]
  if(pull(t)&&a==='*') return [f[2]]
  if(mode==='old'||!is(f,'app')||f[1]!=='R') return []
  const r=f[2], out=r==='*'?[a]:[]
  const outer=pull(a)
  if(outer&&is(outer[2],'app')) {
    const [,x,arg]=outer, inner=pull(arg[1])
    if(inner&&is(inner[1],'lam')) {
      const A=inner[1][1], y=arg[2], q=inner[2]
      if(mode==='loose-index'?same(a,C(A,q,x,y)):
         mode==='loose-body'?same(outer[0],motive(A))&&same(arg[1],E(motive(pi(A,'U')),inner[1],r)):
         same(a,C(A,r,x,y))) out.push(x)
    }
  }
  return out
}
function steps(t,mode='exact') {
  const out=root(t,mode)
  if(Array.isArray(t)) for(let i=1;i<t.length;i++) for(const u of steps(t[i],mode)) {
    const copy=t.slice()
    copy[i]=u
    out.push(copy)
  }
  return out
}

// Every explored edge in these examples leads to the same terminal term.
function finite() {
  const seen=new Map(), active=new Set()
  let edges=0, old=0, asymmetric=0, substitutions=0, samples=0
  function visit(t) {
    const k=key(t)
    if(seen.has(k)) return seen.get(k)
    assert(!active.has(k),'cycle in a finite test')
    active.add(k)
    const next=steps(t)
    if(!k.includes('"R"')) {
      assert.deepEqual(next,steps(t,'old'))
      old++
    }
    edges+=next.length
    const result=next.length?visit(next[0]):t
    for(const child of next.slice(1)) assert.deepEqual(visit(child),result)
    active.delete(k)
    seen.set(k,result)
    return result
  }
  const P=app('P','*'), id=x=>app(lam('U',0),x)
  const carriers=[P,id(P),fst(pair('V',P,'U')),R('j',C('V','j',P,'U'))]
  const indices=['*','z',id('z'),E(motive('U'),'*','*'),snd(pair('T','i','z')),
    R('j',C('U','j','z','w')),R('*',id('*'))]
  for(const A of carriers) for(const z of indices) {
    const t=R(z,C(A,z,'x','y'))
    assert.deepEqual(visit(t),'x')
    assert.deepEqual(visit(C(A,z,'x','y')),visit(z)==='*'?'x':C(visit(A),visit(z),'x','y'))
    for(const u of steps(t)) if(u!=='x'&&root(u,'exact').length===0) {
      assert.equal(visit(u),'x')
      asymmetric++
    }
    for(const env of [{z:'*',j:'z',x:id('x'),y:'x'},{P:lam('U','U'),x:0,z:1}]) {
      const under=lam('U',t)
      const image=assign(under,env)
      for(const u of steps(under)) {
        const v=assign(u,env)
        assert(steps(image).some(k=>same(k,v)))
        substitutions++
      }
      assert.deepEqual(visit(image),visit(assign(lam('U','x'),env)))
    }
    samples++
  }
  // Mixed copies do not meet the literal rule, even under binders.
  for(const A of ['U',pi(0,'U'),1]) {
    assert.deepEqual(root(R(0,C(A,0,'x','y')),'exact'),['x'])
    for(const i of [0,1,2]) {
      const B=pi(A,'U'), [outer,inner,ann]=[0,1,2].map(j=>i===j?B:A)
      const u=E(motive(outer),'x',app(E(motive(pi(inner,'U')),lam(ann,'*'),0),'y'))
      assert.deepEqual(root(R(0,u),'exact'),[])
    }
  }
  assert(asymmetric>0&&old>0)
  return {samples,states:seen.size,edges,old,asymmetric,substitutions}
}

function controls() {
  const t=R('*',C('U','j','x','y'))
  assert.deepEqual(root(t,'exact'),[t[2]])
  assert.deepEqual(root(t,'loose-index'),[t[2],'x'])
  for(const u of [t[2],'x']) assert.deepEqual(steps(u,'loose-index'),[])
  // Merely demanding a lambda at the inner method loses its constant body.
  const arg=app(E(motive(pi('U','U')),lam('U',0),'*'),'y')
  const bad=R('*',E(motive('U'),'x',arg))
  assert.deepEqual(root(bad,'exact'),[bad[2]])
  assert.deepEqual(root(bad,'loose-body'),[bad[2],'x'])
  const stuck=E(motive('U'),'x','y')
  assert(steps(bad[2]).some(u=>steps(u).some(v=>same(v,stuck))))
  assert.deepEqual(steps(stuck,'loose-body'),[])
  return 2
}

// The unbounded proof for the exact system is Wall1.ProjectKlop.
// Here we check actual edges, including the reductions under each binder.
function rawPeak() {
  const D=(p,q)=>R(p,C('U',q,'U','*')), self=app(0,0)
  const L=x=>lam('U',D(shift(x,1),self)), F=x=>app(L(x),L(x))
  const T=lam('U',F(self)), X=app(T,T)
  const path=[X,F(X),D(X,F(X)),D(F(X),F(X)),'U']
  function check(xs) {
    for(let i=1;i<xs.length;i++) assert(steps(xs[i-1]).some(u=>same(u,xs[i])))
  }
  check(path)
  check(path.map(x=>app(L(x),L(X))))
  check(path.map(x=>app(L('U'),L(x))))
  assert.deepEqual(steps('U'),[])
  let tower=F('U')
  const depth=24
  for(let n=0;n<depth;n++) {
    const next=D('U',tower)
    assert.deepEqual(steps(tower),[next])
    tower=next
  }
  return {left:3,right:8,towerPrefix:depth}
}

export function checkProject() {
  return {...finite(),negativeControls:controls(),rawPeak:rawPeak()}
}

// Shared raw syntax and reduction for the mixed-context experiments.
export {app, lam, pi, pair, fst, snd, E, R, C, assign, steps, key}
