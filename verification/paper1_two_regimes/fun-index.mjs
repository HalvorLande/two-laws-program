// Independent finite syntax check. Strings are free names, numbers are
// de Bruijn locals. E retains its actual motive, including a missing wrapper.
import assert from 'node:assert/strict'

const app=(f,a)=>['app',f,a], lam=(a,b)=>['lam',a,b], pi=(a,b)=>['pi',a,b]
const E=(m,b,z)=>['E',m,b,z], use=(t,b,z)=>E(lam('U',t),b,z)
const A=app('P','*'), fork=(a,b)=>use('U',a,b), r=fork('*','*')
const d=(z,y)=>app(use(pi(A,'U'),lam(A,'*'),z),y)
const C=(z,x,y)=>use(A,x,d(z,y)), code=z=>lam(A,lam(A,C(z,1,0)))
const S=(x,y)=>app(app('S',x),y), key=JSON.stringify

function subst(t,f,depth=0) {
  if (!Array.isArray(t)) return f(t,depth)
  const [op,...xs]=t, binder=['lam','pi','sigma'].includes(op)
  return [op,...xs.map((x,i)=>subst(x,f,depth+Number(binder&&i===1)))]
}
const shift=(t,n)=>subst(t,(x,h)=>typeof x==='number'&&x>=h?x+n:x)
const beta=(b,y)=>subst(b,(x,h)=>x===h?shift(y,h):typeof x==='number'&&x>h?x-1:x)
// All images used in global substitutions are closed with respect to locals.
const put=(t,name,u)=>subst(t,x=>x===name?u:x)

function nf(t,compute) {
  if (!Array.isArray(t)) return t
  const [op,...xs]=t, args=xs.map(x=>nf(x,compute)), [a,b,c]=args
  if (op==='app'&&a[0]==='lam') return nf(beta(a[2],b),compute)
  if (op==='fst'&&a[0]==='pair') return a[2]
  if (compute&&op==='E'&&c==='*') return b
  return [op,...args]
}

// Number of contextual arguments still required. Any ordinary application
// after saturation is allowed. A negative result denotes an unavailable form.
function remaining(t,arity) {
  if (!Array.isArray(t)) return t==='S'?arity:t==='P'?1:0
  const [op,a,b,c]=t, complete=x=>remaining(x,arity)===0
  if (op==='app') {
    const need=remaining(a,arity)
    return need<0||!complete(b)?-1:Math.max(0,need-1)
  }
  if (op==='lam'||op==='pi') return complete(a)&&complete(b)?0:-1
  if (op==='E'&&a[0]==='lam'&&a[1]==='U'&&complete(a[2])&&complete(b)&&complete(c)) return 0
  return -1
}
const visible=(t,arity)=>remaining(t,arity)===0

function indices() {
  const layers=[['*','?']]
  for(let n=1;n<=4;n++){
    const level=[]
    for(let k=0;k<n;k++) for(const a of layers[k]) for(const b of layers[n-1-k])
      level.push(fork(a,b))
    layers.push(level)
  }
  const tests=['*',r,'z','j',fork('z','*'),fork('*','z'),d('z','v'),d('z','w'),app(lam('U',0),'j')]
  let live=0,pairs=0
  for(const t of layers.flat()){
    const hasHole=key(t).includes('?')
    live+=Number(hasHole)
    for(const compute of [false,true]){
      const rows=tests.map(z=>{
        const i=put(t,'?',z), n=nf(i,compute), collapse=compute&&n==='*'
        const read=['v','w'].map(x=>key(nf(d(i,x),compute)))
        const out=['v','w'].flatMap(x=>['v','w'].map(y=>key(nf(C(i,x,y),compute))))
        assert.equal(new Set(out).size,collapse?2:4)
        if(collapse) assert.deepEqual(out,['v','v','w','w'].map(x=>key(x)))
        return {base:key(nf(z,compute)),index:key(n),read,collapse}
      })
      for(const a of rows) for(const b of rows){
        const same=!hasHole||a.base===b.base
        assert.equal(a.index===b.index,same)
        for(let u=0;u<2;u++) for(let v=0;v<2;v++){
          assert.equal(a.read[u]===b.read[v],same&&(u===v||a.collapse))
          pairs++
        }
      }
    }
  }
  assert.equal(live,527)
  return {trees:layers.flat().length,live,probes:tests.length,pairs}
}

function words() {
  // word(z,[]) = z, word(z,y::ys) = d(word(z,ys),y).
  const word=(z,xs)=>xs.reduceRight((t,x)=>d(t,x),z)
  const long=[32,127,256,257]
  const tests=Array.from({length:511},(_,i)=>(i+1).toString(2).slice(1))
  tests.push(...long.map(n=>'0110'.repeat(n).slice(0,n)))
  const open=new Set(), packets=new Set(), closed=new Set()
  for(const bits of tests){
    const xs=[...bits].map(b=>b==='0'?'v':'w'), t=word('z',xs)
    assert(visible(t,2))
    open.add(key(nf(t,true)))
    for(const x of ['v','w']){
      const p=use(A,x,t)
      packets.add(key(nf(p,true)))
      const q=put(p,'z',r)
      assert.equal(key(nf(q,false)),key(use(A,x,word(r,xs))))
      closed.add(nf(q,true))
      assert.equal(nf(q,true),x)
    }
  }
  assert.equal(open.size,tests.length)
  assert.equal(packets.size,2*open.size)
  assert.equal(closed.size,2)
  return {throughEight:511,long,open:open.size,packets:packets.size,closed:closed.size}
}

function presentation() {
  const sigma=['sigma',A,A], pair=['pair',sigma,'v','w']
  const hidden=['fst',use(sigma,pair,'j')], direct=E('P','v','*')
  const leaves=['v','w',hidden,direct]
  let terms=leaves
  for(let depth=0;depth<2;depth++)
    terms=[...leaves,...terms.flatMap(a=>terms.map(b=>S(a,b)))]
  // Nested binders, an erased argument and a method under an independent j.
  const nested=lam(A,lam(A,S(1,S(0,1))))
  terms.push(nested,app(lam(A,'v'),hidden),use(A,hidden,'*'),S('v',S('v',S('v',hidden))))
  const short=[]
  for(const partial of [false,true]){
    const f=partial?app('S','v'):'S', ty=partial?pi(A,A):pi(A,pi(A,A))
    const eta=partial?lam(A,S('v',0)):lam(A,lam(A,S(1,0)))
    const wrap=h=>partial?app(use(ty,h,'j'),'w'):app(app(use(ty,h,'j'),'v'),'w')
    short.push([f,eta],[wrap(f),wrap(eta)])
  }
  const corpus=[...terms,...short.flat()], rows=[]
  assert.equal(new Set(corpus.map(t=>key(t))).size,416)
  for(const [label,z] of [['point','*'],['composite',r],['free','z'],['live',fork(r,fork('*','z'))]]){
    for(const compute of [false,true]){
      const run=t=>nf(put(t,'S',code(z)),compute)
      const falls=compute&&nf(z,true)==='*'
      assert.equal(visible(run(S('v',hidden)),0),falls)
      assert.equal(visible(run(S(hidden,'v')),0),false)
      assert.equal(visible(run(direct),0),compute)
      assert.equal(key(run(nested)),key(nf(lam(A,lam(A,C(z,1,C(z,0,1)))),compute)))
      for(const arity of [2,0]){
        let before=0,after=0
        for(const t of corpus){
          const b=visible(nf(t,compute),arity), a=visible(run(t),arity)
          assert(!b||a)
          before+=Number(b)
          after+=Number(a)
        }
        for(const [f,g] of short){
          assert.equal(visible(nf(f,compute),arity),arity===0)
          assert(visible(nf(g,compute),arity))
          assert.notEqual(key(nf(f,compute)),key(nf(g,compute)))
          assert.equal(key(run(f)),key(run(g)))
          assert(visible(run(f),arity))
        }
        assert.equal(before,(compute?157:48)-(arity===2?4:0))
        assert.equal(after,falls?314:compute?157:48)
        rows.push({label,compute,arity,before,after})
      }
    }
  }
  return {terms:corpus.length,rows}
}

export function checkFunIndex(){
  return {indices:indices(),words:words(),presentation:presentation()}
}
