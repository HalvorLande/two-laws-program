// A finite check of ConsumerSyntax and ConsumerReplay on raw open terms.
// Numeric atoms are de Bruijn indices. No type filter, eta or global unfolding.
import assert from 'node:assert/strict'

const app=(f,x)=>['app',f,x], lam=b=>['lam','U',b]
const section=(p,m)=>app(app('E',p),m), use=(p,m,x)=>app(section(p,m),x)
const call=t=>t[0]==='app' && t[1][0]==='app' && t[1][1][0]==='app' && t[1][1][1]==='E'
const under=(op,i)=>i===2 && (op==='lam' || op==='pi' || op==='sum')

// Access masks. Bit 1 permits direct calls, bit 2 permits lambda motives.
// Only a saturated occurrence can consume the otherwise forbidden global E.
const permit=p=>p[0]==='lam'?3:1
function access(t) {
  if (!Array.isArray(t)) return t==='E'?0:3
  if (call(t)) {
    const p=t[1][1][2]
    return permit(p) & access(p) & access(t[1][2]) & access(t[2])
  }
  let a=3
  for (let i=1;i<t.length;i++) a&=access(t[i])
  return a
}

function walk(t,f,d=0) {
  if (typeof t==='number') return t<d?t:f(t-d,d)
  if (!Array.isArray(t)) return t
  return t.map((u,i)=>i?walk(u,f,d+Number(under(t[0],i))):u)
}
const shift=(t,n)=>n?walk(t,(j,d)=>j+d+n):t
const sub=(t,image)=>walk(t,(j,d)=>shift(image(j),d))
const expand=f=>lam(app(shift(f,1),0))
const compiled=(p,m,x)=>use(expand(p),m,x)

// Enumerate every one-step derivation, including reductions in annotations.
// Ignoring 'compute' gives stock reduction. There is no normalization loop.
function* steps(t) {
  if (!Array.isArray(t)) return
  const [op,a,b]=t
  if (op==='app' && a[0]==='lam') yield ['beta',sub(a[2],j=>j?j-1:b)]
  if ((op==='fst' || op==='snd') && a[0]==='pair') yield [op,a[op==='fst'?2:3]]
  if (call(t) && b==='*') yield ['compute',a[2]]
  for (let i=1;i<t.length;i++) for (const [rule,v] of steps(t[i])) {
    const next=t.slice()
    next[i]=v
    yield [rule,next]
  }
}

// All scoped trees over five constants and three free slots through size 6.
// Count each node once, treating saturated E as a ternary node. Its ordinary
// application spelling first has size 7, so these levels have no duplicates.
function* trees(n,d=3) {
  if (n===1) {
    yield* ['E','K','sort','U','*']
    for (let i=0;i<d;i++) yield i
    return
  }
  for (const a of trees(n-1,d)) for (const op of ['fst','snd']) yield [op,a]
  for (let i=1;i<n-1;i++) for (const a of trees(i,d)) {
    const rest=n-1-i
    for (const b of trees(rest,d)) yield app(a,b)
    for (const b of trees(rest,d+1)) for (const op of ['lam','pi','sum']) yield [op,a,b]
    for (let j=1;j<rest;j++) for (const b of trees(j,d)) for (const c of trees(rest-j,d)) {
      yield ['pair',a,b,c]
      yield use(a,b,c)
    }
  }
}

const p=2, m=1, x=0, s=section(p,m), direct=use(p,m,x), wrapped=compiled(p,m,x)
const frozen=t=>app('K',t)
function exhaustive() {
  const terms={blocked:0,directOnly:0,both:0}, reductions={beta:0,fst:0,snd:0,compute:0}
  let substitutions=0
  const images=[[wrapped,x,expand(p)],[direct,'*',m]].map(xs=>({
    image:i=>xs[i], mask:xs.reduce((a,t)=>a & access(t),3)
  }))
  for (let n=1;n<=6;n++) for (const t of trees(n)) {
    const a=access(t)
    terms[a===0?'blocked':a===1?'directOnly':'both']++
    if (!a) continue
    for (const [rule,u] of steps(t)) {
      assert.equal(a & access(u),a)
      reductions[rule]++
    }
    for (const {image,mask} of images) {
      const allowed=a & mask
      assert.equal(access(sub(t,image)) & allowed,allowed)
      substitutions++
    }
  }
  return {terms,reductions,substitutions}
}

function exact() {
  // Both frozen targets are normal even in the strengthened theory.
  for (const t of [s,direct,wrapped,expand(s)]) {
    assert.deepEqual([...steps(t)],[])
    assert.deepEqual([...steps(frozen(t))],[])
  }
  assert.deepEqual([s,direct,wrapped,expand(s)].map(t=>access(frozen(t))),[0,1,3,1])
  assert.notDeepEqual(frozen(direct),frozen(wrapped))
  assert.notDeepEqual(frozen(s),frozen(expand(s)))
  assert.deepEqual([...steps(app(expand(s),x))],[['beta',direct]])
  assert.deepEqual([...steps(use(p,m,'*'))],[['compute',m]])
  assert.deepEqual([...steps(compiled(p,m,'*'))],[['compute',m]])

  // Checking a variable in isolation misses unsafe images. Checking just
  // a reduct misses an unsafe premise even when the redex erases it.
  const reader=frozen(0), concealed=sub(reader,()=>s)
  assert.equal(access(reader),3)
  assert.deepEqual(concealed,frozen(s))
  assert.equal(access(concealed),0)
  const alias=app(app(x,p),m)
  assert.equal(access(alias),3)
  assert.deepEqual(sub(alias,i=>i===x?'E':i),s)
  assert.equal(access(s),0)
  const erased=app(lam('*'),s)
  assert.equal(access(erased),0)
  assert.deepEqual([...steps(erased)],[['beta','*']])
  const pair=['pair','U',s,direct]
  for (const [op,t] of [['fst',s],['snd',direct]]) {
    assert.equal(access([op,pair]),0)
    assert.deepEqual([...steps([op,pair])],[[op,t]])
  }

  // The whole request moves along P ↦ λt.P(t). An explicit lambda
  // absorbs the wrapper by beta, even when its body has another binder.
  assert.deepEqual(sub(frozen(direct),i=>i===p?expand(p):i),frozen(wrapped))
  const wrappedSection=section(expand(p),m)
  const menu=[p,m,x,'*','K','E',s,wrappedSection,direct,wrapped,expand(p),lam(lam(app(4,1))),
              ['fst',pair],app(lam(0),x)]
  let triples=0, absorbed=0, newlySaturated=0
  for (const a of menu) for (const b of menu) for (const c of menu) {
    const args=[c,b,a], invoke=t=>sub(t,i=>args[i])
    const raw=use(a,b,c), compiledCall=compiled(a,b,c)
    assert.deepEqual(invoke(direct),raw)
    assert.deepEqual(invoke(wrapped),compiledCall)
    const available=access(a) & access(b) & access(c)
    assert.equal(access(raw),available & permit(a))
    // A previously partial section becomes saturated inside the wrapper.
    // These are raw tests. Such a section need not have the motive type.
    const after=a===s?1:a===wrappedSection?3:access(a)
    assert.equal(access(compiledCall),after & access(b) & access(c))
    if (access(compiledCall)!==available) newlySaturated++
    assert.equal(access(expand(section(a,b))),access(a) & access(b) & permit(a))
    assert.equal(access(frozen(section(a,b))),0)
    // The first redex under the extra wrapper is its applied lambda.
    assert.deepEqual([...steps(expand(expand(a)))][0],['beta',expand(a)])
    if (a[0]==='lam') {
      assert.deepEqual([...steps(compiledCall)].find(([rule])=>rule==='beta'),['beta',raw])
      absorbed++
    }
    triples++
  }
  return {triples,absorbed,newlySaturated}
}

// Homogeneous Unit terms with a base variable x and a fiber variable y.
// Strings encode prefix trees. Constructor beta discards a point argument.
function symmetry() {
  const levels=[['*','x','y']]
  for(let n=1;n<=4;n++){
    const row=[]
    for(let k=0;k<n;k++) for(const a of levels[k]) for(const b of levels[n-1-k]) row.push('R'+a+b)
    levels.push(row)
  }
  const terms=levels.flat(), answers=terms.slice(0,66)
  const nf=(t,x='x',y='y')=>{
    let i=0
    function read(){
      const c=t[i++]
      if(c!=='R') return c==='x'?x:c==='y'?y:'*'
      const a=read(),b=read()
      return b==='*'?a:'R'+a+b
    }
    const res=read()
    assert.equal(i,t.length)
    return res
  }
  const size=t=>t.replace(/[^xy]/g,'').length
  let pinned=0,moving=0,trials=0
  const distinct=new Set()
  for(const t of terms){
    // Evaluate constant U in the default model by disjunction.
    const truth=[0,1,2,3].map(i=>nf(t,i&2?'x':'*',i&1?'y':'*')!=='*')
    assert.notDeepEqual(truth,[false,true,true,false])
    if(nf(t,'*')!=='y')continue
    pinned++
    distinct.add(nf(t))
    const extra=t.split('x').length-1
    assert.equal(nf(t)==='y',extra===0)
    if(extra)moving++
    for(const a of answers){
      const u=nf(a),image=nf(t,'x',u)
      assert.equal(size(image),size(u)+extra)
      assert.equal(image===u,extra===0)
      if(extra)assert.notEqual(image,'y')
      trials++
    }
  }
  return {terms:terms.length,pinned,moving,distinct:distinct.size,trials}
}

export function checkConsumer() {
  const sweep=exhaustive(), controls=exact()
  assert.deepEqual(sweep,{
    terms:{blocked:168510,directOnly:69748,both:255150},
    reductions:{beta:3528,fst:3087,snd:3087,compute:7763},substitutions:649796
  })
  assert.deepEqual(controls,{triples:2744,absorbed:392,newlySaturated:200})
  const changes=symmetry()
  assert.deepEqual(changes,{terms:3873,pinned:275,moving:252,distinct:61,trials:18150})
  return {maxSize:6,...sweep,...controls,symmetry:changes}
}
