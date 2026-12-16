// Finite check in the constant-Unit instance. A replacement is a public
// expression over two formals, one seed and an independent binary D.
// Ordinary beta is interpreted by closure application. E remains opaque.
import assert from 'node:assert/strict'

const branch=(h,a,b)=>[h,a,b]
const use=(body,m,z)=>['E',['lam','U',body],m,z]
const call=(f,x)=>typeof f==='function' ? f(x) : ['app',f,x]
const hidden=call(use(['pi','U','U'],['lam','U','#0'],'z'),'b')

function visible(t) {
  if(typeof t==='string')return ['U','v','w','z','m','#0'].includes(t)
  const [op,a,b,c]=t
  if(op==='D'||op==='F')return t.length===3 && visible(a) && visible(b)
  if(op==='E')return t.length===4 && a[0]==='lam' && a[1]==='U' &&
    visible(a[2]) && visible(b) && visible(c)
  return false
}

// Independently put the expression under a motive and into a later type.
// F : [U,U] Type, m : F(*,e), z : U. The whole use has type F(z,e).
function verdict(e) {
  const ok=visible(e)
  assert.equal(visible(use(branch('F','#0',e),'m','z')),ok)
  assert.equal(visible(branch('F','z',e)),ok)
  return ok
}

function trees(depth,leaves,ops) {
  if(!depth)return leaves
  const smaller=trees(depth-1,leaves,ops), out=[...leaves]
  for(const op of ops)for(const x of smaller)for(const y of smaller)
    out.push(branch(op,x,y))
  return out
}

function support(body) {
  if(body==='x')return 1
  if(body==='y')return 2
  if(body==='v')return 0
  return support(body[1]) | support(body[2])
}

function compile(body) {
  function fill(b,x,y) {
    if(b==='x')return x
    if(b==='y')return y
    if(b==='v')return b
    return branch('D',fill(b[1],x,y),fill(b[2],x,y))
  }
  return x=>y=>fill(body,x,y)
}

function run(t,env) {
  if(t==='H')return hidden
  if(typeof t==='string')return t
  const [h,x,y]=t, a=run(x,env), b=run(y,env)
  if(h==='R')return use('U',a,b)
  return call(call(env[h],a),b)
}

const basic=['v','x','y',branch('D','x','y')].map(compile)

// Bit i of the verdict mask is set if row i still sees the hidden call.
// Every occurrence of a selector receives the SAME body in one row.
function detected(t,rows) {
  let mask=0
  for(let i=0;i<rows.length;i++)if(!verdict(run(t,rows[i])))mask|=1<<i
  return mask
}

function single() {
  const bodies=trees(2,['x','y','v'],['D'])
  const terms=trees(2,['v','w','H'],['S','R'])
  const counts=[0,0,0,0], extra=[0,0,0,0]
  const masks=terms.map(t=>detected(t,basic.map(S=>({S}))))
  const generic=masks.filter(m=>!(m&8)).length
  assert.equal(generic,2+2*(2+2*2**2)**2)
  for(const b of bodies) {
    const row=support(b), env={S:compile(b)}
    counts[row]++
    let hiddenCases=0
    for(const [i,t] of terms.entries()) {
      const ok=verdict(run(t,env))
      assert.equal(ok,!(masks[i]&(1<<row)))
      if(ok && (masks[i]&8))hiddenCases++
    }
    assert.equal(hiddenCases===0,row===3)
    if(counts[row]>1)assert.equal(extra[row],hiddenCases)
    extra[row]=hiddenCases
  }
  // The pair of projections can agree on a false positive.
  const jointlyMissed=masks.filter(m=>(m&8) && !(m&6)).length
  // At height one there are 21 trees. A constant admits 15, one
  // projection 12 and both projections 10. R always tests both sides.
  assert.equal(jointlyMissed,2+10**2+12**2-generic)
  const lost=2+12**2+12*21-generic
  assert.deepEqual(extra,[2+15**2+21**2-generic,lost,lost,0])
  const templates=k=>k+(k+k**2)**2
  const atMostOne=templates(2)-templates(1)
  assert.deepEqual(counts,[templates(1),atMostOne,atMostOne,
                           templates(3)-templates(1)-2*atMostOne])
  return {bodies:bodies.length,inputs:terms.length,generic,tests:bodies.length*terms.length,
          counts,extra,jointlyMissed}
}

// One hidden occurrence at the end of each possible path. Its other
// siblings are public. With two selectors there are four input positions.
function paths(slots) {
  let layer=[{t:'H',depth:0,needed:0}]
  const all=[...layer]
  for(let d=1;d<=2*slots;d++) {
    const next=[]
    for(const {t,needed} of layer)for(let i=0;i<2*slots;i++) {
      const op=i<2?'S':'T'
      const tree=i%2===0 ? branch(op,t,'v') : branch(op,'w',t)
      next.push({t:tree,depth:d,needed:needed | (1<<i)})
    }
    layer=next
    all.push(...next)
  }
  return all
}

function panels(n) {
  const size=1<<(2*n)
  const rows=Array.from({length:size},(_,r)=>({S:basic[r&3],T:basic[r>>2]}))
  const traces=paths(n)
  for(const p of traces) {
    p.seen=detected(p.t,rows)
    for(let i=0;i<size;i++)
      assert.equal(Boolean(p.seen&(1<<i)),(p.needed&i)===p.needed)
  }
  const byDepth=Array(2*n+1).fill(0)
  let sound=0,pointwiseOnly=0,separateSelectorsOnly=0
  for(let panel=0;panel<(1<<size);panel++) {
    const miss=traces.find(p=>!(panel&p.seen))
    assert.equal(!miss,Boolean(panel & (1<<(size-1))))
    if(!miss) {sound++; continue}
    // Check each minimal depth against the least cardinality of a set
    // of positions contained in no single row of this panel.
    let minimum=2*n+1, union=0
    let complete=0
    for(let row=0;row<size;row++)if(panel&(1<<row)) {
      union|=row
      for(let i=0;i<n;i++)if(((row>>(2*i))&3)===3)complete|=1<<i
    }
    for(let subset=0;subset<size;subset++) {
      let covered=false
      for(let row=0;row<size;row++)if((panel&(1<<row)) && (row&subset)===subset) {
        covered=true
        break
      }
      if(!covered) {
        let count=0
        for(let b=subset;b;b&=b-1)count++
        minimum=Math.min(minimum,count)
      }
    }
    assert.equal(miss.depth,minimum)
    if(union===size-1)pointwiseOnly++
    if(complete===(1<<n)-1)separateSelectorsOnly++
    byDepth[miss.depth]++
  }
  assert(byDepth.every(count=>count>0))
  // In two slots the rows retaining only one complete selector split
  // into two disjoint triples. Nine rows retain neither complete pair.
  assert.equal(separateSelectorsOnly,n===1 ? 0 : (2**3-1)**2 * 2**9)
  return {rows:size,paths:traces.length,panels:1<<size,sound,pointwiseOnly,
          separateSelectorsOnly,byDepth}
}

export function checkCoverage() {
  return {single:single(),one:panels(1),two:panels(2)}
}
