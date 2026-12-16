// Finite independent check of the motive alphabet, receipt decoder and
// grant queries. Stock beta reduces lambdas and leaves E opaque. Numerical
// variables are bound indices. Free P, Q, A and m are named atoms.
import assert from 'node:assert/strict'

const key=JSON.stringify
const lam=b=>['lam','U',b], app=(f,x)=>['app',f,x]
const call=(p,m)=>app(app(app('E',p),m),'*')
const spell={b:'P',m:lam(app('P',0)),h:lam(app('P','*'))}
const eta=lam(app('Q',0)), constant=lam('A')
function walk(t,f,depth=0) {
  if (!Array.isArray(t)) return f(t,depth)
  const [op,a,b]=t
  return [op,walk(a,f,depth),walk(b,f,depth+Number(op==='lam'))]
}
const replace=(t,p)=>walk(t,x=>x==='P'?p:x)
function cut(t,u) {
  return walk(t,(x,d)=>{
    if (typeof x!=='number' || x<d) return x
    if (x>d) return x-1
    return walk(u,(j,i)=>typeof j==='number' && j>=i?j+d:j)
  })
}
function normal(t) {
  if (!Array.isArray(t)) return t
  const [op,a,b]=t, f=normal(a), x=normal(b)
  return op==='app' && f[0]==='lam'?normal(cut(f[2],x)):[op,f,x]
}

// A packet stores both motive and method. The rebuilt type is still
// an application. The endpoints alone give no authentication authority.
function peel(t) {
  const packets=[]
  while (t[0]==='app' && t[2]==='*' && t[1][0]==='app' &&
         t[1][1][0]==='app' && t[1][1][1]==='E') {
    packets.push([t[1][1][2],t[1][2]])
    t=t[1][2]
  }
  return packets
}
function decode(source,target) {
  const first=peel(source), count=first.length-peel(target).length
  if (count<0 || key(count?first[count-1][1]:source)!==key(target)) return null
  return first.slice(0,count)
}
function* words(letters,n,prefix='') {
  if (!n) yield prefix
  else for (const c of letters) yield* words(letters,n-1,prefix+c)
}

// Letters are listed from the method outwards, in reverse replay order.
function checkWords(letters) {
  const rows=[], levels=[], prefixes=Array(7).fill(0)
  let cuts=0, trials=0, packets=0
  for (let n=0;n<=6;n++) {
    const level=[]
    const retained=Array.from({length:n+1},()=>new Set())
    for (const w of words(letters,n)) {
      const classes={}
      for (const [mode,p] of [['open','P'],['eta',eta],['constant',constant]]) {
        for (const pending of [false,true]) {
          const method=pending?call(spell[letters[0]],'m'):'m'
          let input=method
          const original=[], endpoints=[method]
          for (const c of w) {
            original.unshift([spell[c],input])
            input=call(spell[c],input)
            endpoints.unshift(input)
          }
          const raw=original.map(([a,b])=>[replace(a,p),replace(b,p)])
          const clean=raw.map(([a,b])=>[normal(a),normal(b)])
          const ends=endpoints.map(t=>normal(replace(t,p)))
          assert.equal(peel(ends[0]).length,n+Number(pending))
          assert.deepEqual(decode(ends[0],ends[n]),clean)
          assert.equal(decode(ends[0],'other'),null)
          for (let i=0;i<n;i++) {
            const [a,b]=clean[i]
            assert.deepEqual(call(a,b),ends[i])
            assert.deepEqual(b,ends[i+1])
            assert.deepEqual(normal(app(a,'*')),normal(app(p,'*')))
          }
          // Check every split, including both empty pieces. Even with a
          // pending redex in the final method, decoding must stop there.
          for (let i=0;i<=n;i++) {
            const front=decode(ends[0],ends[i]), back=decode(ends[i],ends[n])
            assert.equal(front.length,i)
            assert.deepEqual(front.concat(back),clean)
            cuts++
          }
          const kept=mode==='open'?n:w.match(/^b*/)[0].length
          for (let j=0;j<n;j++) {
            const i=n-1-j
            assert.equal(key(raw[i])===key(clean[i]),j<kept)
          }
          trials++
          packets+=n
          if (!pending) {
            if (mode==='constant') {
              prefixes[kept]++
              // A literal outer packet carries its nested method.
              // A prefix recording *only motives* can lose that suffix.
              classes.outer=key(raw.slice(0,1))
              for (let i=0;i<=n;i++) retained[i].add(key(raw.slice(0,i).map(row=>row[0])))
            }
            classes[mode]=key(ends[0])
            classes[mode+'Literal']=key(replace(input,p))
          }
        }
      }
      const row={w,n,etaWord:w.replaceAll('b','m'),...classes}
      level.push(row)
      rows.push(row)
    }
    const count=k=>new Set(level.map(r=>r[k])).size
    const counts=[level.length,count('open'),count('constantLiteral'),count('eta'),count('constant')]
    const size=letters.length**n
    assert.deepEqual(counts,[size,size,size,2**n,1])
    assert.equal(count('outer'),size)
    retained.forEach((set,i)=>assert.equal(set.size,letters.length**i))
    levels.push(counts)
  }
  let pairs=0, equalAfterEta=0, equalAfterConstant=0
  for (const a of rows) for (const b of rows) {
    assert.equal(a.open===b.open,a.w===b.w)
    assert.equal(a.etaLiteral===b.etaLiteral,a.w===b.w)
    assert.equal(a.constantLiteral===b.constantLiteral,a.w===b.w)
    assert.equal(a.outer===b.outer,a.w===b.w)
    assert.equal(a.eta===b.eta,a.etaWord===b.etaWord)
    assert.equal(a.constant===b.constant,a.n===b.n)
    equalAfterEta+=Number(a.eta===b.eta)
    equalAfterConstant+=Number(a.constant===b.constant)
    pairs++
  }
  return {words:rows.length,levels,prefixes,trials,packets,cuts,pairs,equalAfterEta,equalAfterConstant}
}

function grants() {
  // Universe, Unit formation, introduction, elimination, Functions, Sums.
  const imports=[0,1,2,7,1,1], gate=(cost,w)=>(cost&w)===cost
  const worlds=Array.from({length:64},(_,i)=>i)
    .filter(w=>imports.every((d,i)=>!(w&(1<<i)) || gate(d,w)))
  assert.equal(worlds.length,17)
  const omit=imports.map((_,i)=>worlds.filter(w=>!(w&(1<<i))).reduce((a,b)=>a|b,0))
  const baselines=[]
  let pairs=0
  for (const b of worlds) {
    const future=worlds.filter(w=>gate(b,w)), probes=omit.filter(w=>gate(b,w))
    const necessary=new Set()
    for (const x of worlds) for (const y of worlds) {
      const different=w=>gate(x,w)!==gate(y,w)
      const separating=future.filter(different)
      assert.equal(separating.length===0,(x|b)===(y|b))
      assert.equal(probes.some(different),separating.length!==0)
      if (separating.length===1) necessary.add(separating[0])
      pairs++
    }
    assert.deepEqual(necessary,new Set(probes))
    if ([0,1,15,31,63].includes(b)) baselines.push([b,future.length,probes.length])
  }
  assert.deepEqual(baselines,[[0,17,6],[1,16,5],[15,4,2],[31,2,1],[63,1,0]])
  return {worlds:worlds.length,pairs,baselines}
}

export function checkSpecialize() {
  const direct=checkWords('bmh'), wrapped=checkWords('mh')
  assert.deepEqual(direct.prefixes,[729,243,81,27,9,3,1])
  assert.deepEqual(wrapped.prefixes,[127,0,0,0,0,0,0])
  assert.deepEqual([direct.pairs,direct.equalAfterEta,direct.equalAfterConstant],[1194649,19531,597871])
  assert.deepEqual([wrapped.pairs,wrapped.equalAfterEta,wrapped.equalAfterConstant],[16129,127,5461])
  return {direct,wrapped,grants:grants()}
}
