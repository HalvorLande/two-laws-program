// Finite fork experiment on true outer E chains, method outwards.
// Only stock beta acts. Lambdas are closures to keep binding hygienic.
// No eta or public E equation is used when comparing the stored terms.
import assert from 'node:assert/strict'

const app=(f,x)=>['app',f,x]
const call=(p,m)=>app(app(app('E',p),m),'*')
const spell={b:p=>p,m:p=>u=>app(p,u),h:p=>_=>app(p,'*')}
function head(t) {
  if (!Array.isArray(t)) return t
  const f=head(t[1])
  return typeof f==='function'?head(f(t[2])):app(f,t[2])
}
function quote(t,d=0) {
  const h=head(t)
  if (typeof h==='function') return ['lam','U',quote(h(d),d+1)]
  return Array.isArray(h)?app(quote(h[1],d),quote(h[2],d)):h
}
const key=t=>JSON.stringify(quote(t))
function words(letters,n) {
  if (!n) return ['']
  return words(letters,n-1).flatMap(w=>Array.from(letters,c=>w+c))
}

// O = opaque, M = moving lambda, C = constant. Shared uses one
// substitution P -> Q, lambda u.Q(u), or lambda _.A throughout.
// In the slot experiment each step is separately reissued and composed
// at Q(*), using lambda _.Q(*) for C. This is not a single substitution
// of one P. The point type check below includes every individual step.
function observe(source,profile,slots) {
  const families={O:'Q',M:u=>app('Q',u),C:_=>slots?app('Q','*'):'A'}
  const point=key(!slots && profile[0]==='C'?'A':app('Q','*'))
  const ids=new Map()
  return source.map(word=>{
    let chain='m'
    for (let j=0;j<word.length;j++) {
      const motive=spell[word[j]](families[profile[j]])
      assert.equal(key(app(motive,'*')),point)
      chain=call(motive,chain)
    }
    const reply=key(chain)
    if (!ids.has(reply)) ids.set(reply,ids.size)
    return ids.get(reply)
  })
}

// A menu is chosen in advance, its actual late test only after encoding.
// Enumerate all nonempty menus for up to nine tests. At larger levels
// take every singleton and the full menu.
function* menus(k) {
  const all=Array.from({length:k},(_,i)=>i)
  for (const i of all) yield [i]
  if (k<=9) {
    for (let mask=1;mask<2**k-1;mask++) {
      if ((mask&(mask-1))!==0) yield all.filter(i=>mask&(1<<i))
    }
  }
  if (k>1) yield all
}

// Same-source rows determine a relation. Independent rows give the
// Cartesian product of its two projections. Label within each first
// image and decode every test from (first image, label). Each distinct
// vector within one fibre forces a different label.
function fork(first,later) {
  const rows=new Map(), labels=[], distinct=new Set()
  for (let i=0;i<first.length;i++) {
    const x=first[i], y=later[i]
    if (!rows.has(x)) rows.set(x,new Map())
    const fibre=rows.get(x)
    if (!fibre.has(y)) fibre.set(y,fibre.size)
    labels.push(fibre.get(y))
    distinct.add(y)
  }
  let same=0, independent=0, records=0
  const decode=new Map()
  for (const [x,fibre] of rows) {
    records=Math.max(records,fibre.size)
    decode.set(x,[...fibre.keys()])
    for (const y of distinct) {
      independent++
      if (fibre.has(y)) same++
    }
  }
  for (let i=0;i<first.length;i++) {
    assert.ok(labels[i]<records)
    assert.equal(decode.get(first[i])[labels[i]],later[i])
  }
  return {same,independent,records}
}

function sweep(letters,slots) {
  const through=slots?4:6, c={O:letters.length,M:2,C:1}
  let forks=0, same=0, independent=0, determined=0, menuCases=0, decodes=0
  const last=[], allLate=[]
  for (let n=0;n<=through;n++) {
    const source=words(letters,n)
    const profiles=slots?words('OMC',n):Array.from('OMC',x=>x.repeat(n))
    const columns=profiles.map(p=>observe(source,p,slots))
    assert.equal(new Set(columns[0]).size,letters.length**n)
    for (const tests of menus(columns.length)) {
      const late=source.map((_,i)=>tests.map(t=>columns[t][i]).join(','))
      const visible=Array.from({length:n},(_,j)=>Math.max(...tests.map(t=>c[profiles[t][j]])))
      for (const [s,p] of profiles.entries()) {
        const result=fork(columns[s],late)
        let joint=1, product=1, cost=1
        for (let j=0;j<n;j++) {
          const a=c[p[j]], b=visible[j]
          joint*=Math.max(a,b)
          product*=a*b
          // The moving direct image identifies b and m, leaving h alone.
          cost*=a>=b?1:a===1?b:2
        }
        assert.deepEqual(result,{same:joint,independent:product,records:cost})
        decodes+=source.length
        if (tests.length===1) {
          forks++
          same+=result.same
          independent+=result.independent
          if (result.records===1) determined++
          if (!slots && n===through) last.push(result.records)
        } else menuCases++
        if (!slots && n===through && tests.length===profiles.length) allLate.push(result.records)
      }
    }
  }
  // Rows are late O,M,C and columns are first O,M,C.
  return {through,forks,same,independent,determined,menuCases,decodes,...(slots?{}:{last,allLate})}
}

function crossing(letters) {
  const source=words(letters,2), k=letters.length
  const [a,b,blind]=['OC','CO','CC'].map(p=>observe(source,p,true))
  const tie=(x,v,w)=>x[source.indexOf(v)]===x[source.indexOf(w)]
  assert.ok(tie(a,'mm','mh') && !tie(b,'mm','mh'))
  assert.ok(tie(b,'mm','hm') && !tie(a,'mm','hm'))
  const left=fork(a,b), right=fork(b,a)
  assert.deepEqual(left,{same:k*k,independent:k*k,records:k})
  assert.deepEqual(right,left)
  const separately=[fork(blind,a).records,fork(blind,b).records]
  const together=fork(blind,a.map((x,i)=>[x,b[i]].join(','))).records
  assert.deepEqual(separately,[k,k])
  assert.equal(together,k*k)
  return {eachDirection:left,separately,together}
}

export function checkFork() {
  const run=letters=>({shared:sweep(letters,false),slots:sweep(letters,true),crossing:crossing(letters)})
  const direct=run('bmh'), wrapped=run('mh')
  assert.deepEqual(direct.shared.last,[1,64,729,1,1,64,1,1,1])
  assert.deepEqual(wrapped.shared.last,[1,1,64,1,1,64,1,1,1])
  for (const {shared} of [direct,wrapped]) assert.deepEqual(shared.allLate,shared.last.slice(0,3))
  return {direct,wrapped}
}
