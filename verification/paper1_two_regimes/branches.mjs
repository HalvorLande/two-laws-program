// Finite test of fixed lists of Unit calls, observed at constant Unit
// with point method. One or more slots must be z for every assignment.
// Each remaining callback independently chooses a unary body or the point.
// The richer alphabets use E. This test grants the choices and checks cost.
import assert from 'node:assert/strict'

const point='*'
const R=(a,b)=>b===point?a:[a,b]
const body={z:'z',l:R(point,'z'),r:R('z','z'),'*':point}
function at(t,x) {
  if (Array.isArray(t)) return R(at(t[0],x),at(t[1],x))
  return t==='z'?x:point
}
// Strings here are in execution order. BranchWords.write lists the
// outermost call first, so its list is the reverse of this string.
function observe(word,x='z') {
  let t=point
  for (const letter of word) t=R(t,at(body[letter],x))
  return t
}
const key=t=>Array.isArray(t)?'R'+key(t[0])+key(t[1]):t

// Optimize over the location of a single obligatory z. Construct each
// callback assignment as a witness, including padding on either side.
function plan(menu) {
  const n=Math.max(...menu.map(w=>w.length))
  let slots=Infinity, pivot
  for (let left=0;left<n;left++) {
    const right=Math.max(...menu.map(w=>{
      const j=w.lastIndexOf('z',left)
      return j<0?Infinity:w.length-1-j
    }))
    if (left+1+right<slots) {
      slots=left+1+right
      pivot=left
    }
  }
  const padded=menu.map(w=>{
    const lead=pivot-w.lastIndexOf('z',pivot)
    const row='*'.repeat(lead)+w+'*'.repeat(slots-lead-w.length)
    assert.equal(row[pivot],'z')
    assert.deepEqual(observe(row),observe(w))
    assert.equal(observe(row,point),point)
    return row
  })
  return {slots,pivot,padded}
}
const optimum=menu=>plan(menu).slots

function* rows(alphabet,n,fixed=0,prefix='') {
  if (!n) yield prefix
  else for (const s of (fixed&1)?'z':alphabet) yield* rows(alphabet,n-1,fixed>>1,prefix+s)
}
// Compile one decision tree per optional slot. All trees refer to the
// same ordered fields. Count the full expression before any sharing.
function selectors() {
  const totals={bits:[0,0,0,0,0],rows:0,codes:0,readings:0,trees:0,tests:0,leaves:0,innerCalls:0}
  const project=[(a,b)=>a,(a,b)=>b]
  function tree(values,level=0) {
    if (values.length===1) {
      totals.leaves++
      if (values[0]==='l') totals.innerCalls++
      return {term:body[values[0]]}
    }
    totals.tests++
    const mid=values.length/2
    return {level,left:tree(values.slice(0,mid),level+1),right:tree(values.slice(mid),level+1)}
  }
  function read(t,fields) {
    if ('term' in t) return t.term
    return fields[t.level](read(t.left,fields),read(t.right,fields))
  }
  function compile(menu,{slots,pivot,padded}) {
    const bits=Math.ceil(Math.log2(menu.length)), capacity=2**bits
    totals.bits[bits]++
    totals.rows+=menu.length
    totals.trees+=slots-1
    const decode=i=>Math.min(i,menu.length-1)
    const program=Array.from({length:slots},(_,j)=>j===pivot?{term:'z'}:
      tree(Array.from({length:capacity},(_,d)=>padded[decode(d)][j])))
    const distinct=new Set()
    for (const code of rows('01',bits)) {
      const fields=Array.from(code,c=>project[c])
      const i=decode(parseInt('0'+code,2))
      const chosen=program.map(t=>read(t,fields))
      assert.deepEqual(chosen,Array.from(padded[i],letter=>body[letter]))
      totals.codes++
      for (const x of ['z',body.l,body.r,point]) {
        const value=chosen.reduce((a,t)=>R(a,at(t,x)),point)
        assert.deepEqual(value,observe(menu[i],x))
        if (x==='z') distinct.add(key(value))
        totals.readings++
      }
    }
    // Each distinct fresh observation requires a different code. Even
    // the full set of codes of one fewer bit is too small.
    assert.equal(distinct.size,menu.length)
    assert.ok(distinct.size<=capacity)
    if (bits) assert.ok([...rows('01',bits-1)].length<distinct.size)
  }
  return {totals,compile}
}

function sweep(alphabet,n,allMenus=false,compile) {
  const words=[]
  for (let k=1;k<=n;k++) for (const w of rows(alphabet,k)) if (w.includes('z')) words.push(w)
  const a=alphabet.length
  let expected=0
  for (let k=1;k<=n;k++) expected+=a**k-(a-1)**k
  assert.equal(words.length,expected)

  // Independent brute force. Enumerate every nonempty subset of fixed
  // slots and every filling of the others. Compare the resulting trees.
  const bit=i=>1n<<BigInt(i)
  const ids=new Map(words.map((w,i)=>[key(observe(w)),bit(i)]))
  assert.equal(ids.size,expected)
  const levels=[[]]
  let fillings=0, layouts=0
  for (let k=1;k<=2*n-1;k++) {
    const start=fillings, level=[]
    for (let fixed=1;fixed<2**k;fixed++) {
      let covered=0n
      for (const row of rows(alphabet+'*',k,fixed)) {
        covered|=ids.get(key(observe(row)))??0n
        fillings++
      }
      level.push(covered)
      layouts++
    }
    assert.equal(fillings-start,(a+2)**k-(a+1)**k)
    levels.push(level)
  }

  function test(menu,check) {
    const want=menu.reduce((bits,w)=>bits|ids.get(key(observe(w))),0n)
    const minimum=levels.findIndex(level=>level.some(got=>(got&want)===want))
    const layout=plan(menu)
    assert.equal(minimum,layout.slots)
    if (check) check(menu,layout)
    return minimum
  }
  // Menu counts below exclude the separate all-words bounds.
  const counts=Array(2*n-1).fill(0)
  const count=menu=>counts[test(menu,compile)-1]++
  if (allMenus) {
    for (let mask=1;mask<2**words.length;mask++) count(words.filter((_,i)=>mask&(1<<i)))
  } else {
    for (let i=0;i<words.length;i++) {
      count([words[i]])
      for (let j=0;j<i;j++) count([words[i],words[j]])
    }
  }
  const menus=counts.reduce((sum,x)=>sum+x,0)
  assert.equal(menus,allMenus?2**expected-1:expected*(expected+1)/2)
  const bounds=[]
  for (let k=1;k<=n;k++) {
    const slots=test(words.filter(w=>w.length<=k))
    assert.equal(slots,a===1?k:2*k-1)
    bounds.push(slots)
  }
  return {alphabet,words:expected,layouts,fillings,menus,counts,bounds}
}

// A capital Z marks the one call that changes the family index.
// Build each achievable set by evaluating every padding of a fixed
// layout. The two sides stay separate until the constant-family test.
function opaque() {
  const marked=[]
  for (let n=1;n<=3;n++) for (const w of rows('zl',n)) {
    for (let i=0;i<n;i++) if (w[i]==='z') marked.push(w.slice(0,i)+'Z'+w.slice(i+1))
  }
  assert.equal(marked.length,17)
  const splitKey=(s,t)=>key(observe(s))+'|'+key(observe(t))
  const ids=new Map(marked.map((w,i)=>[splitKey(...w.split('Z')),1<<i]))
  assert.equal(ids.size,17)
  const layouts=[]
  for (let l=0;l<=2;l++) for (let r=0;r<=2;r++) {
    let covered=0
    for (const a of rows('*zl',l)) for (const b of rows('*zl',r)) {
      covered|=ids.get(splitKey(a,b))??0
    }
    layouts.push({slots:1+l+r,covered})
  }
  layouts.sort((a,b)=>a.slots-b.slots)
  const min=mask=>layouts.find(({covered})=>(covered&mask)===mask).slots
  const costs=new Map(), counts=[0,0,0,0,0], saved=[0,0,0,0,0]
  let fewerBits=0
  for (let mask=1;mask<2**marked.length;mask++) {
    const menu=marked.filter((_,i)=>mask&(1<<i))
    const exact=min(mask)
    assert.equal(exact,1+Math.max(...menu.map(w=>w.indexOf('Z')))+
      Math.max(...menu.map(w=>w.length-1-w.indexOf('Z'))))
    const erased=[...new Set(menu.map(w=>w.toLowerCase()))].sort()
    const id=erased.join(',')
    if (!costs.has(id)) costs.set(id,optimum(erased))
    const cheap=costs.get(id)
    assert.ok(cheap<=exact)
    saved[exact-cheap]++
    counts[exact-1]++
    if (Math.ceil(Math.log2(erased.length))<Math.ceil(Math.log2(menu.length))) fewerBits++
  }
  assert.equal(costs.size,2047)
  assert.equal(min((1<<marked.indexOf('Zz'))|(1<<marked.indexOf('zZ'))),3)
  assert.equal(optimum(['zz']),2)
  assert.deepEqual(counts,[1,12,738,15120,115200])
  assert.deepEqual(saved,[44069,77146,9856,0,0])
  assert.equal(fewerBits,51772)
  return {menus:2**marked.length-1,counts,saved,fewerBits}
}

// Enumerate raw operation bodies, including occurrences of ambient z.
// Compare projectionhood with the fresh diagonal and the packed equation.
function guards() {
  const terms=[[point,'x','y','z']]
  function read(t,u) {
    if (Array.isArray(t)) return R(read(t[0],u),read(t[1],u))
    return t==='x'||t==='y'?u:t
  }
  function nf(t) {
    return Array.isArray(t)?R(nf(t[0]),nf(t[1])):t
  }
  for (let n=1;n<=4;n++) {
    const level=[]
    for (let i=0;i<n;i++) for (const a of terms[i]) for (const b of terms[n-1-i]) level.push([a,b])
    terms.push(level)
  }
  let projections=0, impostors=0
  const bodies=terms.flat()
  for (const t of bodies) {
    const ok=['x','y'].includes(nf(t)), atZ=read(t,'z')
    assert.equal(read(t,'fresh')==='fresh',ok)
    assert.equal(R(atZ,read(t,point))==='z',ok)
    if (ok) projections++
    if (!ok&&atZ==='z') impostors++
  }
  assert.deepEqual([bodies.length,projections,impostors],[15764,46,23])
  return {bodies:bodies.length,projections,impostors}
}

export function checkBranches() {
  const {compile,totals}=selectors()
  const narrow=sweep('z',4,true), small=sweep('zl',3,true,compile)
  const binary=sweep('zl',5), ternary=sweep('zlr',3)
  assert.deepEqual(small.counts,[1,10,428,1096,512])
  assert.deepEqual(binary.counts,[1,8,49,254,1189,121,24,6,1])
  const pair=optimum(['z','zz']), same=optimum(['zz','zl']), opposite=optimum(['zl','lz'])
  assert.deepEqual([pair,same,opposite],[2,2,3])
  // The early choice * or identity at the final slot agrees with
  // projecting either whole program after both arms have been supplied.
  for (const x of [point,'z',body.l,body.r]) {
    const a=R(point,x), arms=[a,R(a,x)]
    assert.deepEqual([observe('z*',x),observe('zz',x)],arms)
    assert.equal(key(arms[0])===key(arms[1]),x===point)
  }
  assert.equal(totals.tests+totals.trees,totals.leaves)
  assert.deepEqual(totals,{bits:[11,55,495,1419,67],rows:11264,codes:14525,readings:58100,
    trees:6202,tests:39403,leaves:45605,innerCalls:17279})
  return {narrow,small,binary,ternary,pair,same,opposite,selectors:totals,opaque:opaque(),guards:guards()}
}
