// Positive mixed equality can single out an answer which the same
// fields cannot return as a Unit term. Test equality and construction
// independently. The only contraction is R(a,*) = a.
import assert from 'node:assert/strict'

const point='*', w='w', r='r'
const R=(a,b)=>b===point?a:[a,b]
const encode=t=>Array.isArray(t)?'R'+encode(t[0])+encode(t[1]):t
function terms(atoms,n) {
  const levels=[atoms]
  for (let i=1; i<=n; i++) {
    const level=[]
    for (let j=0; j<i; j++) for (const a of levels[j]) for (const b of levels[i-1-j])
      if (b!==point) level.push(R(a,b))
    levels.push(level)
  }
  return levels.flat()
}
function fill(t,v,x=r) {
  if (t===x) return v
  if (!Array.isArray(t)) return t
  return R(fill(t[0],v,x),fill(t[1],v,x))
}

// Inspect the uninstantiated normalized sides. A disagreement at the
// first unmatched node must face a pure reference expression against r.
function extract(a,b) {
  assert.notEqual(encode(a),encode(b))
  while (Array.isArray(a) && Array.isArray(b)) {
    const i=Number(encode(a[0])===encode(b[0]))
    a=a[i]
    b=b[i]
  }
  assert.ok(a===r || b===r)
  const pure=encode(a===r?b:a)
  assert.ok(!pure.includes(r))
  return pure
}

function mixed(values) {
  const sides=terms([point,w,r],3)
  const rows=sides.map(a=>values.map(h=>encode(fill(a,h))))
  let positive=0, unique=0, alsoPoint=0
  const recovered=new Set()
  for (let i=0; i<sides.length; i++) for (let j=0; j<sides.length; j++) {
    if (i===j) continue
    const a=rows[i], b=rows[j]
    const live=values.slice(1).filter((_,k)=>a[k+1]===b[k+1])
    if (!live.length) continue
    assert.equal(live.length,1)
    const solution=extract(sides[i],sides[j])
    assert.equal(solution,encode(live[0]))
    unique++
    if (a[0]===b[0]) alsoPoint++
    else { positive++; recovered.add(solution) }
  }
  return {sides:sides.length,unique,positive,alsoPoint,recovered:recovered.size}
}

// Bottom-up numbering by binary node count. The query and field inputs
// have at most four nodes. Permit larger common outputs (five nodes)
// when searching for equations. Child inputs may occur repeatedly.
function table(trees) {
  const N=trees.length
  const names=trees.map(encode)
  const index=new Map(names.map((x,i)=>[x,i]))
  const id=t=>index.get(encode(t))
  const left=new Int16Array(N), right=new Int16Array(N)
  const join=new Int16Array(N*N).fill(-1)
  for (let i=0; i<N; i++) {
    join[i*N]=i
    if (i<2) continue
    left[i]=id(trees[i][0])
    right[i]=id(trees[i][1])
    join[left[i]*N+right[i]]=i
  }
  return {id,N,left,right,join}
}

// Search for a collision. Each side contributes two readings, one at h
// and the other at the point. Keep one negative reading per positive
// result until a second different one proves a separating equation.
// The negative reading is never larger, so it cannot overflow the table.
function search({N,join}) {
  const visited=new Uint32Array(N), work=new Int16Array(N), atPoint=new Int16Array(N)
  let stamp=0, count=0
  function add(hit,miss) {
    if (hit<0) return false
    if (miss<0) throw Error('point reading exceeds the search bound')
    if (visited[hit]===stamp) return atPoint[hit]!==miss
    visited[hit]=stamp
    atPoint[hit]=miss
    work[count++]=hit
    return false
  }
  function combine(a,b) {
    const hit=join[a*N+b]
    return hit>=0 && add(hit,join[atPoint[a]*N+atPoint[b]])
  }
  return function hasEquation(h,fields) {
    stamp++
    count=0
    add(0,0)
    add(h,0)
    for (const f of fields) if (add(f,f)) return true
    for (let i=1; i<count; i++) {
      const a=work[i]
      for (let j=0; j<=i; j++) {
        const b=work[j]
        if (combine(b,a) || j>0 && j<i && combine(a,b)) return true
      }
    }
    return false
  }
}

// Independent structural test on each desired result t. Bit 1 means it
// is constructible from the fields. Bit 2 means it is constructible with
// an essential use of h. Fields can be used whole or built from parts.
function criterion({left,right}) {
  function ways(t,h,fields) {
    let m=Number(t===0 || fields.includes(t)) | (t===h?2:0)
    if (t<2) return m
    const a=ways(left[t],h,fields), b=ways(right[t],h,fields)
    if (a && b) m|=(a&b&1) | ((a|b)&2)
    return m
  }
  return function classify(h,fields) {
    let m=ways(h,h,fields)&1
    for (const f of fields) m|=ways(f,h,fields)&2
    return m
  }
}

// In the one-field case enumerate the contexts themselves. No context
// with more R nodes than its nonpoint output can contribute.
function generated({N,left,right,join},limit) {
  const images=new Uint8Array(N*N)
  const value=new Int16Array(limit)
  for (let t=1; t<limit; t++) {
    value[1]=t
    for (let a=1; a<limit; a++) {
      if (a>1) {
        const x=value[left[a]], y=value[right[a]]
        value[a]=x<0 || y<0?-1:join[x*N+y]
      }
      if (value[a]>=0) images[t*N+value[a]]=1
    }
  }
  return (t,h)=>Boolean(images[t*N+h])
}

function families(T,limit) {
  const hasEquation=search(T), classify=criterion(T), generates=generated(T,limit)
  const cases=()=>({total:0,neither:0,directOnly:0,reverseOnly:0,both:0})
  const single=cases(), pair=cases()
  let needBoth=0, needBothDirect=0, needBothReverse=0
  function check(h,fields,stats) {
    const kind=classify(h,fields)
    assert.equal(hasEquation(h,fields),kind!==0)
    stats.total++
    if (!kind) stats.neither++
    if (kind===1) stats.directOnly++
    if (kind===2) stats.reverseOnly++
    if (kind===3) stats.both++
    return kind
  }
  for (let h=1; h<limit; h++) {
    const alone=[]
    for (let c=1; c<limit; c++) {
      const kind=check(h,[c],single)
      assert.equal(Boolean(kind&1),generates(c,h))
      assert.equal(Boolean(kind&2),generates(h,c))
      alone[c]=kind
    }
    for (let c=1; c<limit; c++) for (let d=c+1; d<limit; d++) {
      const kind=check(h,[c,d],pair)
      if (kind && !alone[c] && !alone[d]) {
        needBoth++
        if (kind&1) needBothDirect++
        if (kind&2) needBothReverse++
      }
    }
  }

  // Independently exercise all subsets of the nine small live fields.
  const subsets=cases(), small=terms([point,w],2).length
  for (let mask=0; mask<2**(small-1); mask++) {
    const fields=[]
    for (let i=1; i<small; i++) if (mask&(1<<(i-1))) fields.push(i)
    for (let h=1; h<small; h++) check(h,fields,subsets)
  }

  // L(r)=L(H) recognizes H=L(w), although there is no recipe for
  // returning H from the sole field L(H). R(w,w) cannot even test H.
  const L=a=>R(point,a)
  const H=L(w), D=R(w,w), C=R(H,D)
  const trial=(h,fields)=>classify(T.id(h),fields.map(T.id))
  assert.equal(trial(H,[L(H)]),2)
  assert.equal(trial(w,[D]),2)
  assert.equal(trial(H,[D]),0)
  // Even containing H as a subtree is insufficient if the rest of
  // the field cannot be supplied. A second field can change that.
  assert.equal(trial(H,[R(w,H)]),0)
  assert.equal(trial(H,[C]),0)
  assert.equal(trial(H,[C,D]),2)
  assert.equal(trial(C,[H,D]),1)
  for (const [h,expr,field] of [[H,L(r),L(H)],[w,R(r,r),D],[H,R(r,D),C]]) {
    assert.deepEqual(fill(expr,h),field)
    assert.notDeepEqual(fill(expr,point),field)
  }
  return {single,pair,needBoth,needBothDirect,needBothReverse,subsets}
}

// Ready is the grammar of direct replies. Every left spine begins at
// the point, and one of the calls uses exactly the variable w.
const based=t=>t===point || Array.isArray(t) && based(t[0])
const ready=t=>Array.isArray(t) && (ready(t[0]) || t[1]===w && based(t[0]))
function depth(t) {
  return Array.isArray(t)?1+depth(t[1]):0
}

// Use only the returned tree. Ties at minimum depth may arise through
// repeated calls, but the tied trees themselves must coincide.
function blind(output) {
  if (output===point) return point
  const rights=[]
  for (let p=output; Array.isArray(p); p=p[0]) rights.push(p[1])
  const shortest=Math.min(...rights.map(depth))
  const best=rights.filter(t=>depth(t)===shortest)
  assert.ok(best.length>0)
  assert.equal(new Set(best.map(encode)).size,1)
  return best[0]
}

// After finding a live input, cut out all copies to reconstruct the
// original normal pattern, even if the program varies with the input.
function cut(t,key) {
  if (encode(t)===key) return w
  if (!Array.isArray(t)) return t
  return R(cut(t[0],key),cut(t[1],key))
}
function pooled(values) {
  const patterns=values.filter(ready), pool=new Set()
  let trials=0, ties=0
  for (const pattern of patterns) for (const v of values) {
    const output=fill(pattern,v,w), key=encode(output)
    const decoded=blind(output)
    assert.equal(encode(decoded),encode(v))
    if (v!==point) {
      assert.ok(!pool.has(key))
      assert.equal(encode(cut(output,encode(decoded))),encode(pattern))
      let hits=0
      for (let t=output; Array.isArray(t); t=t[0]) if (depth(t[1])===depth(v)) hits++
      if (hits>1) ties++
    } else assert.equal(output,point)
    pool.add(key)
    trials++
  }
  assert.equal(pool.size,1+patterns.length*(values.length-1))
  return {values:values.length,ready:patterns.length,trials,distinct:pool.size,ties}
}

function controls() {
  const L=a=>R(point,a), tag=L(w)
  // Without the point base, or without a bare call, distinct inputs
  // can be made to look identical by changing the pattern.
  const unbased=R(w,w), noCall=L(tag)
  assert.ok(!based(unbased) && based(noCall) && !ready(noCall))
  assert.ok(ready(R(tag,tag)) && ready(tag))
  assert.deepEqual(fill(unbased,tag,w),fill(R(tag,tag),w,w))
  assert.deepEqual(fill(noCall,w,w),fill(tag,tag,w))

  // Add an independent scrutinee w after the call on r. At the point
  // this fails computation. At live r=L(w) it imitates a reply to w.
  const extra=R(L(r),w), other=R(L(tag),w)
  assert.deepEqual(fill(extra,point),tag)
  assert.ok(ready(other))
  assert.deepEqual(fill(extra,tag),fill(other,w,w))
  assert.equal(blind(fill(extra,tag)),w)
  const mixed=terms([point,w,r],3)
  let computes=0
  for (const t of mixed) {
    const yes=fill(t,point)===point
    assert.equal(yes,!encode(t).includes(w))
    if (yes) computes++
  }
  return {mixed:mixed.length,computes}
}

// Directed inquiries ask whether the fixed source a prunes from the
// supplied reply. A whole R may be skipped through its left child.
function prune(a,b) {
  if (a===point || a===b) return true
  if (!Array.isArray(b)) return false
  return prune(a,b[0]) || Array.isArray(a) && prune(a[0],b[0]) && prune(a[1],b[1])
}

// If a fitted template is more than the variable, skip through it
// or keep both children. The recursive test does not enumerate p.
function embed(a,v) {
  return prune(a,v) || Array.isArray(a) && embed(a[0],v) && embed(a[1],v)
}
function possible(a,v) {
  return a===point || Array.isArray(a) && possible(a[0],v) && embed(a[1],v)
}

function inquiries(values,probes) {
  const live=values.slice(1), patterns=values.filter(ready), L=a=>R(point,a)
  // One pattern, chosen before either input, realizes every possible
  // positive reading on probes with at most five R nodes. The complete
  // tree D covers all potential branch templates of height at most 4.
  let D=w, pattern=point
  for (let i=0; i<4; i++) D=R(D,D)
  for (let i=0; i<5; i++) pattern=R(pattern,D)
  pattern=R(pattern,w)
  assert.ok(ready(pattern) && live.every(p=>prune(p,D)))
  const smallest=live.map(v=>L(v))
  const largest=live.map(v=>fill(pattern,v,w))
  const bottom=smallest.map(y=>probes.map(a=>prune(a,y)))
  const top=largest.map(y=>probes.map(a=>prune(a,y)))
  const signatures=top.map(row=>row.map(Number).join(''))
  const asks=live.map(v=>probes.findIndex(t=>encode(t)===encode(L(v))))
  assert.ok(asks.every(i=>i>=0))
  let fits=0, mutual=0, oneWay=0, neither=0
  const relation=live.map(v=>live.map(u=>embed(v,u)))
  for (const [i,v] of live.entries()) {
    const outputs=live.map(p=>fill(p,v,w))
    for (const h of patterns) {
      const y=fill(h,v,w)
      assert.ok(prune(smallest[i],y) && prune(y,largest[i]))
    }
    for (const [k,a] of probes.entries()) assert.equal(top[i][k],possible(a,v))
    for (const [j,u] of live.entries()) {
      const fitsHere=relation[j][i]
      assert.equal(fitsHere,outputs.some(y=>prune(u,y)))
      assert.equal(fitsHere,top[i][asks[j]])
      if (fitsHere) fits++
      // For a guaranteed YES at u it is necessary and sufficient to
      // fit L(u). For a guaranteed NO at v the saturated reply suffices.
      const separates=bottom[j].some((yes,k)=>yes && !top[i][k])
      assert.equal(separates,!fitsHere)
      assert.equal(separates,bottom[j][asks[j]] && !top[i][asks[j]])
      assert.equal(signatures[i]===signatures[j],fitsHere && relation[i][j])
      if (i>=j) continue
      if (fitsHere && relation[i][j]) mutual++
      else if (fitsHere || relation[i][j]) oneWay++
      else neither++
    }
  }
  const tag=L(w), duplicate=R(w,w)
  assert.ok(prune(tag,L(w)) && !prune(tag,fill(pattern,tag,w)))
  assert.ok(!embed(L(duplicate),R(tag,w)) && !embed(R(tag,w),L(duplicate)))
  // A known short pattern can distinguish this pair. The same larger
  // pattern at both inputs masks it on every permitted bounded probe.
  assert.ok(!prune(L(duplicate),L(w)) && prune(L(duplicate),L(duplicate)))
  const signature=t=>signatures[live.findIndex(u=>encode(t)===encode(u))]
  assert.equal(signature(w),signature(duplicate))
  const frequencies=new Map()
  for (const key of signatures) frequencies.set(key,(frequencies.get(key)??0)+1)
  return {inputs:live.length,probes:probes.length,fits,mutual,oneWay,neither,
          classes:frequencies.size,nontrivial:[...frequencies.values()].filter(n=>n>1)}
}

// Compile finitely many positive demands L(v) ⊑ r into one target.
// Each fresh branch can be kept for its own demand and skipped for
// every earlier one. A point branch contracts without losing a hit.
function targets(values) {
  const L=t=>R(point,t)
  const size=t=>Array.isArray(t)?1+size(t[0])+size(t[1]):Number(t!==point)
  const check=xs=>{
    const target=xs.reduce(R,point)
    for (const v of xs) assert.ok(prune(L(v),target))
    return size(target)
  }
  const small=terms([point,w],2)
  let subsets=0, demands=0
  for (let bits=0; bits<2**small.length; bits++) {
    const xs=small.filter((_,i)=>bits&(1<<i))
    check(xs)
    subsets++
    demands+=xs.length
  }
  const combined=check(values)

  // Independently exhaust normal forms by cost, counting every R and
  // every variable, including trees with more than four constructors.
  // Level zero is the point. Only the right child must have positive cost.
  const bound=7, levels=[[point],[w]]
  for (let cost=2; cost<=2*bound; cost++) {
    const level=[]
    for (let j=0; j<cost-1; j++) for (const a of levels[j])
      for (const b of levels[cost-1-j]) level.push(R(a,b))
    levels.push(level)
  }
  const queries=[], minima=[], optimal=[]
  let power=w, chain=w, trials=0
  for (let n=0; n<=bound; n++) {
    if (n>0) {
      power=L(power)
      queries.push(power)
      if (n>1) chain=R(w,chain)
    }
    const witness=n===0?point:L(chain)
    assert.equal(size(witness),2*n)
    assert.ok(queries.every(q=>prune(q,witness)))
    let minimum=Infinity, hits=0
    for (let cost=0; cost<=2*n; cost++) for (const t of levels[cost]) {
      trials++
      if (!queries.every(q=>prune(q,t))) continue
      minimum=Math.min(cost,minimum)
      assert.deepEqual(t,witness)
      hits++
    }
    minima.push(minimum)
    optimal.push(hits)
  }
  return {subsets,demands,combined,forms:levels.flat().length,trials,minima,optimal}
}

export function checkPositive() {
  const values=terms([point,w],4), trees=terms([point,w],5)
  assert.equal(values.length,122)
  const comparisons=mixed(values), counts=families(table(trees),values.length)
  assert.deepEqual(comparisons,{sides:225,unique:2368,positive:2284,alsoPoint:84,recovered:31})
  assert.deepEqual(counts,{
    single:{total:14641,neither:14184,directOnly:168,reverseOnly:168,both:121},
    pair:{total:878460,neither:831184,directOnly:19640,reverseOnly:12798,both:14838},
    needBoth:84,needBothDirect:28,needBothReverse:56,
    subsets:{total:4608,neither:769,directOnly:928,reverseOnly:383,both:2528}
  })
  const pooled4=pooled(values), pooled5=pooled(trees), independent=controls()
  assert.deepEqual(pooled4,{values:122,ready:26,trials:3172,distinct:3147,ties:1089})
  assert.deepEqual(pooled5,{values:516,ready:109,trials:56244,distinct:56136,ties:18540})
  assert.deepEqual(independent,{mixed:225,computes:32})
  const directed=inquiries(values,trees)
  assert.deepEqual(directed,{inputs:121,probes:516,fits:8200,mutual:1835,oneWay:4409,neither:1016,
                             classes:57,nontrivial:[61,3,2,2]})
  const fixed=targets(values)
  assert.deepEqual(fixed,{subsets:1024,demands:5120,combined:962,forms:66707,trials:77712,
                          minima:[0,2,4,6,8,10,12,14],optimal:[1,1,1,1,1,1,1,1]})
  return {live:values.length-1,comparisons,...counts,pooled4,pooled5,independent,directed,fixed}
}
