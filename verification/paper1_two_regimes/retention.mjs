// The two fixed indices are both points. For the direct transfer using
// S(*,*) as its argument and constant S=v, readback is H(v)=R(*,v).
// All counts below are histories distinguished by answer vectors under
// a specified set of yes/no requests, not counts of receipts or bytes.
import assert from 'node:assert/strict'

const point=0, w=1, variable=2

// Intern normal forms by their two children. Only R(a,*) contracts.
// The third leaf is reserved for the hidden argument in a mixed test.
function algebra() {
  const pair=[null,null,null], cache=new Map()
  function R(a,b) {
    if (b===point) return a
    const id=a+':'+b
    if (!cache.has(id)) {
      cache.set(id,pair.length)
      pair.push([a,b])
    }
    return cache.get(id)
  }
  function terms(atoms,limit) {
    const levels=[atoms]
    for (let i=1; i<=limit; i++) {
      const level=[]
      for (let j=0; j<i; j++) for (const a of levels[j]) for (const b of levels[i-1-j])
        if (b!==point) level.push(R(a,b))
      levels.push(level)
    }
    return levels.flat()
  }
  function fill(t,x,value) {
    if (t===x) return value
    if (!pair[t]) return t
    const [a,b]=pair[t]
    return R(fill(a,x,value),fill(b,x,value))
  }
  function occurs(t,x) {
    return t===x || !!pair[t] && pair[t].some(child=>occurs(child,x))
  }
  // Direct evidence may skip a root R on the right or keep it and
  // compare both children. Either way, the point prunes from everything.
  function prune(x,y) {
    if (x===point || x===y) return true
    if (!pair[y]) return false
    const [a,b]=pair[y]
    return prune(x,a) || !!pair[x] && prune(pair[x][0],a) && prune(pair[x][1],b)
  }
  const compose=(v,t)=>fill(v,w,t)
  const H=v=>R(point,v)
  return {R,pair,terms,fill,occurs,compose,H,prune}
}

const classes=(items,f)=>new Set(items.map(f)).size
const row=(queries,holds)=>queries.map(q=>Number(holds(q))).join('')

// Distinct independently fixed targets ask H(v) = H(q). In the mixed
// menu each test compares R(H(v),q) and R(H(q),v). It accepts the point
// as well as q. Compare carrying a committed term with freely reissuing d.
function menus({R,H,compose,prune},values) {
  const queries=[w]
  while (queries.length<32) queries.push(H(queries.at(-1)))
  const histories=[...queries,point,R(w,w)]
  const fixed=(v,q)=>H(v)===H(q)
  const mixed=(v,q)=>R(H(v),q)===R(H(q),v)
  for (const q of queries) for (const v of histories) {
    assert.equal(fixed(v,q),v===q)
    assert.equal(mixed(v,q),v===q || v===point)
  }
  for (let n=0; n<=queries.length; n++) {
    const menu=queries.slice(0,n)
    for (const test of [fixed,mixed]) {
      const answers=v=>row(menu,q=>test(v,q))
      assert.equal(classes(histories,answers),n+(test===mixed && n>=2 ? 2:1))
    }
  }
  assert.deepEqual([point,w,H(w),H(H(w))].map(v=>row([w,H(w)],q=>mixed(v,q))),
                   ['11','10','01','00'])
  assert.equal(classes(values,v=>row(values,q=>fixed(v,q))),values.length)
  assert.equal(classes(values,()=>row(values,q=>point===H(q))),1)
  // This literal question is initially outside the image of H. Letting
  // the expected variable alone vary turns it into every possible test.
  assert.ok(values.every(v=>H(v)!==w))
  assert.equal(classes(values,v=>row(values.map(H),r=>H(v)===r)),values.length)
  const tag=H(w)
  assert.ok(fixed(w,w) && !fixed(tag,w) && fixed(tag,compose(w,tag)))
  // If requests may instead ask for a directed comparison, n fixed
  // requests suffice for 2^n rows. On spines of equal length there is no
  // skip, since no pair prunes from a single bit. Each probe reads one bit.
  const directed=[]
  for (let n=0; n<=6; n++) {
    const masks=Array.from({length:2**n},(_,i)=>i)
    const tests=Array.from({length:n},(_,i)=>1<<i)
    const codes=masks.map(i=>H(tests.reduceRight((a,bit)=>R(i&bit?w:point,a),w)))
    for (const i of masks) for (const j of masks)
      assert.equal(prune(codes[i],codes[j]),(i&j)===i)
    const rows=classes(masks,j=>row(tests,i=>prune(codes[i],codes[j])))
    assert.equal(rows,2**n)
    directed.push(rows)
  }
  return {largest:queries.length,fixed:queries.length+1,mixed:queries.length+2,directed}
}

// The same old variable w may occur in the hidden input v and in the
// expected value q. Changing just one occurrence requires independent
// authorization. Test both one-sided orders and common reindexing.
function schedules({H,compose,pair,R,prune},values) {
  const live=values.filter(v=>v!==point)
  const table=new Map(values.map(v=>[v,new Map(values.map(t=>[t,compose(v,t)]))]))
  const at=(v,t)=>table.get(v).get(t)
  const pref=new Map(values.map(q=>[q,new Set()]))
  const images=new Map()
  for (const v of values) {
    const outputs=new Set()
    for (const t of live) {
      const out=at(v,t)
      if (pref.has(out)) pref.get(out).add(v)
      outputs.add(out)
      assert.equal(out===point,v===point)
      if (out===w) assert.ok(v===w && t===w)
    }
    images.set(v,outputs)
    assert.equal(outputs.size,v===point?1:live.length)
    assert.equal(at(v,point),point)
  }
  for (const t of values)
    assert.equal(classes(values,v=>at(v,t)),t===point?1:values.length)

  const prefix=(p,q)=>pref.get(q).has(p)
  // In any live factorization q=p[t], following right children reaches
  // a copy of t. Try cutting out every candidate on that spine, requiring
  // a common suffix at every live leaf of the proposed prefix.
  function cut(q,t) {
    if (q===t) return w
    if (q===point) return point
    if (q===w) return null
    const [a,b]=pair[q].map(x=>cut(x,t))
    return a===null || b===null ? null : R(a,b)
  }
  const recipes=new Map()
  let splits=0, regenerated=0
  for (const q of live) {
    const seen=new Set(), decoders=new Map()
    for (let t=q;; t=pair[t][1]) {
      const p=cut(q,t)
      if (p!==null) {
        assert.equal(at(p,t),q)
        assert.ok(!seen.has(p))
        for (const r of seen) assert.ok(prefix(r,p))
        for (const b of decoders.keys()) assert.ok(live.some(a=>at(a,t)===b))
        // The earlier response q(v) can be regenerated by the unary
        // recipe p from the code t(v) alone, including when v is a point.
        for (const v of values) {
          assert.equal(compose(p,at(t,v)),at(q,v))
          regenerated++
        }
        decoders.set(t,p)
        splits++
        seen.add(p)
      }
      if (t===w) break
    }
    assert.deepEqual(seen,pref.get(q))
    // Reading the identity history v=w rules out every other recipe.
    for (const p of values) for (const t of values)
      assert.equal(at(p,at(t,w))===at(q,w),decoders.get(t)===p)
    recipes.set(q,decoders)
  }
  const tag=H(w)
  assert.deepEqual(recipes.get(tag),new Map([[tag,w],[w,tag]]))

  // A live substitution into both terms preserves and reflects pruning.
  let pruningLive=0, pruningPositive=0, contexts=0
  let factors=0, comparable=0, simultaneous=0, independent=0
  const schedulesAt=new Map()
  for (const q of values) {
    const shared=new Set(), left=new Set(), right=new Set(), joint=new Set()
    let d=0, extensions=0
    for (const v of values) {
      // H is cancellable. Use raw images in the signature sets, then
      // explicitly check cancellation on both sides of the same change.
      shared.add(row(values,t=>at(v,t)===at(q,t)))
      left.add(row(values,t=>at(v,t)===q))
      right.add(row(values,t=>v===at(q,t)))
      const directed=prune(v,q)
      for (const t of values) {
        const equal=at(v,t)===at(q,t)
        assert.equal(equal,t===point || v===q)
        assert.equal(equal,H(at(v,t))===H(at(q,t)))
        assert.equal(prune(at(v,t),at(q,t)),t===point || directed)
        if (t!==point) {
          pruningLive++
          if (directed) pruningPositive++
          // The other composition order wraps both sides in the
          // same arbitrary unary response, which may repeat its input.
          assert.equal(prune(at(t,v),at(t,q)),directed)
          contexts++
        }
        simultaneous++
      }
      if (prefix(v,q)) factors++
      if ([...table.get(q).values()].includes(v)) extensions++

      // Both settings chosen independently. Store all true positions
      // sparsely. At t=* the answer is the same for every v.
      const hits=[]
      for (const t of live) {
        const result=at(v,t)
        if (result===point) hits.push(t+':*')
        if (!images.get(q).has(result)) {
          continue
        }
        for (const s of live) if (at(q,s)===result) hits.push(t+':'+s)
      }
      joint.add(hits.join(','))
      if (v!==point && q!==point) {
        const related=prefix(v,q) || prefix(q,v)
        assert.equal(hits.length>0,related)
        independent++
        if (related) { comparable++; d++ }
      }
    }
    assert.equal(shared.size,2)
    assert.equal(left.size,Math.min(values.length,pref.get(q).size+1))
    assert.equal(right.size,Math.min(values.length,extensions+1))
    assert.equal(joint.size,Math.min(values.length,d+2))
    schedulesAt.set(q,[shared.size,left.size,right.size,joint.size])
  }
  assert.deepEqual(schedulesAt.get(point),[2,2,2,2])
  assert.deepEqual(schedulesAt.get(w),[2,2,122,122])
  let q=w
  const chain=[]
  for (let i=0; i<=4; i++) {
    const counts=schedulesAt.get(q)
    assert.equal(counts[1],i+2)
    assert.equal(recipes.get(q).size,i+1)
    chain.push(counts)
    q=H(q)
  }
  return {factors,comparable,simultaneous,independent,pruningLive,pruningPositive,contexts,
          splits,regenerated,chain}
}

// Normalize A and B treating v as an independent variable. Substituting
// a nonpoint for it exposes no new redex, so a first disagreement can
// pin at most one candidate. Point inputs are evaluated separately.
function mixedTests({pair,terms,fill,occurs,compose,H},values) {
  const sides=terms([point,w,variable],3), active=values.slice(1)
  const vectors=new Map(sides.map(a=>[a,values.map(v=>fill(a,variable,v))]))
  const tagged=new Map(sides.map(a=>[a,values.map(v=>fill(a,variable,compose(v,H(w))))]))
  const moved=new Map(sides.map(a=>[a,vectors.get(a).map(v=>compose(v,H(w)))]))
  const matches=(a,b,v)=>fill(a,variable,v)===fill(b,variable,v)
  function candidate(a,b) {
    assert.notEqual(a,b)
    if (pair[a] && pair[b]) {
      const i=pair[a][0]===pair[b][0]?1:0
      return candidate(pair[a][i],pair[b][i])
    }
    const r=a===variable?b:b===variable?a:null
    return r===null || r===point || occurs(r,variable) ? null : r
  }
  let all=0, none=0, one=0, pointOnly=0, plusPoint=0, invariant=0
  // For one actual reply, demand success on the diagonal only.
  // Rebind the reference before filling the independent output slot.
  const liveTargets=active
  const outputs=[...new Set([...values,...liveTargets.map(t=>H(t))])]
  const at=new Map(sides.map(a=>[a,liveTargets.map(t=>compose(a,t))]))
  const positive={cheap:0,exact:0,checks:0}
  for (const a of sides) for (const b of sides) {
    const av=vectors.get(a), bv=vectors.get(b)
    const solutions=active.filter((v,i)=>av[i+1]===bv[i+1])
    const atPoint=av[0]===bv[0]
    if (matches(a,b,H(w))) {
      if (atPoint) positive.cheap++
      else positive.exact++
      for (const [i,t] of liveTargets.entries()) {
        const x=at.get(a)[i], y=at.get(b)[i]
        assert.ok(matches(x,y,H(t)))
        if (atPoint) assert.ok(matches(x,y,point))
        else assert.deepEqual(outputs.filter(r=>matches(x,y,r)),[H(t)])
        positive.checks++
      }
    }
    if (a===b) {
      assert.equal(solutions.length,active.length)
      assert.ok(atPoint)
      all++
    } else {
      const r=candidate(a,b)
      if (r!==null) assert.ok(active.includes(r))
      assert.deepEqual(solutions,r!==null && matches(a,b,r)?[r]:[])
      if (solutions.length) {
        if (atPoint) plusPoint++
        else one++
      } else if (atPoint) pointOnly++
      else none++
    }
    // Compare invariance under a source-only tag with invariance when
    // both the input and the old expectation are moved together.
    const [ta,tb,ma,mb]=[tagged.get(a),tagged.get(b),moved.get(a),moved.get(b)]
    const stable=values.every((_,i)=>(ta[i]===tb[i])===(av[i]===bv[i]))
    assert.ok(values.every((_,i)=>(ma[i]===mb[i])===(av[i]===bv[i])))
    assert.equal(stable,solutions.length!==1)
    if (stable) invariant++
  }
  return {sides:sides.length,all,none,one,pointOnly,plusPoint,invariant,positive}
}

export function checkRetention() {
  const A=algebra(), values=A.terms([point,w],4)
  assert.equal(values.length,122)
  const counts=menus(A,values), moves=schedules(A,values), mixed=mixedTests(A,values)
  assert.deepEqual(counts,{largest:32,fixed:33,mixed:34,directed:[1,2,4,8,16,32,64]})
  assert.deepEqual(moves,{factors:290,comparable:457,simultaneous:1815848,independent:14641,
                          pruningLive:1800964,pruningPositive:149556,contexts:1800964,
                          splits:289,regenerated:35258,
                          chain:[[2,2,122,122],[2,3,33,34],[2,4,11,13],[2,5,5,8],[2,6,3,7]]})
  assert.deepEqual(mixed,{sides:225,all:225,none:44496,one:2284,pointOnly:3536,
                          plusPoint:84,invariant:48257,positive:{cheap:231,exact:114,checks:41745}})
  return {values:values.length,menus:counts,schedules:moves,mixed}
}
