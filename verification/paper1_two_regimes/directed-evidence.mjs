// Independent finite controls for DirectedEvidence, TerminalEvidence and
// TransportAnchor. Raw Unit indices have one neutral z and optional
// binary selector labels. Each constructor has a fixed arity.
import assert from 'node:assert/strict'
import {isDeepStrictEqual as equal} from 'node:util'

const star = '*', z = 'z', slot = 'x'
const R = (a,b) => ['R',a,b]
const S = (a,b) => ['S',a,b]
const key = t => Array.isArray(t) ? t[0]+key(t[1])+key(t[2]) : t
const size = t => Array.isArray(t) ? 1+size(t[1])+size(t[2]) : Number(t!==star)
function nf(t) {
  if (!Array.isArray(t)) return t
  const a = nf(t[1]), b = nf(t[2])
  return t[0]==='R' && b===star ? a : [t[0],a,b]
}
function fill(t,v,w) {
  if (!Array.isArray(t)) return t===v ? w : t
  return [t[0],fill(t[1],v,w),fill(t[2],v,w)]
}
function terms(leaves,heads,limit) {
  const rows = [leaves]
  for (let n=1; n<=limit; n++) {
    const row = []
    for (let i=0; i<n; i++) for (const a of rows[i]) for (const b of rows[n-i-1])
      for (const h of heads) row.push([h,a,b])
    rows.push(row)
  }
  return rows.flat()
}
const unique = xs => [...new Map(xs.map(t=>[key(t),t])).values()]

// Decision procedure on normal forms, including both ways through R.
function prune(x,y) {
  if (x===star) return true
  if (!Array.isArray(y)) return x===y
  if (y[0]==='R' && prune(x,y[1])) return true
  return x[0]===y[0] && prune(x[1],y[1]) && prune(x[2],y[2])
}

// Independent graph edges: choose ANY subtree t of y, replace it by
// the point, then renormalize. Keep the surrounding one-hole expression
// A so that the reverse edge can be replayed as a direct evidence call.
function* holes(y) {
  if (y===star) return
  yield [slot,y]
  if (Array.isArray(y)) {
    for (const [a,t] of holes(y[1])) yield [[y[0],a,y[2]],t]
    for (const [b,t] of holes(y[2])) yield [[y[0],y[1],b],t]
  }
}
function closure(y) {
  const paths = new Map([[key(y),{term:y,calls:[]}]])
  for (const {term,calls} of paths.values()) {
    for (const [a,t] of holes(term)) {
      const next = nf(fill(a,slot,star))
      if (!paths.has(key(next))) paths.set(key(next),{term:next,calls:[[a,t],...calls]})
    }
  }
  return paths
}
function replay(x,calls,y) {
  // d : Q(x) is the single input. Track its index and the result of
  // forgetting the family, mapping d to the point. Open evidence can
  // also be tracked by giving d its own neutral instead.
  let i=x, forgotten=star, evidence='d'
  for (const [a,t] of calls) {
    assert.equal(key(i),key(nf(fill(a,slot,star))))
    i=nf(fill(a,slot,t))
    forgotten=nf(R(forgotten,t))
    evidence=nf(R(evidence,t))
  }
  assert.equal(key(i),key(y))
  assert.equal(forgotten===star,evidence==='d')
  if (evidence==='d') assert.equal(key(x),key(y))
}
function census(forms) {
  const keys=new Set(forms.map(key))
  let positive=0, strict=0, keepOnly=0, skipOnly=0
  for (const y of forms) {
    const paths=closure(y)
    for (const [k,{term,calls}] of paths) {
      assert.ok(keys.has(k)) // No path was lost to the enumeration bound.
      replay(term,calls,y)
    }
    for (const x of forms) {
      const yes=prune(x,y)
      assert.equal(yes,paths.has(key(x)))
      if (!yes) continue
      positive++
      const same=key(x)===key(y)
      assert.equal(prune(y,x),same)
      if (!same) {
        strict++
        assert.ok(size(x)<size(y))
      }
      if (x[0]==='R' && y[0]==='R') {
        const skip=prune(x,y[1])
        const keep=prune(x[1],y[1]) && prune(x[2],y[2])
        assert.ok(keep || skip)
        if (!same && keep && !skip) keepOnly++
        if (!same && skip && !keep) skipOnly++
      }
    }
  }
  return {forms:forms.length,positive,strict,keepOnly,skipOnly}
}

// Exercise arbitrary terminal motives with no, one or repeated holes.
// Include reducible scrutinees. The direct program call(A,d,t) has
// source Q(A[*]) and target Q(A[t]).
function terminalCalls(values) {
  const motives=terms([star,z,slot],['R'],2)
  let total=0, fixed=0, changes=0
  for (const a of motives) for (const t of values) {
    const x=nf(fill(a,slot,star)), y=nf(fill(a,slot,t))
    assert.ok(prune(x,y))
    replay(x,[[a,t]],y)
    total++
    if (nf(t)===star) fixed++
    if (key(x)!==key(y)) changes++
  }
  assert.ok(prune(star,z))
  assert.ok(!prune(z,star))
  replay(star,[[slot,z]],z)
  assert.notEqual(nf(R('d',z)),'d')
  return {total,fixed,changes}
}

// Erasure precedes the fresh test. Its z is new. Compare the induced
// directed relation on all ordered pairs, not only collisions.
const L=(n,t)=>n===0 ? t : R(star,L(n-1,t))
const simple=(a,b)=>R(z,R(z,R(a,R(b,R(star,z)))))
const padded=k=>(a,b)=>R(z,L(k+2,R(z,R(a,R(b,L(k,z))))))
function specialize(t,op) {
  if (t===star) return t
  assert.ok(Array.isArray(t))
  return (t[0]==='S'?op:R)(specialize(t[1],op),specialize(t[2],op))
}
function probe(forms,op) {
  const images=forms.map(t=>nf(specialize(t,op)))
  let positive=0, extra=0, lost=0
  for (const [i,x] of forms.entries()) for (const [j,y] of forms.entries()) {
    const open=prune(x,y), test=prune(images[i],images[j])
    if (test) positive++
    if (test && !open) extra++
    if (!test && open) lost++
  }
  return {distinct:unique(images).length,positive,extra,lost}
}

// A larger pair fools the entire bounded suite at once. The chain
// a[0] = u, a[i+1] = R(u,a[i]) accommodates every L^j(u), j <= i,
// using skip for j=0 and keep for positive j. No tree doubling.
function finiteSuite() {
  const bodies=unique(terms([star,z,'a','b'],['R'],2).map(nf))
  const ops=bodies.map(t=>(a,b)=>fill(fill(t,'a',a),'b',b))
  ops.push(simple,padded(0),padded(1),padded(5))
  // The padded(5) test reaches its first parameter in 9 right steps.
  const d=9, u=S(star,star)
  let a=u
  for (let i=1; i<=d; i++) a=R(u,a)
  for (let j=0; j<=d; j++) assert.ok(prune(L(j,u),a))
  const x=S(L(d,u),star), y=S(S(a,a),star)
  assert.ok(!prune(x,y))
  const passes=op=>prune(nf(specialize(x,op)),nf(specialize(y,op)))
  for (const op of ops) assert.ok(passes(op))
  // Failure of this particular suite does not imply failure for all
  // substitutions of this same pair.
  assert.ok(!passes(padded(7)))
  return {d,tests:ops.length}
}

// Model the raw CRP-1 transport schema, with the original context
// before the appended predicate and evidence declarations. A local
// comparison regenerates the complete goal including the evidence.
const meta=(slot,...args)=>({slot,args})
const decl=(parameters,result)=>({parameters,result})
function equation(t) {
  return {metas:[decl([],'U'),decl(['U','U'],'U')],left:R(t,star),right:t,ty:'U'}
}
function transport({metas,left,right,ty}) {
  const q=metas.length
  return {metas:[...metas,decl([ty],'Sort0'),decl([],meta(q,left))],
          left:meta(q+1),right:null,ty:meta(q,right)}
}
function extract(g) {
  return {metas:g.metas.slice(0,-2),left:g.metas.at(-1).result.args[0],
          right:g.ty.args[0],ty:g.metas.at(-2).parameters[0]}
}
function anchors(sources) {
  const raw=new Set(), semantic=new Set()
  for (const p of sources) {
    const t=fill(p,z,star), e=equation(t), g=transport(e)
    const wrong={...g,left:star}
    assert.deepEqual(extract(g),e)
    assert.deepEqual(extract(wrong),e)
    assert.ok(!equal(transport(e),wrong))
    const wrapped=R(t,star)
    assert.equal(key(nf(t)),key(nf(wrapped)))
    assert.ok(!equal(g,transport(equation(wrapped))))
    raw.add(key(extract(g).right))
    semantic.add(key(nf(extract(g).right)))
  }
  const pair=[star,S(star,star)].map(equation)
  const goals=pair.map(transport)
  for (const i of [0,1]) for (const j of [0,1])
    assert.equal(equal(transport(pair[i]),goals[j]),i===j)
  assert.deepEqual(goals[0],transport(equation(fill(z,z,star))))
  return {raw:raw.size,semantic:semantic.size,malformed:sources.length}
}

// Identity on ties is checked on actual finite paths. A fresh constant
// kills the input arguments without contracting ANY nonpoint scrutinee.
// A test with a point at (*,*) contracts the whole erased grammar.
function ties(forms) {
  const same=(a,b)=>key(a)===key(b)
  const fresh=t=>nf(specialize(t,()=>z))
  const bodies=unique(terms([star,z,'a','b'],['R'],2).map(nf))
  const actions=bodies.map(t=>(a,b)=>fill(fill(t,'a',a),'b',b))
  const depth=t=>t===star ? 0 : Number(t[0]==='S') + Math.max(depth(t[1]),depth(t[2]))
  const flat=forms.filter(t=>depth(t)<=1)
  let strict=0, blocked=0, replayed=0, kept=0
  for (const op of actions) {
    const img=t=>nf(specialize(t,op))
    const gone=img(S(star,star))===star
    assert.equal(unique(flat.map(img)).length, gone ? 1 : flat.length)
    for (const y of forms) {
      const result=img(y)
      if (gone) assert.equal(result,star)
      for (const {term:x,calls} of closure(y).values()) {
        if (same(x,y) || !same(img(x),result)) continue
        replayed++
        if (!gone) assert.ok(same(fresh(x),fresh(y)))
        const original=calls.every(([,t])=>img(t)===star)
        if (original) kept++
        if (!same(fresh(x),fresh(y))) assert.ok(original)
      }
    }
  }
  for (const y of forms) for (const {term:x,calls} of closure(y).values()) {
    if (same(x,y)) continue
    strict++
    if (!same(fresh(x),fresh(y))) continue
    blocked++
    assert.ok(calls.some(([,t])=>fresh(t)!==star))
  }
  const u=S(star,star), v=S(u,u)
  assert.ok(same(fresh(u),fresh(v)))
  assert.ok(prune(u,v) && !prune(v,u))
  // A family at depth two. At the left operation the output label
  // determines the old index. At constant z the right output is z.
  const panel=Array.from({length:64},(_,i)=>S(L(i,u),star))
  assert.ok(panel.every(t=>depth(t)===2))
  assert.equal(unique(panel.map(nf)).length,panel.length)
  assert.equal(unique(panel.map(fresh)).length,1)
  // All Boolean adapters on the two related inputs. An original true
  // bit can cross only at the designated left index. A false bit may
  // always cross. Check each distinct pair with the SAME initial bit.
  let distinct=0
  for (const old of panel) for (const other of panel) {
    if (same(old,other)) continue
    const link=(a,right)=>!right || same(a,old)
    assert.ok(link(old,true))
    const candidate=[false,true].filter(b=>link(other,b))
    assert.deepEqual(candidate,[false])
    distinct++
  }
  // Explicit sharpness test for the linear family.
  for (let d=1; d<=16; d++) {
    let a=u
    for (let i=1; i<=d; i++) a=R(u,a)
    const x=S(L(d,u),star), y=S(S(a,a),star)
    const accepted=k=>{
      const op=t=>L(k,R(z,t))
      return prune(nf(specialize(x,op)),nf(specialize(y,op)))
    }
    for (let i=0; i<d; i++) assert.ok(accepted(i))
    assert.ok(!accepted(d))
  }
  return {strict,blocked,replayed,kept,flat:flat.length,actions:actions.length,distinct}
}

export function checkDirectedEvidence() {
  const raw=terms([star,z],['R','S'],4)
  const residual=unique(raw.map(t=>nf(fill(t,z,star))))
  const terminal=terms([star,z],['R'],4)
  const closed=census(unique(terminal.map(nf)))
  const labelled=census(unique(terms([star,z],['R','S','T'],2).map(nf)))
  const open=census(residual)
  const direct=terminalCalls(terminal)
  assert.ok(closed.keepOnly>0 && closed.skipOnly>0)
  const fresh=probe(residual,simple), short=probe(residual,padded(0))
  const one=probe(residual,padded(1)), long=probe(residual,padded(5))
  const x=R(star,S(star,star)), y=S(S(star,S(star,star)),star)
  assert.ok(!prune(x,y))
  assert.ok(prune(specialize(x,simple),specialize(y,simple)))
  assert.ok(!prune(specialize(x,padded(5)),specialize(y,padded(5))))
  const goals=anchors(raw), suite=finiteSuite()
  assert.deepEqual(closed,{forms:122,positive:1236,strict:1114,keepOnly:726,skipOnly:114})
  assert.deepEqual(labelled,{forms:122,positive:656,strict:534,keepOnly:66,skipOnly:0})
  assert.deepEqual(open,{forms:61,positive:258,strict:197,keepOnly:31,skipOnly:0})
  assert.deepEqual(direct,{total:36300,fixed:1518,changes:23188})
  assert.deepEqual(fresh,{distinct:61,positive:338,extra:80,lost:0})
  assert.deepEqual(short,{distinct:61,positive:264,extra:6,lost:0})
  assert.deepEqual(one,{distinct:61,positive:258,extra:0,lost:0})
  assert.deepEqual(long,one)
  assert.deepEqual(goals,{raw:275,semantic:61,malformed:7882})
  assert.deepEqual(suite,{d:9,tests:104})
  const tieCounts=ties(residual)
  assert.deepEqual(tieCounts,{strict:197,blocked:118,replayed:11345,kept:7683,flat:9,actions:100,distinct:4032})
  return {closed,labelled,open,direct,fresh,short,one,long,goals,suite,ties:tieCounts}
}
