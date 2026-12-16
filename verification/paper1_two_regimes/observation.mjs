// Point readback of one and the same evidence expression. This file
// separately tests direct syntax and the effect of two semantic choices
// for applying a stuck function. Neither semantic choice is a kernel rule.
import assert from 'node:assert/strict'

const pt='*', fresh='w', hole='h', d='d'
const R=(a,b)=>['R',a,b], S=(a,b)=>['S',a,b]
const tree=Array.isArray
const name=t=>tree(t)?t[0]+name(t[1])+name(t[2]):t
const same=(a,b)=>name(a)===name(b)
const contract=(a,b)=>b===pt?a:R(a,b)
function nf(t) {
  if (!tree(t)) return t
  const l=nf(t[1]), r=nf(t[2])
  return t[0]==='R'?contract(l,r):[t[0],l,r]
}
function fill(t,env) {
  if (!tree(t)) return env[t]??t
  return [t[0],fill(t[1],env),fill(t[2],env)]
}
// Terminal requests use a binary body on a,b. New w does not denote
// the old ambient variable. The old variable is already erased here.
function run(t,body) {
  if (!tree(t)) return t
  const a=run(t[1],body), b=run(t[2],body)
  return t[0]==='R'?contract(a,b):nf(fill(body,{a,b}))
}
function terms(atoms,ops,bound) {
  const rows=[atoms]
  for (let k=1; k<=bound; k++) {
    const row=[]
    for (let i=0; i<k; i++) for (const a of rows[i]) for (const b of rows[k-1-i])
      for (const op of ops) row.push(op(a,b))
    rows.push(row)
  }
  return [...new Map(rows.flat().map(nf).map(t=>[name(t),t])).values()]
}

// At Q = constant Unit, a call with scrutinee t becomes R(base,t).
// To test open readback independently use a new symbol d for the input.
// A direct proof is a sequence of calls [index motive, scrutinee].
function check(x,calls) {
  let index=x, expression=d
  for (const [m,t] of calls) {
    assert.ok(same(index,nf(fill(m,{h:pt}))))
    index=nf(fill(m,{h:t}))
    expression=R(expression,t)
  }
  return {index,expression}
}
function observe(e,b) {
  return run(fill(e,{d:pt}),b)===pt
}

function direct(forms,bodies) {
  const live=bodies.filter(b=>nf(fill(b,{a:pt,b:pt}))!==pt)
  const u=S(pt,pt), v=S(u,u)
  let blocked=0, silent=0, strict=0, ties=0, loops=0
  for (const b of bodies) {
    const active=live.includes(b)
    for (const x of forms) {
      // This is tested by evaluation, independently of counting marks.
      assert.equal(run(x,b)===pt, x===pt || !active)
    }
    if (!active) {
      assert.equal(observe(R(d,u),b),true)
      assert.ok(!same(nf(R(d,u)),d))
    }
  }
  const motives=terms([pt,hole], [R,S],2)
  const args=[...forms,R(pt,pt),R(u,pt)]
  for (const m of motives) for (const t of args) {
    const x=nf(fill(m,{h:pt}))
    // Add a second, reducible call to each proof.
    const {index:y,expression:e}=check(x,[[m,t]])
    const extra=[R(y,hole),R(pt,pt)]
    const proof=check(x,[[m,t],extra])
    assert.ok(same(proof.index,y))
    const fixed=same(nf(e),d)
    assert.equal(same(nf(proof.expression),d),fixed)
    const kept=observe(proof.expression,fresh)
    assert.equal(kept,fixed)
    if (fixed) {
      silent++
      assert.ok(same(x,y))
    } else if (same(x,y)) {
      // Conversion of endpoints alone does not make every proof compute.
      loops++
    } else {
      strict++
      if (same(run(x,fresh),run(y,fresh))) {
        ties++
        assert.ok(!kept)
      }
    }
    for (const b of bodies) {
      const result=observe(proof.expression,b)
      if (kept) assert.ok(result)
      if (live.includes(b)) assert.equal(result,kept)
      else assert.ok(result)
    }
    if (!kept) blocked++
  }
  assert.ok(silent>0 && ties>0 && strict>ties && loops>0)

  // A re-solved response at a tie is not a specialization of the
  // original proof. The constant test hides the difference in indices.
  const move=check(u,[[S(hole,hole),u]])
  assert.ok(same(move.index,v) && same(run(u,fresh),run(v,fresh)))
  assert.ok(observe(d,fresh) && !observe(move.expression,fresh))
  assert.ok(!same(run(u,R('a',fresh)),run(v,R('a',fresh))))
  assert.ok(!same(run(pt,fresh),run(u,fresh))) // no tie, no obligation there
  // Erasing only the endpoints can hide an old mark in the program.
  const hidden=check(pt,[[pt,'z']])
  assert.ok(!observe(fill(hidden.expression,{z:fresh}),fresh))
  assert.ok(observe(fill(hidden.expression,{z:pt}),fresh))
  return {live:live.length,dead:bodies.length-live.length,silent,blocked,strict,ties,loops}
}

// Stress test beyond the enumeration bound. The end indices are
// S^i(*) and S^(i+1)(*) using t |-> S(t,*). One and the same call
// carries d along the motive S^i(h). No wrapper-depth cutoff is used.
function deep() {
  let x=pt, m=hole, transitions=0
  const u=S(pt,pt), seen=new Set()
  for (let i=1; i<=256; i++) {
    x=S(x,pt)
    m=S(m,pt)
    const {index:y,expression:e}=check(x,[[m,u]])
    assert.ok(same(y,S(x,pt)))
    seen.add(name(x))
    assert.equal(run(x,fresh),fresh)
    assert.equal(run(y,fresh),fresh)
    assert.ok(!observe(e,fresh))
    assert.ok(observe(e,'a')) // first projection loses the scrutinee
    assert.ok(!same(run(x,R('a',fresh)),run(y,R('a',fresh))))
    transitions++
  }
  assert.equal(seen.size,transitions)
  return transitions
}

// A negative motive is possible with functions. For Q=Unit evaluate
//   backward x = ind (t |-> Q(t) -> Q(*)) id x
//   forward x y = ind (t |-> Q(x) -> Q(t)) (backward x) y
// at the input point. The two choices agree on the point rule. At a
// neutral scrutinee the first discards the token of a stuck function,
// the second passes the same nonpoint token to the result code.
function viaFunction(x,y,passToken,input=pt) {
  const stuck=t=>_=>passToken?R(pt,t):pt
  const back=x===pt ? a=>a : stuck(x)
  const forward=y===pt ? back : stuck(y)
  return forward(input)
}
function bridges(forms,bodies) {
  let ties=0, strictTies=0, defaultKeeps=0, tokenKeeps=0
  let allowed=0, impossible=0
  for (const x of forms) for (const y of forms) {
    const a=run(x,fresh), b=run(y,fresh)
    const marked=(index,u,v)=>same(run(u,fresh),v) && (v!==pt || same(index,x))
    assert.ok(marked(x,pt,pt))
    // A bridge admitting arbitrary point inputs at all indices could
    // not enforce this marker. Nonpoint inputs always meet its condition.
    assert.ok(marked(y,S(pt,pt),fresh))
    if (same(a,b)) {
      ties++
      if (!same(x,y)) strictTies++
    }
    const old=viaFunction(a,b,false)
    if (old===pt) defaultKeeps++
    const token=viaFunction(a,b,true)
    assert.ok(marked(y,viaFunction(x,y,true),token))
    if (token===pt) tokenKeeps++
    // Exhaust all candidate left outputs of this bounded model at a
    // fixed right observation. At distinct indices the marker bars all.
    const possible=forms.some(u=>marked(y,u,pt))
    assert.equal(possible,same(x,y))
    if (possible) allowed++
    else impossible++
  }
  assert.ok(strictTies>0)
  let instances=0, tiedInstances=0, changesNeutral=0
  for (const op of bodies) {
    const images=forms.map(x=>run(x,op))
    for (const a of images) for (const b of images) {
      assert.equal(viaFunction(a,b,false),pt)
      instances++
      if (same(a,b)) {
        tiedInstances++
        if (viaFunction(a,b,false,fresh)!==fresh) changesNeutral++
      }
    }
  }
  const u=S(pt,pt), v=S(u,u)
  assert.equal(viaFunction(run(u,fresh),run(v,fresh),false,fresh),pt)
  return {ties,strictTies,defaultKeeps,tokenKeeps,allowed,impossible,
          instances,tiedInstances,changesNeutral}
}

// Enumerate proofs by progressively replacing individual subtrees by
// points. Each edge is a checked call with a one-hole motive. This gives
// actual paths for each reachable pair, not a count of all proof syntax.
function* cuts(t) {
  if (t===pt) return
  yield [hole,t]
  if (tree(t)) {
    for (const [a,s] of cuts(t[1])) yield [[t[0],a,t[2]],s]
    for (const [b,s] of cuts(t[2])) yield [[t[0],t[1],b],s]
  }
}
function* proofs(y) {
  yield [y,[]]
  for (const [m,t] of cuts(y)) {
    const next=nf(fill(m,{h:pt}))
    for (const [x,proof] of proofs(next)) yield [x,[...proof,[m,t]]]
  }
}
function variation(forms) {
  const inputs=terms([pt,fresh],[R],4)
  assert.equal(inputs.length,122)
  // Contexts may have one hole used repeatedly and an additional fixed
  // neutral. A context ignoring its input is tested separately below.
  const contexts=terms([pt,hole],[R],4)
  const extra=terms([pt,hole,'z'],[R],2)
  const uses=[...new Map([...contexts,...extra]
    .filter(t=>name(t).includes(hole)).map(t=>[name(t),t])).values()]
  const pairs=new Set(), traces=new Map()
  let count=0
  for (const y of forms) for (const [x,calls] of proofs(y)) {
    if (same(x,y) || !same(run(x,fresh),run(y,fresh))) continue
    const {index,expression}=check(x,calls)
    assert.ok(same(index,y))
    pairs.add(name(x)+'/'+name(y))
    count++
    // Check direct evaluation for EVERY generated path first.
    const witness=fill(expression,{d:pt}), trace=run(witness,fresh)
    assert.notEqual(trace,pt)
    const values=inputs.map(b=>run(witness,b))
    assert.equal(new Set(values.map(name)).size,122)
    for (let i=0; i<inputs.length; i++) {
      assert.ok(same(run(x,inputs[i]),run(y,inputs[i])))
      assert.ok(same(values[i],nf(fill(trace,{w:inputs[i]}))))
    }
    traces.set(name(trace),values)
  }
  // Equal traces above give identical outputs for the full input list.
  let readings=0
  for (const values of traces.values()) for (const c of uses) {
    const seen=new Set()
    for (const t of values) seen.add(name(nf(fill(c,{h:t}))))
    assert.equal(seen.size,122)
    readings++
  }
  // Independently choosing identity when x and y tie, or using a
  // constant continuation, erases all differences in the observation.
  const identity=new Set(inputs.map(b=>name(run(fill(d,{d:pt}),b))))
  assert.equal(identity.size,1)
  for (const values of traces.values())
    assert.equal(new Set(values.map(t=>name(nf(fill('z',{h:t}))))).size,1)
  return {pairs:pairs.size,paths:count,traces:traces.size,inputs:inputs.length,
          contexts:uses.length,readings}
}

// Hold both endpoints fixed. The old selector S varies, and a second
// selector T hides S from the destination index. Specialize an entire
// expression only AFTER checking it with both selectors open.
const T=(a,b)=>['T',a,b]
function atConstants(e,s,t) {
  if (!tree(e)) return e
  if (e[0]==='S') return s
  if (e[0]==='T') return t
  assert.equal(e[0],'R')
  return contract(atConstants(e[1],s,t),atConstants(e[2],s,t))
}
function occurrences(e,h) {
  if (!tree(e)) return Number(e===h)
  return Number(e[0]===h)+occurrences(e[1],h)+occurrences(e[2],h)
}
function twoSelectors() {
  const u=S(pt,pt), x=T(pt,pt), y=T(u,u)
  const motives=terms([pt,hole],[R,S,T],2)
  const args=terms([pt],[R,S,T],2)
  const inputs=terms([pt,fresh],[R],4)
  const forward=new Map(), order=e=>name(e).replaceAll(pt,'').length
  let edges=0, strict=0
  for (const m of motives) for (const t of args) {
    const a=nf(fill(m,{h:pt})), b=nf(fill(m,{h:t}))
    for (const h of ['S','T']) {
      const delta=occurrences(b,h)-occurrences(a,h)
      assert.equal(delta,occurrences(m,hole)*occurrences(t,h))
    }
    edges++
    if (same(a,b)) continue
    strict++
    assert.ok(order(a)<order(b))
    if (!forward.has(name(a))) forward.set(name(a),[])
    forward.get(name(a)).push([m,t,b])
  }
  // Enumerate all increasing paths in the graph. Every successful
  // path must introduce S without introducing a single T.
  function* paths(a) {
    if (same(a,y)) { yield []; return }
    if (order(a)>=order(y)) return
    for (const [m,t,b] of forward.get(name(a))??[])
      for (const rest of paths(b)) yield [[m,t],...rest]
  }
  const programs=[...paths(x)]
  assert.ok(programs.some(h=>h.length===1))
  assert.ok(programs.some(h=>h.length===2))
  const observations=new Set(), negative=new Set()
  let runs=0
  for (const proof of programs) {
    assert.ok(proof.every(([m,t])=>!occurrences(m,hole) || !occurrences(t,'T')))
    assert.ok(proof.some(([m,t])=>occurrences(m,hole) && occurrences(t,'S')))
    // A scrutinee containing T is possible at an unused hole. Include
    // such calls on either side of the essential transfer as a control.
    const noisy=[[x,T(u,u)],...proof,[y,R(T(pt,pt),u)]]
    for (const calls of [proof,noisy]) {
      const {index,expression}=check(x,calls)
      assert.ok(same(index,y))
      const e=fill(expression,{d:pt})
      // Point and fresh neutral are included, along with 120 other
      // choices. In each row t stays fixed as s ranges over all inputs.
      for (const t of inputs) {
        const seen=new Set(), old=new Set(), token=new Set()
        for (const s of inputs) {
          const a=atConstants(x,s,t), b=atConstants(y,s,t)
          assert.equal(a,t)
          assert.equal(b,t)
          seen.add(name(atConstants(e,s,t)))
          old.add(name(viaFunction(a,b,false)))
          token.add(name(viaFunction(a,b,true)))
        }
        assert.equal(seen.size,inputs.length)
        assert.equal(old.size,1)
        assert.equal(token.size,1)
        observations.add(seen.size)
        negative.add(old.size)
        runs++
      }
    }
  }
  return {motives:motives.length,args:args.length,edges,strict,paths:programs.length,
          runs,positiveValues:[...observations],
          functionValues:[...negative]}
}

// One selector, no ambient variable. Restrict each cut to an occurrence
// of u=S(*,*). Reversing these edges fills one hole at a time with u.
function singlePaths(y,u) {
  const paths=new Map([[name(y),{index:y,calls:[]}]])
  for (const {index,calls} of paths.values()) for (const [m,t] of cuts(index)) {
    if (!same(t,u)) continue
    const x=nf(fill(m,{h:pt}))
    if (!paths.has(name(x))) paths.set(name(x),{index:x,calls:[[m,t],...calls]})
  }
  return paths
}
function subtrees(t,out=new Set()) {
  out.add(name(t))
  if (tree(t)) {
    subtrees(t[1],out)
    subtrees(t[2],out)
  }
  return out
}
function oneSelector(forms,bodies) {
  const u=S(pt,pt)
  let pairs=0, trials=0, contained=0, maxValues=0
  for (const y of forms) {
    const paths=singlePaths(y,u)
    assert.deepEqual(new Set(paths.keys()),new Set([...proofs(y)].map(([x])=>name(x))))
    const rows=bodies.map(op=>{
      const b=run(y,op), value=run(u,op), parts=subtrees(b)
      if (y!==pt && value!==pt) {
        // Stronger than being a pruning of a subtree.
        assert.ok(parts.has(name(value)))
        contained++
      }
      return {op,b,value,parts}
    })
    for (const {index:x,calls} of paths.values()) {
      pairs++
      assert.ok(calls.every(([,t])=>same(t,u)))
      const {index,expression}=check(x,calls)
      assert.ok(same(index,y))
      const grouped=new Map()
      for (const {op,b,value,parts} of rows) {
        const reply=run(fill(expression,{d:pt}),op)
        const predicted=calls.reduce(v=>contract(v,value),pt)
        assert.ok(same(reply,predicted))
        const k=name(b)
        if (!grouped.has(k)) grouped.set(k,new Set())
        const seen=grouped.get(k)
        seen.add(name(reply))
        assert.ok(seen.size<=parts.size)
        maxValues=Math.max(maxValues,seen.size)
        trials++
      }
    }
  }
  // Both endpoints agree even though u changes. The direct proof
  // fills the left position of S(-,u) with u.
  const x=S(pt,u), y=S(u,u)
  const {index,expression}=check(x,[[S(hole,u),u]])
  assert.ok(same(index,y))
  const read=op=>name(run(fill(expression,{d:pt}),op))
  const first=R(fresh,'b'), second=R(fresh,fresh)
  for (const op of [first,second]) {
    assert.ok(same(run(x,op),second) && same(run(y,op),second))
  }
  assert.notEqual(read(first),read(second))

  // At fixed Y_n there are n+1 possible u values. Each is a distinct
  // subtree of Y_n, and every subtree is realized. The term body for
  // each assignment is built before substituting either argument.
  const Y=[fresh], ambiguity=[]
  for (let n=0; n<=6; n++) {
    if (n>0) Y.push(R(Y[n-1],Y[n-1]))
    const values=new Set(), replies=new Set()
    for (let i=0; i<=n; i++) {
      let E=Y[i], D='b'
      for (let j=0; j<n-i; j++) [E,D]=[R(E,D),R(D,D)]
      assert.ok(same(run(u,E),Y[i]))
      assert.ok(same(run(x,E),Y[n]) && same(run(y,E),Y[n]))
      values.add(name(run(u,E)))
      replies.add(read(E))
    }
    assert.deepEqual(values,subtrees(Y[n]))
    assert.equal(replies.size,n+1)
    ambiguity.push(replies.size)
  }
  return {pairs,trials,contained,maxValues,ambiguity}
}

// Recover substitution by the tagged neutral on normal answers.
// An external decoder can do this even though no Unit body is an inverse.
function changeOfName() {
  const terms0=terms([pt,fresh],[R],4)
  const tag=R(pt,fresh)
  const unpack=t=>!tree(t)?t:t[2]===fresh?fresh:contract(unpack(t[1]),unpack(t[2]))
  const images=terms0.map(t=>nf(fill(t,{w:tag})))
  for (const [i,t] of images.entries()) assert.ok(same(terms0[i],unpack(t)))
  assert.ok(!images.includes(fresh))
  let split=0
  for (const a of terms0) for (const b of terms0) if (nf(fill(a,{w:b}))===fresh) {
    assert.equal(a,fresh)
    assert.equal(b,fresh)
    split++
  }
  return {normal:terms0.length,images:new Set(images.map(name)).size,split}
}

export function checkObservation() {
  const forms=terms([pt],[R,S],4)
  const bodies=terms([pt,fresh,'a','b'],[R],2)
  assert.equal(forms.length,61)
  assert.equal(bodies.length,100)
  const stats=direct(forms,bodies), relation=bridges(forms,bodies), maxDepth=deep()
  const variationCounts=variation(forms)
  assert.deepEqual(stats,{live:61,dead:39,silent:100,blocked:3050,strict:2745,ties:1708,loops:305})
  assert.deepEqual(relation,{ties:1583,strictTies:1522,defaultKeeps:3721,tokenKeeps:1,
                            allowed:61,impossible:3660,instances:372100,
                            tiedInstances:178962,changesNeutral:33782})
  assert.equal(maxDepth,256)
  assert.deepEqual(variationCounts,{pairs:118,paths:240,traces:8,inputs:122,contexts:141,readings:1128})
  const hidden=twoSelectors()
  assert.deepEqual(hidden,{motives:122,args:13,edges:1586,strict:1308,paths:3,
                           runs:732,positiveValues:[122],functionValues:[1]})
  const single=oneSelector(forms,bodies)
  assert.deepEqual(single,{pairs:258,trials:25800,contained:3660,maxValues:2,
                           ambiguity:[1,2,3,4,5,6,7]})
  const renaming=changeOfName()
  assert.deepEqual(renaming,{normal:122,images:122,split:1})
  return {forms:forms.length,stats,relation,maxDepth,variation:variationCounts,hidden,single,renaming}
}
