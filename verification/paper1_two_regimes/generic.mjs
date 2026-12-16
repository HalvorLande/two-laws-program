// Opaque R. Codes use prefix order, so equality is literal tree equality.
// Observing g[t] substitutes the index t into a hidden future family Q(g(u)).
// Replacing the free argument of t instead produces t[g].
import assert from 'node:assert/strict'

const point=0, hole=1
function trees(depth) {
  const code=['*','u'], arity=[0,1], a=[], b=[]
  let lower=0
  for (let d=1; d<=depth; d++) {
    const n=code.length
    for (let i=0; i<n; i++) for (let j=0; j<n; j++) {
      if (i<lower && j<lower) continue
      const id=code.length
      a[id]=i
      b[id]=j
      code.push('R'+code[i]+code[j])
      arity.push(arity[i]+arity[j])
    }
    lower=n
  }
  return {code,arity,a,b}
}

const totals=()=>({pairs:0,both:0,leftOnly:0,rightOnly:0,neither:0,reissue:0})
function count(row,bits,ok) {
  row.pairs++
  if (bits===3) row.both++
  else if (bits===1) row.leftOnly++
  else if (bits===2) row.rightOnly++
  else row.neither++
  if (ok) row.reissue++
}

// Keep the image of the point as an independent anchor, g[t[*]].
// Compile a second, structural evaluator for this four-parameter sweep.
function anchors() {
  const depth=2, {code,arity,a,b}=trees(depth), n=code.length
  const table=[]
  function fork(x,y) {
    const row=table[x]??=new Map()
    if (!row.has(y)) {
      row.set(y,a.length)
      a.push(x)
      b.push(y)
    }
    return row.get(y)
  }
  for (let i=2; i<n; i++) (table[a[i]]??=new Map()).set(b[i],i)
  function plug(g,x) {
    if (g===point) return point
    if (g===hole) return x
    return fork(plug(a[g],x),plug(b[g],x))
  }
  const base=code.map((_,g)=>code.map((_,x)=>plug(g,x)))
  const nested=base.map(row=>code.map((_,g)=>row.map(x=>plug(g,x))))
  let pairs=0, trials=0, ambiguousWithout=0, anchoredObservations=0
  for (let t=0; t<n; t++) if (arity[t]) {
    const pin=base[t][point], path=[]
    for (let x=t; x!==hole;) {
      const child=arity[a[x]]?a:b
      path.push(child)
      x=child[x]
    }
    for (let s=0; s<n; s++) if (base[s][point]===pin) {
      pairs++
      function decode(anchor,z) {
        // The special case also covers a ground subtree literally equal
        // to pin. Then the extracted subtree is * and s[*]=pin.
        if (anchor===pin) {
          for (const child of path) z=child[z]
          return plug(s,z)
        }
        if (anchor===point) return point
        return fork(decode(a[anchor],a[z]),decode(b[anchor],b[z]))
      }
      const plain=new Map(), seen=new Map()
      let ambiguous=false
      for (let g=0; g<n; g++) for (let x=0; x<n; x++) {
        const anchor=nested[t][g][point], z=nested[t][g][x], goal=nested[s][g][x]
        assert.equal(decode(anchor,z),goal)
        if (!seen.has(anchor)) seen.set(anchor,new Map())
        const row=seen.get(anchor)
        if (row.has(z)) assert.equal(row.get(z),goal)
        else {row.set(z,goal);anchoredObservations++}
        if (plain.has(z) && plain.get(z)!==goal) ambiguous=true
        plain.set(z,goal)
        trials++
      }
      assert.equal(ambiguous,t!==s)
      ambiguousWithout+=ambiguous
    }
  }
  return {depth,pairs,trials,anchoredObservations,ambiguousWithout}
}

export function checkGeneric() {
  const depth=3, {code,arity,a,b}=trees(depth), n=code.length
  const ids=new Map(code.map((c,i)=>[c,i]))
  assert.equal(ids.size,n)
  const live=arity.filter(Boolean).length
  const flags=new Uint8Array(n*n), pinned=new Uint16Array(n)
  const classes=new Map(), kernels=[], column=[], outputs=[], counts=new Uint16Array(n)
  let decoded=0, collisions=0
  for (let t=0; t<n; t++) {
    // Enumerate g[t] literally, even when the result exceeds depth three.
    // Store the first g for each observation. This is the bounded decoder.
    const first=new Map(), kernel=[]
    outputs[point]='*'
    outputs[hole]=code[t]
    for (let g=0; g<n; g++) {
      if (g>hole) outputs[g]='R'+outputs[a[g]]+outputs[b[g]]
      const z=outputs[g], s=ids.get(z)
      if (s!==undefined) {
        flags[t*n+s]|=1 // s=g[t]
        flags[g*n+s]|=2 // s=g[t] read as an argument change for g
      }
      if (!first.has(z)) first.set(z,g)
      kernel.push(first.get(z))
      if (t===point) pinned[g]=s
    }
    counts[t]=first.size
    const key=kernel.join(',')
    if (!classes.has(key)) {
      classes.set(key,kernels.length)
      kernels.push(kernel)
    }
    column.push(classes.get(key))
    if (arity[t]) {
      for (let g=0; g<n; g++) {
        assert.equal(kernel[g],g)
        decoded++
      }
    } else {
      // g=hole and g=the constant t agree here; at any s they give s and t.
      assert.equal(outputs[hole],outputs[t])
      collisions++
    }
  }

  // Compare all actual partitions. Each observation is labelled by its first
  // producer. Reissue works if the target agrees at every such representative.
  const allows=kernels.map(k=>kernels.map(h=>k.every((r,g)=>h[r]===h[g])))

  // Independent decisions. Building from copies of t permits a cut at any
  // matching subtree. Filling t instead must use one common value at all holes.
  function build(t,s) {
    return s===t || s===point || (s>hole && build(t,a[s]) && build(t,b[s]))
  }
  function fill(t,s) {
    let value
    function matches(x,y) {
      if (x===point) return y===point
      if (x===hole) {
        if (value===undefined) value=y
        return y===value
      }
      return y>hole && matches(a[x],a[y]) && matches(b[x],b[y])
    }
    return matches(t,s)
  }
  // Two hidden choices, family g and fresh argument a, give g[t[a]].
  // At a fixed ground argument r compare (g=u,a=r) with constant g=t[r].
  const doubled=code.map(c=>c.replaceAll('u','R**'))
  // Use only live g and a instead. For live t compare (g=t[c],a=u)
  // with (g=u,a=c[t]). Both inputs are t[c[t]]. Answers are t[c[s]]
  // and s[c[t]]. The auxiliary context c puts its hole on one side.
  function sameAnswer(t,s,side) {
    const x=code[t], y=code[s]
    if (x.length+arity[t]*(y.length+1)!==y.length+arity[s]*(x.length+1)) return false
    return side ? x.replaceAll('u','R*'+y)===y.replaceAll('u','R*'+x)
                : x.replaceAll('u','R'+y+'*')===y.replaceAll('u','R'+x+'*')
  }
  const mixed={point:0,doublePoint:0,bothGround:0,leftHole:0,rightHole:0,bothLive:0}
  const all=totals(), sameMethod=totals(), sameArity=totals(), livePairs=totals(), groundFirst=totals()
  for (let t=0; t<n; t++) for (let s=0; s<n; s++) {
    const bits=flags[t*n+s]
    assert.equal(!!(bits&1),build(t,s))
    assert.equal(!!(bits&2),fill(t,s))
    // If the first column was injective, decoding g and evaluating at s works.
    // Otherwise check the two explicit compatible histories in that column.
    const ok=allows[column[t]][column[s]]
    assert.equal(ok,!!arity[t] || s===t)
    count(all,bits,ok)
    if (!arity[t]) count(groundFirst,bits,ok)
    if (arity[t] && arity[s]) count(livePairs,bits,ok)
    if (arity[t]===arity[s]) count(sameArity,bits,ok)
    const pin=pinned[t]===pinned[s], double=doubled[t]===doubled[s]
    mixed.point+=pin
    mixed.doublePoint+=double
    mixed.bothGround+=pin && double
    assert.equal(pin && double,t===s)
    // Ground t instead admits g=R(t,u) and h=R(u,t), both live.
    // Both inputs equal R(t,t) but the two outputs agree only for t=s.
    const tie=!arity[t] && 'R'+code[t]+code[s]==='R'+code[s]+code[t]
    const l=arity[t]?sameAnswer(t,s,false):tie
    const r=arity[t]?sameAnswer(t,s,true):tie
    mixed.leftHole+=l
    mixed.rightHole+=r
    mixed.bothLive+=l && r
    assert.equal(l && r,t===s)
    if (pin) {
      assert.equal(l || r,t===s)
      assert.equal(bits,s===t || s===pinned[t] ? 3 : 0)
      count(sameMethod,bits,ok)
    }
  }

  const t=ids.get('R*u'), s=ids.get('Ruu')
  assert.equal(pinned[t],pinned[s])
  assert.equal(flags[t*n+s],0)
  assert.equal(flags[s*n+t],0)
  assert.equal(counts[t],n)
  assert.equal(counts[s],n)
  const left=ids.get('RR*uR*u'), right=ids.get('R*Ruu')
  assert.equal(flags[t*n+left],1)
  assert.equal(flags[t*n+right],2)
  const anchor=anchors()
  assert.deepEqual([n,live,kernels.length,decoded,collisions],[1446,1420,27,2053320,26])
  assert.deepEqual(all,{pairs:2090916,both:4462,leftOnly:36580,rightOnly:584,neither:2049290,reissue:2053346})
  assert.deepEqual(sameMethod,{pairs:163220,both:2866,leftOnly:0,rightOnly:0,neither:160354,reissue:161800})
  assert.deepEqual(livePairs,{pairs:2016400,both:2862,leftOnly:584,rightOnly:584,neither:2012370,reissue:2016400})
  assert.deepEqual(mixed,{point:163220,doublePoint:4628,bothGround:1446,leftHole:1462,rightHole:1462,bothLive:1446})
  assert.deepEqual(anchor,{depth:2,pairs:366,trials:528504,anchoredObservations:460232,ambiguousWithout:333})
  return {depth,trees:n,live,ground:n-live,kernels:kernels.length,decoded,collisions,mixed,anchors:anchor,
          all,sameMethod,sameArity,livePairs,groundFirst}
}
