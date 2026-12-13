// Two independent checks for RoutesSeed and RoutesExchange.
// Each bit is a permutation of a two-element fiber (0 identity, 1 flip).
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i) => i)
function vectors(n, k) {
  return range(k ** n).map(i => range(n).map(j => Math.floor(i / k ** j) % k))
}
const bits = range(2)
const permutations = n => vectors(n,n).filter(v => new Set(v).size === n)

// Union equal unknowns. The symbol '-' is forced to identity whenever
// the local marks agree. Each component other than '-' has one free bit.
function equations() {
  const parent = new Map([['-','-']])
  function root(x) {
    if (!parent.has(x)) parent.set(x,x)
    if (parent.get(x) !== x) parent.set(x,root(parent.get(x)))
    return parent.get(x)
  }
  return {
    same: (x,y) => root(x) === root(y),
    merge: (x,y) => { parent.set(root(x),root(y)) },
    dimension: () => new Set([...parent.keys()].map(root)).size - 1
  }
}

function histories(n) {
  const changes = permutations(n)
  const representatives = new Map()
  const key = (w,d,x) => w.join('') + ':' + d.join('') + ':' + x
  // Quotient by simultaneous changes of seed coordinates and BOTH
  // global permutations of the marks. Evidence coordinates commute
  // automatically, since the group of bit permutations is abelian.
  function orbit(w,d,x) {
    const k = key(w,d,x)
    if (!representatives.has(k)) {
      for (const e of changes) for (const flip of bits) {
        const u = [], m = []
        w.forEach((y,j) => {u[e[j]] = e[y]; m[e[j]] = d[j] ^ flip})
        const tag = key(u,m,e[x])
        if (representatives.has(tag)) assert.equal(representatives.get(tag),k)
        representatives.set(tag,k)
      }
    }
    return representatives.get(k)
  }
  const free = equations(), coherent = equations(), stream = equations()
  const byStream = new Map(), flags = new Map()
  const rows = []
  let orbitCanDiffer = 0
  // Canonical forward-orbit code. The first repeated index fixes
  // the whole future. Complementing both colors leaves this code alone.
  function local(w,d,x) {
    if (d[x] === d[w[x]]) return '-'
    const order = []
    let y = x
    while (!order.includes(y)) {order.push(y); y=w[y]}
    return order.map(j => d[j]^d[x]).join('') + '/' + order.indexOf(y)
  }
  for (const w of vectors(n,n)) for (const d of vectors(n,2)) for (const b of range(n)) {
    const a = w[b], orbitKey = orbit(w,d,b)
    // Compare the exact criterion against labeled histories. The
    // criterion only uses marks at a,w(a) and membership in a cycle.
    const different = local(w,d,a) !== local(w,w.map(x => d[x]),b)
    let p = b, cyclic = false
    for (let i=0;i<n;i++) {p=w[p]; cyclic ||= p===b}
    assert.equal(different, d[a]!==d[w[a]] && !cyclic)
    if (different) orbitCanDiffer++
    const flag = Number(w[a] === a && d[b] !== d[a])
    if (flags.has(orbitKey)) assert.equal(flags.get(orbitKey),flag)
    flags.set(orbitKey,flag)
    const label = (m,y) => m[y] === m[w[y]] ? '-' : orbit(w,m,y)
    const s = label(d,b), l = label(d,a), r = label(w.map(x => d[x]),b)
    free.merge(s,s)
    coherent.merge(s,s)
    coherent.merge(l,r)
    // After n² pairs a pair of seed states has repeated. This
    // determines equality of whole forward streams, up to complement.
    let y = b, code = ''
    for (let i=0;i<=n*n;i++) { code += d[y] ^ d[b]; y = w[y] }
    if (!byStream.has(code)) byStream.set(code,s)
    stream.merge(s,byStream.get(code))
    rows.push({s,l,r,invertible:new Set(w).size === n})
  }
  flags.set('-',0)
  let canDiffer=0, witness=0
  for (const {s,l,r,invertible} of rows) {
    if (l !== r) canDiffer++
    if (invertible) assert.equal(l,r)
    assert.ok(coherent.same(l,r) && stream.same(l,r))
    // Execute both paths, using the common final action in each.
    for (const x of bits) {
      const outer = x ^ flags.get(l) ^ flags.get(s)
      const inner = x ^ flags.get(r) ^ flags.get(s)
      if (x === 0 && outer !== inner) witness++
    }
  }
  const f = free.dimension(), h = coherent.dimension(), k = stream.dimension()
  assert.ok(k <= h && h <= f)
  // Independent exhaustive truth tables while the full space is tiny.
  if (n <= 3) {
    const index = [...new Set(rows.map(x => x.s))].filter(x => x !== '-')
    let ok = 0
    for (let i=0;i<2**f;i++) {
      const value = x => x === '-' ? 0 : (i >> index.indexOf(x)) & 1
      if (rows.every(({l,r}) => value(l) === value(r))) ok++
    }
    assert.equal(ok, 2**h)
  }
  assert.ok(witness <= orbitCanDiffer && orbitCanDiffer <= canDiffer)
  return {n,rows:rows.length,orbits:flags.size-1,free:f,squares:h,streams:k,canDiffer,orbitCanDiffer,witness}
}

// All four edge functions on a bit, including destructive actions.
// Reversing the two spare inputs is a bijection even for a map p
// which is not. We test equivariance on the whole four-slot context.
function exchange() {
  const maps = vectors(2,2), tuples = vectors(4,2)
  const flip = (p,[x,y,u,v]) => y===p[x] ? [x,y,u,v] : [x,y,v,u]
  const same = (xs,ys) => xs.every((x,i) => x===ys[i])
  const result = {total:0,commute:0,invariant:0,hidden:0,reversible:0,agreeReversible:0}
  for (const l of maps) for (const r of maps) for (const top of maps) for (const bottom of maps) {
    result.total++
    const move = ([x,y,u,v]) => [top[x],bottom[y],bottom[u],bottom[v]]
    const commutes = bits.every(x => bottom[l[x]] === r[top[x]])
    const invariant = tuples.every(t => same(move(flip(l,t)),flip(r,move(t))))
    if (commutes) result.commute++
    if (invariant) result.invariant++
    if (invariant && !commutes) result.hidden++
    if (bottom[0]!==bottom[1]) {
      result.reversible++
      assert.equal(invariant,commutes)
      if (invariant) result.agreeReversible++
    } else assert.ok(invariant)
  }
  return result
}
const data = {histories:[1,2,3,4].map(histories),exchange:exchange()}

assert.deepEqual(data.histories, [
  {n:1, rows:2, orbits:1, free:0, squares:0, streams:0, canDiffer:0, orbitCanDiffer:0, witness:0},
  {n:2, rows:32, orbits:8, free:2, squares:2, streams:2, canDiffer:0, orbitCanDiffer:0, witness:0},
  {n:3, rows:648, orbits:57, free:18, squares:12, streams:5, canDiffer:96, orbitCanDiffer:48, witness:24},
  {n:4, rows:16384, orbits:376, free:136, squares:73, streams:12, canDiffer:3888, orbitCanDiffer:2112, witness:768}
])
assert.deepEqual(data.exchange, {total:256, commute:80, invariant:160,
  hidden:80, reversible:128, agreeReversible:32})
console.log(JSON.stringify(data,null,2))
