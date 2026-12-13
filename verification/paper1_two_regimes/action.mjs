// One-object groupoid with arrows C_n. A comparison from id to id
// is a central element, hence any residue. A finite set-valued client
// is determined by the permutation representing the generator.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i)=>i)
const gcd = (a,b) => b===0 ? a : gcd(b,a%b)
const lcm = (a,b) => a/gcd(a,b)*b

function* permutations(xs,n=xs.length) {
  if (n<=1) { yield xs; return }
  for (let i=0; i<n; i++) {
    const z=xs[n-1]
    xs[n-1]=xs[i]; xs[i]=z
    yield* permutations(xs,n-1)
    xs[i]=xs[n-1]; xs[n-1]=z
  }
}

function lengthOfCycles(p) {
  const used = new Set(), ds = []
  for (let i=0; i<p.length; i++) {
    if (used.has(i)) continue
    let x=i, d=0
    do {
      assert.ok(!used.has(x))
      used.add(x)
      x=p[x]
      d++
    } while (x!==i)
    ds.push(d)
  }
  return ds
}

// Count the same actions independently by choosing the cycle through
// one distinguished point and then acting on the remaining points.
const counts = new Map()
function actions(n,m) {
  if (m===0) return 1
  const key = n+','+m
  if (counts.has(key)) return counts.get(key)
  let total=0, options=1
  for (let d=1; d<=m; d++) {
    if (n%d===0) total += options * actions(n,m-d)
    options *= m-d
  }
  counts.set(key,total)
  return total
}

// Generalized beta choices fixed under invertible recodings, or
// (separately) required to be preserved by all endomorphisms.
function policy(n) {
  const xs=range(n), units=xs.filter(k=>gcd(n,k)===1)
  const fixed = maps => xs.filter(b=>maps.every(k=>(k*b)%n===b))
  const invariant=fixed(units)
  assert.deepEqual(invariant,n%2===0 ? [0,n/2] : [0])
  assert.deepEqual(fixed(xs),[0])
  return {n,units,invariant,maxOldOrder:1,rows:[]}
}

const systems=range(16).map(i=>policy(i+1))
let examined=0, valid=0, separates=0, fixedDomainTests=0
for (let size=1; size<=8; size++) {
  const xs=range(size)
  for (const s of systems) s.rows.push({size,valid:0,separates:0})
  for (const p of permutations(xs.slice())) {
    examined++
    const ds=lengthOfCycles(p)
    const order=ds.reduce(lcm,1)
    // Compute the actual action of all candidate arrows by composition.
    const powers=[xs]
    for (let i=1; i<=16; i++) powers.push(powers.at(-1).map(x=>p[x]))
    for (const s of systems) {
      const row=s.rows.at(-1), {n}=s
      const ok=powers[n].every((x,i)=>x===i)
      assert.equal(ok,n%order===0)
      if (!ok) continue
      row.valid++
      valid++
      s.maxOldOrder=lcm(s.maxOldOrder,order)
      if (s.invariant.length===1) continue
      const half=powers[n/2], move=half.some((x,i)=>x!==i)
      assert.equal(move,ds.some(d=>(n/2)%d!==0))
      if (move) { row.separates++; separates++ }
      // Compare the image of id for two arrow families. With its
      // domain fixed we get postcomposition. With both ends moving
      // we get conjugation. The half-turn is its own inverse.
      for (const v of xs) {
        const frozen=half[xs[v]], diagonal=half[xs[half[v]]]
        assert.equal(frozen,half[v])
        assert.equal(diagonal,v)
        fixedDomainTests++
      }
    }
  }
  for (const s of systems) {
    const row=s.rows.at(-1), {n}=s
    assert.equal(row.valid,actions(n,size))
    const blind=n%2===0 ? actions(n/2,size) : row.valid
    assert.equal(row.valid-row.separates,blind)
    row.oldClasses=s.maxOldOrder
    const predicted=xs.map(i=>i+1).filter(d=>n%d===0).reduce(lcm,1)
    assert.equal(row.oldClasses,predicted)
    row.sameOnAllSmallerOrEqual=s.invariant.every(b=>b%row.oldClasses===0)
    assert.equal(row.sameOnAllSmallerOrEqual,s.rows.every(r=>r.separates===0))
  }
}

for (const s of systems) if (s.n%2===0) {
  const threshold=s.n & -s.n
  const found=s.rows.find(r=>r.separates>0)?.size
  assert.equal(found,threshold<=8 ? threshold : undefined)
  s.firstDetected=found ?? null
}
assert.deepEqual(systems[7].rows[6],{size:7,valid:1072,separates:0,
  oldClasses:4,sameOnAllSmallerOrEqual:true})
assert.equal(systems[7].rows[7].separates,5040)

// Reusing the same proof on two independent copies, then allowing
// recodings mixing them, is a stronger test than a single automorphism.
// In the cyclic case the invertible shear already detects every nonzero
// residue. Its inverse subtracts the second coordinate.
for (const {n,invariant} of systems) {
  for (const z of invariant) assert.equal((z+z)%n===z,z===0)
  for (const a of range(n)) for (const b of range(n))
    assert.equal(((a+b)%n+n-b)%n,a)
}

// Generalized quaternion group of order 2N. Index a+s*N encodes
// (a,s) for a modulo N and s a bit. The generators are 1 and N.
function quaternion(n) {
  const N=n/2, z=N/2, xs=range(n)
  function mul(x,y) {
    const a=x%N, s=Number(x>=N), b=y%N, t=Number(y>=N)
    return (a+(s ? -b : b)+s*t*z+N)%N+(s^t)*N
  }
  for (const a of xs) {
    assert.equal(mul(0,a),a)
    assert.equal(mul(a,0),a)
    assert.equal(new Set(xs.map(b=>mul(a,b))).size,n)
    for (const b of xs) for (const c of xs) assert.equal(mul(mul(a,b),c),mul(a,mul(b,c)))
    if (a!==0) {
      // Every nontrivial cyclic subgroup contains z. Thus a
      // stabilizer avoiding z is trivial.
      let k=a
      for (let i=1; i<n && k!==z; i++) k=mul(k,a)
      assert.equal(k,z)
    }
  }
  const center=xs.filter(a=>xs.every(b=>mul(a,b)===mul(b,a)))
  assert.deepEqual(center,[0,z])
  assert.deepEqual(xs.filter(a=>mul(a,a)===0),[0,z])
  const endos=[]
  for (const i of xs) for (const j of xs) {
    // Enumerate all possible generator images. Agreement with right
    // multiplication by both generators suffices, then test all pairs.
    const rotation=[0]
    for (let k=1; k<N; k++) rotation.push(mul(rotation[k-1],i))
    const f=rotation.concat(rotation.map(x=>mul(x,j)))
    if (!xs.every(a=>f[mul(a,1)]===mul(f[a],i) && f[mul(a,N)]===mul(f[a],j))) continue
    assert.ok(xs.every(a=>xs.every(b=>f[mul(a,b)]===mul(f[a],f[b]))))
    endos.push(f)
  }
  const onto=f=>new Set(f).size===n
  const autos=endos.filter(onto)
  assert.ok(autos.every(f=>f[z]===z))
  assert.ok(endos.filter(f=>!onto(f)).every(f=>f[z]===0 && f.every(x=>center.includes(x))))
  // A homomorphism from the square is a pair of commuting images.
  // Check every surjective output coordinate, a superset of the
  // coordinates needed for invertible changes of joint presentation.
  let pairs=0, ontoPairs=0
  for (const a of endos) for (const b of endos) {
    if (![1,N].every(x=>[1,N].every(y=>mul(a[x],b[y])===mul(b[y],a[x])))) continue
    pairs++
    if (!onto(a.flatMap(x=>b.map(y=>mul(x,y))))) continue
    ontoPairs++
    assert.notEqual(onto(a),onto(b))
    assert.equal(mul(a[z],b[z]),z)
  }
  assert.equal(ontoPairs,2*autos.length*(endos.length-autos.length))
  if (n===8) assert.deepEqual([endos.length,autos.length,ontoPairs],[28,24,192])
  const regular=xs.map(x=>mul(z,x))
  assert.ok(xs.every(x=>regular[x]!==x && regular[regular[x]]===x))
  return {n,endos:endos.length,autos:autos.length,pairs,ontoPairs,center,regular}
}

const result={examined,valid,separates,fixedDomainTests,systems,
  quaternion:[8,16,32,64].map(quaternion)}
assert.deepEqual([examined,valid,separates,fixedDomainTests],[46233,108340,43186,702664])
if (process.argv.includes('--json')) console.log(JSON.stringify(result,null,2))
else console.log('Comparison action.',examined,'permutations,',valid,
  'cyclic actions,',separates,'distinguish the two invariant computations.',
  'For order eight the first distinguishing size is',systems[7].firstDetected+'.')
