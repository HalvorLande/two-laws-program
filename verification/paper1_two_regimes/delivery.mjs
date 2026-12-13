// A row gives the incoming and outgoing public readings of one local
// payload. The only relation on adjacent sites is equality of readings
// on their common port. No inter-site map is an input to this program.
// Local correlations are supplied data. Enumerating every correlation
// tests consequences of these data, without selecting any one of them.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i) => i)
const permutations = xs => xs.length === 0 ? [[]] :
  xs.flatMap(x => permutations(xs.filter(y => x!==y)).map(p => [x,...p]))
const power = (n,k) => k === 0 ? [[]] :
  power(n,k-1).flatMap(w => range(n).map(i => [...w,i]))
const fact = n => n===0 ? 1 : n*fact(n-1)
const deranged = n => n<2 ? 1-n : (n-1)*(deranged(n-1)+deranged(n-2))
const choose = (n,k) => fact(n)/(fact(k)*fact(n-k))

// Each side alone must determine its own row, and their ranges agree.
// Look up each partner by equality. Compute both directions independently.
function edge(here,there) {
  function lookup(source,target) {
    const indices = new Map()
    for (const [i,value] of target.entries()) {
      assert.ok(!indices.has(value),'ambiguous port')
      indices.set(value,i)
    }
    return source.map(value => {
      assert.ok(indices.has(value),'missing reading')
      return indices.get(value)
    })
  }
  const outgoing = here.map(row => row[1])
  const incoming = there.map(row => row[0])
  const send = lookup(outgoing,incoming)
  const back = lookup(incoming,outgoing)
  send.forEach((j,i) => assert.equal(back[j],i))
  back.forEach((j,i) => assert.equal(send[j],i))
  return {send,back}
}

function cycleType(returns) {
  const seen = new Set(), sizes=[]
  for (let i=0; i<returns.length; ++i) {
    if (seen.has(i)) continue
    let j=i, len=0
    while(!seen.has(j)) { seen.add(j); ++len; j=returns[j] }
    assert.equal(j,i)
    sizes.push(len)
  }
  return sizes.sort((a,b)=>a-b).join('+')
}

// Independent brute force over assignments. Uses neither inferred
// transfers nor a recurrence seeding each subsequent site by its neighbor.
function sections(sites,assignments,n) {
  const counts = Array(n).fill(0)
  check: for (const a of assignments) {
    for (let i=0; i<sites.length; ++i) {
      const j=(i+1)%sites.length
      if (sites[i][a[i]][1] !== sites[j][a[j]][0]) continue check
    }
    counts[a[0]]++
  }
  return counts
}

// Compare two routes from site 0 to site 1, direct and via all the
// other sites. Check every source row and every resident target row.
// Signature bits say whether the respective arrival hits the target.
function inspect(sites,edges,assignments,n,signatures) {
  const witnesses=sections(sites,assignments,n)
  const returns=[]
  let fixed=0
  for (let x=0; x<n; ++x) {
    let around=x, reversed=x
    for (let i=0; i<edges.length; ++i) {
      around=edges[i].send[around]
      if(i>0) reversed=edges[edges.length-i].back[reversed]
    }
    const direct=edges[0].send[x]
    assert.equal(around===x,direct===reversed)
    assert.equal(witnesses[x],Number(around===x))
    for (let y=0; y<n; ++y)
      signatures[2*Number(direct===y)+Number(reversed===y)]++
    fixed+=Number(around===x)
    returns.push(around)
  }
  return {returns,fixed,type:cycleType(returns)}
}

// Site and edge names are fixed. Each edge can independently rename
// its keys on BOTH incident ports. Rows are resorted by incoming key.
// Traverse this action using adjacent transpositions. With a named idle
// key only the remaining keys are permuted. Orbit construction never
// consults returns to decide which neighbors to include.
function orbits(tables,n,m,idle,types) {
  const radix=tables.length
  const index = new Map(tables.map((t,i) => [String(t.map(r=>r[1])),i]))
  const moves=[]
  for (let j=Number(idle); j<n-1; ++j) {
    const rename=x => x===j ? j+1 : x===j+1 ? j : x
    const out=tables.map(t=>index.get(String(t.map(row=>rename(row[1])))))
    const incoming=tables.map(t=>index.get(String(range(n).map(x=>t[rename(x)][1]))))
    for (const a of [out,incoming]) a.forEach((b,i)=>assert.equal(a[b],i))
    moves.push({out,incoming})
  }
  const seen=new Uint8Array(types.length)
  const place=range(m).map(i=>radix**i)
  const sizes={}
  for (let seed=0; seed<types.length; ++seed) {
    if (seen[seed]) continue
    const orbit=[seed], key=types[seed]
    seen[seed]=1
    for (const id of orbit) {
      assert.equal(types[id],key)
      for (let i=0; i<m; ++i) {
        const j=(i+1)%m
        const a=Math.floor(id/place[i])%radix, b=Math.floor(id/place[j])%radix
        for (const {out,incoming} of moves) {
          const next=id+(out[a]-a)*place[i]+(incoming[b]-b)*place[j]
          if (!seen[next]) {
            seen[next]=1
            orbit.push(next)
          }
        }
      }
    }
    assert.ok(!Object.hasOwn(sizes,key),'one cycle type split into several orbits')
    sizes[key]=orbit.length
  }
  return sizes
}

// Normalize only local row names by sorting on the incoming key. Each
// outgoing column then runs through all permutations of the n labels.
// Port key names can still vary, which is why we also compute orbits.
function census(n,m,idle) {
  const digits=range(n)
  const tables=permutations(digits).filter(p=>!idle || p[0]===0)
    .map(p=>p.map((out,i)=>[i,out]))
  const size=n-Number(idle), radix=tables.length
  assert.equal(radix,fact(size))
  const edges=tables.map(l=>tables.map(r=>edge(l,r)))
  const assignments=power(n,m)
  const systems=radix**m
  const byFixed=Array(n+1).fill(0), signatures=[0,0,0,0], types=[]
  const multiplicity=new Map()
  for (let id=0; id<systems; ++id) {
    const word=range(m).map(i=>Math.floor(id/radix**i)%radix)
    const sites=word.map(i=>tables[i])
    const links=word.map((i,k)=>edges[i][word[(k+1)%m]])
    const {fixed,type,returns}=inspect(sites,links,assignments,n,signatures)
    if (idle) assert.equal(returns[0],0)
    byFixed[fixed]++
    types.push(type)
    const key=String(returns)
    multiplicity.set(key,(multiplicity.get(key)??0)+1)
  }
  // Check the census against independent finite counts. With one
  // column left unspecified there is one completion per allowed return.
  assert.equal(multiplicity.size,radix)
  for (const count of multiplicity.values()) assert.equal(count,radix**(m-1))
  let moved=0
  for (const [k,total] of byFixed.entries()) {
    const freeFixed=k-Number(idle)
    const expected=freeFixed<0 ? 0 :
      choose(size,freeFixed)*deranged(size-freeFixed)*radix**(m-1)
    assert.equal(total,expected)
    moved+=total*(n-k)
  }
  const bothHit=n*systems-moved
  assert.deepEqual(signatures,[systems*n*n-2*moved-bothHit,moved,moved,bothHit])
  const orbitSizes=orbits(tables,n,m,idle,types)
  const moving=systems-byFixed[n]
  return {n,m,idle,systems,byFixed,moving,sectionAndMotion:moving-byFixed[0],
    assignmentsChecked:systems*assignments.length,movedStarts:moved,
    routeSignatures:{missMiss:signatures[0],missHit:signatures[1],
      hitMiss:signatures[2],hitHit:signatures[3]},
    splitPairs:2*moved,orbitSizes}
}

// Without determining fields, even range agreement is weaker than a
// reversible transfer. Enumerate *all* candidate bijections as an
// independent control on binary-valued individual ports with duplicates.
function weak(n) {
  const values=power(2,n), maps=permutations(range(n))
  const tally={n,mismatch:0,unequalMultiplicity:0,unique:0,ambiguous:0}
  for (const left of values) for (const right of values) {
    const count=maps.filter(p=>left.every((v,i)=>v===right[p[i]])).length
    const a=left.filter(v=>v===0).length, b=right.filter(v=>v===0).length
    assert.equal(count,a===b ? fact(a)*fact(n-a) : 0)
    const same=[0,1].every(v=>left.includes(v)===right.includes(v))
    if (!same) tally.mismatch++
    else if (!count) tally.unequalMultiplicity++
    else if (count===1) tally.unique++
    else tally.ambiguous++
  }
  return tally
}

// Same local rule at every site. Each active row uses both old
// records once. Matching is by equality of one shared coordinate.
function example() {
  const labels=['idle','earlier','later']
  const straight=labels.map(a=>[a,a])
  const crossed=[['idle','idle'],['earlier','later'],['later','earlier']]
  const tables=[crossed,crossed,crossed]
  const links=tables.map((t,i)=>edge(t,tables[(i+1)%tables.length]))
  const assignments=power(3,3), signatures=[0,0,0,0]
  const {returns,fixed}=inspect(tables,links,assignments,3,signatures)
  assert.equal(fixed,1)
  assert.deepEqual(returns,[0,2,1])
  // Reordering rows at just the middle site does not change the return.
  const reordered=[crossed,crossed.toReversed(),crossed]
  const rematched=reordered.map((t,i)=>edge(t,reordered[(i+1)%3]))
  assert.deepEqual(inspect(reordered,rematched,assignments,3,[0,0,0,0]).returns,returns)
  // Reversing at two sites instead cancels. All rows extend globally.
  const pair=[straight,crossed,crossed]
  const two=pair.map((t,i)=>edge(t,pair[(i+1)%3]))
  assert.equal(inspect(pair,two,assignments,3,[0,0,0,0]).fixed,3)
  assert.throws(()=>edge(straight,[['idle','a'],['idle','b']]),/ambiguous/)
  assert.throws(()=>edge(straight,[['idle','a']]),/missing/)
  return {tables,returnRows:returns.map(i=>tables[0][i]),globalSections:fixed}
}

// Separate experiment on the entire domain A x A, INCLUDING equal inputs.
// A lossless F(a,b)=(b,p_b(a)) has one permutation p_b per b.
// Reconstruct the old first input from the two output positions. Test
// all permutations, then all endomorphisms on the survivors.
function readbacks(n) {
  const xs=range(n), perms=permutations(xs), functions=power(n,n)
  const total=perms.length**n, examples=[]
  const commutes=(p,h)=>xs.every(b=>xs.every(a=>h[p[b][a]]===p[h[b]][h[a]]))
  for (let id=0; id<total; ++id) {
    const p=xs.map(b=>perms[Math.floor(id/perms.length**b)%perms.length])
    if (!perms.every(h=>commutes(p,h))) continue
    const decode=p.map(row=>xs.map(c=>row.indexOf(c)))
    assert.ok(perms.every(h=>commutes(decode,h)))
    const uniform=functions.every(h=>commutes(decode,h))
    const swap=p.every(row=>row.every((v,i)=>v===i))
    assert.equal(uniform,swap)
    const returns=xs.flatMap(a=>xs.map(b=>{
      let u=a,v=b
      for(let i=0;i<3;i++) [u,v]=[v,p[v][u]]
      return u===a && v===b
    }))
    examples.push({p,decode,uniform,swap,fixedAfterThree:returns.filter(Boolean).length})
  }
  assert.equal(examples.length,[0,1,2,2,1][n])
  assert.equal(examples.filter(t=>t.uniform).length,1)
  if (n===3) assert.equal(examples.find(t=>!t.swap).fixedAfterThree,9)
  return {n,total,examples}
}

const slots=[1,2,3,4].map(readbacks)
const witness=example()
const rows=[]
for (const m of [3,4]) for (const n of [1,2,3,4]) {
  const unrestricted=census(n,m,false), anchored=census(n,m,true)
  // The idle cases are subsets of the unrestricted cases.
  assert.equal(anchored.byFixed[0],0)
  if (n<=2) assert.equal(anchored.moving,0)
  if (n===3) assert.equal(anchored.moving,anchored.systems/2)
  if (n===4) assert.equal(Object.keys(unrestricted.orbitSizes).length,5)
  rows.push(unrestricted,anchored)
}
const controls=[1,2,3,4].map(weak)
assert.ok(controls[2].unequalMultiplicity>0 && controls[2].ambiguous>0)
const sum = field => rows.filter(r=>!r.idle).reduce((total,r)=>total+r[field],0)
const totals = Object.fromEntries(['systems','moving','sectionAndMotion',
  'assignmentsChecked','movedStarts','splitPairs'].map(f=>[f,sum(f)]))
assert.deepEqual(totals,{systems:347138,moving:332472,sectionAndMotion:202356,
  assignmentsChecked:85930522,movedStarts:1039848,splitPairs:2079696})
assert.deepEqual(rows.find(r=>r.n===3 && r.m===3 && r.idle).byFixed,[0,4,0,4])
assert.deepEqual(rows.find(r=>r.n===4 && r.m===3 && !r.idle).byFixed,[5184,4608,3456,0,576])
if (process.argv.includes('--json')) console.log(JSON.stringify({totals,rows,witness,controls,slots},null,2))
else console.log('Delivery through shared readings on triangles and squares. Checked',
  totals.systems,'normalized systems and',totals.assignmentsChecked,'assignments.',
  totals.moving,'systems have motion,',totals.sectionAndMotion,'also have sections.',
  'Checked',slots.reduce((s,v)=>s+v.total,0),'lossless two-slot updates.')
