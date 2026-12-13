// Independent finite controls for OriginHandoff, OriginCompetition,
// OriginFuture and TwoPins. These counts do not score new operations.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i) => i)
const bits = range(2)
const slots = range(4)
const has = (mask,i) => Boolean(mask & (1 << i))

// Public pair (consumer, producer) has index 2c+p. Enumerate partitions
// by assigning class numbers in order of first occurrence.
function* partitions(prefix = [], count = 0) {
  if (prefix.length === slots.length) {
    yield prefix
    return
  }
  for (let i=0; i<=count; i++) {
    yield* partitions([...prefix,i],Math.max(i+1,count))
  }
}

function handoff() {
  let relations = 0, policies = 0, mixed = 0, forced = 0
  const joint = [], independent = []
  for (const cls of partitions()) {
    relations++
    const same = (i,j) => cls[i] === cls[j]
    const directOrbit = i => same(i,0) || same(i,3)
    const mix = slots.every(i => slots.every(j => !same(i,j) ||
      same(i,(i & 2) | (j & 1))))
    if (mix) mixed++
    const invariant = range(16).filter(mask =>
      has(mask,0) && has(mask,3) && slots.every(i => slots.every(j =>
        !same(i,j) || has(mask,i) === has(mask,j))))
    policies += invariant.length
    for (const i of slots) {
      assert.equal(invariant.every(m => has(m,i)),directOrbit(i))
    }
    if (invariant.every(m => has(m,1))) forced++
    if (same(0,3) && mix) assert.deepEqual(invariant,[15])
    // Joint recoding exchanges both labels together, independent
    // recoding can flip any subset of the two coordinates.
    if (slots.every(i => slots.every(j =>
        same(i,j) === (i===j || (i ^ j)===3)))) joint.push(...invariant)
    if (slots.every(i => slots.every(j => same(i,j)))) independent.push(...invariant)
  }
  assert.deepEqual(joint,[9,15]) // matching pairs only, or all
  assert.deepEqual(independent,[15])
  return {relations,policies,mixed,forced,joint:joint.length,independent:independent.length}
}

function pins() {
  // A comparison f sends u to u XOR f. Under changes a,b at the
  // endpoints the comparison itself must become f XOR a XOR b.
  const tables = []
  for (const mask of range(256)) {
    const allow = (x,y,f) => has(mask,4*x+2*y+f)
    let invariant = true, blind = true, available = true
    const answers = new Set()
    for (const x of bits) for (const y of bits) {
      available &&= allow(x,y,0) || allow(x,y,1)
      for (const f of bits) {
        if (allow(x,y,f)) answers.add((x ^ f) === y)
        blind &&= allow(x,y,f) === allow(x,1-y,f)
        for (const a of bits) for (const b of bits) {
          invariant &&= allow(x,y,f) === allow(x^a,y^b,f^a^b)
        }
      }
    }
    if (!invariant) continue
    for (const x of bits) for (const y of bits) for (const f of bits) {
      assert.equal(allow(x,y,f),answers.has((x ^ f) === y))
    }
    if (available && blind) assert.equal(answers.size,2)
    tables.push({available,blind,count:answers.size})
  }
  return {
    invariant:tables.length,
    available:tables.filter(t => t.available).length,
    availableBlind:tables.filter(t => t.available && t.blind).length,
    single:tables.filter(t => t.count === 1).length
  }
}

function graphs() {
  // Bit k denotes an edge in the ordered list of non-reflexive pairs.
  // For each graph, a grant may reverse one existing directed edge.
  const edges = slots.flatMap(i => slots.filter(j => i!==j).map(j => [i,j]))
  const index = (i,j) => edges.findIndex(([x,y]) => i===x && j===y)
  const transpose = edges.map(([i,j]) => 1 << index(j,i))
  const masks = range(1 << edges.length)
  const reverse = [], reach = [], size = [], components = []
  for (const mask of masks) {
    const rows = slots.map(i => 1 << i)
    const parent = slots.slice()
    const root = i => parent[i]===i ? i : root(parent[i])
    let swapped = 0, count = 0
    edges.forEach(([i,j],k) => {
      if (!has(mask,k)) return
      swapped |= transpose[k]
      count++
      rows[i] |= 1 << j
      parent[root(i)] = root(j)
    })
    reverse.push(swapped)
    size.push(count)
    components.push(edges.reduce((m,[i,j],k) =>
      root(i)===root(j) ? m | (1 << k) : m, 0))
    for (const k of slots) for (const i of slots) {
      if (has(rows[i],k)) rows[i] |= rows[k]
    }
    reach.push(edges.reduce((m,[i,j],k) => has(rows[i],j) ? m | (1 << k) : m,0))
  }
  let trials = 0, succeeds = 0
  const minimum = [0,0,0,0]
  for (const mask of masks) {
    let best = Infinity
    for (let grant=mask; ; grant=(grant-1)&mask) {
      trials++
      const reached = reach[mask | reverse[grant]]
      const covers = (reached & reverse[mask]) === reverse[mask]
      assert.equal(covers,reached === components[mask])
      if (covers) {
        succeeds++
        best = Math.min(best,size[grant])
      }
      if (!grant) break
    }
    // Reversing the edges of a spanning forest always suffices.
    assert.ok(best <= 3)
    minimum[best]++
  }
  return {graphs:masks.length,trials,succeeds,minimum}
}

const result = {handoff:handoff(),pins:pins(),graphs:graphs()}
assert.deepEqual(result,{
  handoff:{relations:15,policies:29,mixed:8,forced:8,joint:2,independent:1},
  pins:{invariant:4,available:3,availableBlind:1,single:2},
  graphs:{graphs:4096,trials:531441,succeeds:490683,minimum:[1688,1650,630,128]}
})
console.log(JSON.stringify(result))
