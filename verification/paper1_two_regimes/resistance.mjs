// Independent finite model. Three actors A, B, C run the same protocol on
// the links AB, BC, CA. A link's twist t translates a bit x to x XOR t in
// either direction. Each actor sees only the records on its incident links.
// Commitments concern individual links. No global section is assumed.
import assert from 'node:assert/strict'

const bits = [0,1], triangle = [0,1,2]
const triples = xs => xs.flatMap(a => xs.flatMap(b => xs.map(c => [a,b,c])))
const labels = triples(bits)
const parity = ([a,b,c]) => a ^ b ^ c
const factorial = n => n === 0 ? 1 : n * factorial(n-1)

// A record is blank, a permanent claim, or that same claim sealed.
// The independent control removes both cross-actor gates.
const blank = '-', seal = 'seal'
const value = r => r === blank ? null : Number(r[0])
function menu(own, peer, twist, coupled) {
  if (own === blank)
    return coupled && peer !== blank ? [value(peer) ^ twist] : bits
  if (own.endsWith('!') || (coupled && peer === blank)) return []
  return [seal]
}

function moves(pair, twist, coupled) {
  return bits.flatMap(i => {
    const [x,y] = [pair[i],pair[1-i]]
    const other = r => menu(y,r,twist,coupled)
    return menu(x,y,twist,coupled).map(action => {
      const record = action === seal ? x + '!' : String(action)
      const lost = other(x).filter(a => !other(record).includes(a))
      const gained = other(record).filter(a => !other(x).includes(a))
      if (coupled && action !== seal) {
        // A counterfactual claim of the opposite bit would reverse
        // the choice left to an uncommitted peer.
        if (y === blank) {
          assert.deepEqual(lost, [1 ^ twist ^ action])
          assert.deepEqual(other(String(1-action)), lost)
        } else {
          assert.deepEqual(gained, [seal])
        }
      } else assert.equal(lost.length + gained.length, 0)
      return {i,action,to:pair.with(i,record),lost:lost.length,gained:gained.length}
    })
  })
}

// Nodes summarize accumulated records. Different action orders count as
// different histories even when their records agree. Every edge raises rank.
function link(twist, coupled) {
  const graph = new Map()
  function visit(pair) {
    const key = pair.join(',')
    if (graph.has(key)) return graph.get(key)
    const [x,y] = pair
    if (coupled && !pair.includes(blank)) assert.equal(value(x) ^ twist, value(y))
    const out = moves(pair,twist,coupled)
    const rank = p => p.reduce((n,r) => n + (r === blank ? 0 : r.length),0)
    assert.equal(!out.length, rank(pair) === 4)
    for (const {to} of out) {
      assert.equal(rank(to), rank(pair)+1)
      assert.ok(pair.every((r,i) => r === blank || to[i].startsWith(r)))
    }
    const histories = out.length ? out.reduce((n,m) => n + visit(m.to).histories,0) : 1
    const node = {pair,out,histories,choices:bits.map(i => out.filter(m => m.i === i).length)}
    graph.set(key,node)
    return node
  }
  visit([blank,blank])
  return graph
}

// Check the whole one-step relation, including rejected offers, under
// every pair of bit frames and either orientation. These local squares
// compose for every simultaneous relabeling around the triangle.
function recoding(graphs, t, f, g, reverse) {
  const orient = xs => reverse ? xs.toReversed() : xs
  const recode = pair => orient(pair.map((r,i) =>
    r === blank ? r : String(value(r) ^ [f,g][i]) + r.slice(1)))
  for (const {pair,out} of graphs[t].values()) {
    const target = graphs[t ^ f ^ g].get(recode(pair).join(','))
    assert.equal(target.out.length, out.length)
    for (const m of out) {
      const a = m.action === seal ? seal : m.action ^ [f,g][m.i]
      const translated = target.out.find(n => n.i === (m.i ^ reverse) && n.action === a)
      assert.deepEqual(translated.to, recode(m.to))
    }
  }
}

function census(graphs, twists) {
  const [ab,bc,ca] = twists.map(t => graphs[t])
  const result = {states:0, steps:0, restrict:0, enable:0, distinct:0, terminal:0, histories:0}
  const views = triangle.map(() => new Map())
  // Every combination is reachable by concatenating its three local runs.
  for (const a of ab.values()) for (const b of bc.values()) for (const c of ca.values()) {
    const links = [a,b,c]
    const choices = triangle.map(i => {
      const right = links[i], left = links[(i+2)%3]
      const view = left.pair.join(',') + '/' + right.pair.join(',')
      views[i].set(view,(views[i].get(view) ?? 0)+1)
      return right.choices[0] + left.choices[1]
    })
    result.states++
    if (new Set(choices).size === 3) result.distinct++
    if (choices.every(n => !n)) result.terminal++
    for (const {out} of links) for (const m of out) {
      result.steps++
      result.restrict += m.lost
      result.enable += m.gained
    }
  }
  // Each view leaves the opposite link completely undetermined.
  for (const v of views) assert.deepEqual(new Set(v.values()), new Set([ab.size]))
  // Each local execution has exactly four steps. Interleave the three words.
  const shuffles = factorial(12) / factorial(4)**3
  result.histories = shuffles * [ab,bc,ca].reduce((n,g) => n*g.get('-,-').histories,1)
  return result
}

// Stronger control: a single bit per vertex must translate on ALL links.
// This couples the two ports of each actor even though the protocol doesn't.
function sections(t) {
  return labels.filter(v => triangle.every(i => (v[i] ^ t[i]) === v[(i+1)%3])).length
}

const results = []
for (const coupled of [false,true]) {
  const graphs = bits.map(t => link(t,coupled))
  for (const t of bits) for (const [f,g,r] of labels) recoding(graphs,t,f,g,r)
  for (const motion of bits) {
    const cases = labels.filter(t => parity(t) === motion)
    const runs = cases.map(t => {
      // Both protocols permit a read-only round trip of an actual bit.
      for (const x of bits) assert.equal(t.reduce((y,z) => y ^ z,x),x ^ motion)
      const orbit = labels.map(frame => t.map((x,i) => x ^ frame[i] ^ frame[(i+1)%3]))
      assert.deepEqual(new Set(orbit.map(String)),new Set(cases.map(String)))
      assert.equal(sections(t), motion ? 0 : 2)
      return census(graphs,t)
    })
    for (const row of runs) assert.deepEqual(row,runs[0])
    // One blank pair, four one-sided claims, eight matching pairs in
    // the coupled case. The independent case has five states per port.
    // Per coupled link either end can start and either can seal first.
    assert.equal(runs[0].states, coupled ? 13**3 : 5**6)
    // A coupled link has four first claims, four replies, four first
    // seals and four final seals. An independent port has four edges
    // (two claims and two seals) for each setting of the other ports.
    assert.equal(runs[0].steps, coupled ? 3*16*13**2 : 6*4*5**5)
    assert.equal(runs[0].terminal, coupled ? 2**3 : 2**6)
    assert.equal(runs[0].histories, coupled ? factorial(12)/3**3 : factorial(12))
    assert.equal(runs[0].restrict, coupled ? 3*4*13**2 : 0)
    assert.equal(runs[0].enable, runs[0].restrict)
    assert.equal(runs[0].distinct, coupled ? 672 : 5856)
    results.push({coupled,motion,assignments:cases.length,sections:sections(cases[0]),...runs[0]})
  }
}

// Flat frame 000. A's first claim rules out B's opposite proposal.
// B's agreeing response then enables A to seal. C sees no change.
function trace() {
  let ab = [blank,blank]
  const log = []
  for (const [i,action] of [[0,0],[1,1],[1,0],[0,seal]]) {
    const event = moves(ab,0,true).find(m => m.i === i && m.action === action)
    if (event) ab = event.to
    const choices = bits.map(j => 2 + menu(ab[j],ab[1-j],0,true).length)
    log.push({actor:'AB'[i],action,accepted:!!event,ab,choices:[...choices,4]})
  }
  assert.deepEqual(log.map(m => m.accepted), [true,false,true,true])
  assert.deepEqual(log.map(m => m.choices), [[2,3,4],[2,3,4],[3,3,4],[2,3,4]])
  return log
}

const flatTrace = trace()
if (process.argv.includes('--json')) console.log(JSON.stringify({results,flatTrace},null,2))
else {
  console.log('Triangle resistance. Counts per assignment. Motion 1 means a flip around the cycle.')
  console.table(results)
  console.log('Flat example on AB with BC and CA still blank. Choices count all enabled acts per actor.')
  console.table(flatTrace)
}
