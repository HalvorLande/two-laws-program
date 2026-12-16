// Independent finite checks of the two-index models. Code 0 has no
// inhabitants and code 1 has both. Tables use lexicographic input order.
import assert from 'node:assert/strict'

const range = n => Array.from({length:n}, (_,i) => i)
function monotone(n) {
  const inputs = range(1 << n)
  return range(1 << inputs.length).map(mask => inputs.map(i => mask >> i & 1))
    .filter(f => inputs.every(i => inputs.every(j => (i & j) !== i || f[i] <= f[j])))
}

export function checkPointReturn() {
  const unary = monotone(1), binary = monotone(2), ternary = monotone(3)
  assert.deepEqual([unary.length,binary.length,ternary.length],[3,6,20])
  // Close every ternary table under all triples of ternary substitutions.
  const legal = new Set(ternary.map(f => f.join('')))
  let substitutions = 0
  for (const f of ternary) for (const a of ternary)
    for (const b of ternary) for (const c of ternary) {
      assert(legal.has(a.map((v,i) => f[4*v + 2*b[i] + c[i]]).join('')))
      substitutions++
    }

  const rules = binary.filter(r => r[0] === 0 && r[2] === 1)
  assert.deepEqual(rules, [[0,0,1,1],[0,1,1,1]])
  const eta = rules.map(r => {
    let to = true, from = true
    for (const f of unary) for (const q of binary) for (const x of [0,1]) {
      const own = q[2*x + f[x]], rebuilt = q[2*x + r[2*f[0]+x]]
      to &&= own <= rebuilt
      from &&= rebuilt <= own
    }
    return {to,from}
  })
  assert.deepEqual(eta,[{to:false,from:true},{to:true,from:false}])
  assert(unary.some(p => p[1] && !p[0]))

  // Each leaf is either the point or x. Generate the children through
  // height three, then stream the roots. Never deduplicate trees.
  const leaves = [0,1]
  let children = leaves
  for (let h=1; h<=3; h++)
    children = leaves.concat(children.flatMap(a => children.map(b => [a,b])))
  const value = (r,t) => Array.isArray(t) ? r[2*value(r,t[0])+value(r,t[1])] : t
  const ground = t => Array.isArray(t) ? ground(t[0]) && ground(t[1]) : t === 0
  const seed = t => Array.isArray(t) ? seed(t[0]) : t
  const counts = [0,0,0]
  function check(t) {
    const [lower,upper] = rules.map(r => value(r,t))
    assert.equal(upper === 0,ground(t))
    assert.equal(lower,seed(t))
    counts[lower+upper]++
  }
  leaves.forEach(check)
  for (const a of children) for (const b of children) check([a,b])
  assert.equal(counts[0],677)
  assert.equal(counts[2],1045459)
  assert.equal(counts.reduce((a,b) => a+b),2090918)

  // Even an unrestricted two-tag reader has only two rows. Require
  // both constant answers (an early b) and identity (a later a).
  const works = rows => unary.every(f => rows.some(g => f.every((v,i) => v === g[i])))
  for (const n of range(16)) {
    const bits = range(4).map(i => n >> i & 1)
    assert(!works([bits.slice(0,2),bits.slice(2)]))
  }
  assert(works([[0,0],[0,1],[1,1]]))
  return {substitutions,eta,ground:counts[0],pointSeedOpen:counts[1],variableSeed:counts[2]}
}
