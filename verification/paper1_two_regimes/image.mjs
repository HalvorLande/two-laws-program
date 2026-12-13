// Independent finite diagnostic for Wall1.ImageUnit and ImageFamily.
// Prefix strings are trees. Substitution is simultaneous. The stack
// normalizer reduces only r b * = b, never an open argument by eta.
import assert from 'node:assert/strict'

const names = ['x', 'y', 'z']
const bySize = [['*', ...names]]
for (let size = 1; size <= 2; size++) {
  const layer = []
  for (let i = 0; i < size; i++) {
    for (const b of bySize[i]) for (const t of bySize[size - 1 - i]) {
      if (t !== '*') layer.push('r' + b + t)
    }
  }
  bySize.push(layer)
}
const terms = bySize.flat()
assert.equal(new Set(terms).size, 100)

function normalize(text) {
  const stack = []
  for (let i = text.length - 1; i >= 0; i--) {
    if (text[i] !== 'r') stack.push(text[i])
    else {
      const b = stack.pop(), t = stack.pop()
      if (b === undefined || t === undefined) throw Error('truncated term')
      stack.push(t === '*' ? b : 'r' + b + t)
    }
  }
  if (stack.length !== 1) throw Error('trailing terms')
  return stack[0]
}

const raw = (n, t) => t.replace(/[xyz]/g, x => n[x])
const sub = (n, t) => normalize(raw(n, t))
const env = f => Object.fromEntries(names.map(x => [x, f(x)]))
const same = (n, m) => names.every(x => n[x] === m[x])
const square = n => env(x => sub(n, n[x]))

function split(n) {
  const prune = env(x => n[x] === '*' ? '*' : x)
  const keep = names.filter(x => sub(prune, n[x]) === x)
  const pick = env(x => keep.includes(x) ? x : '*')
  const p = env(x => sub(pick, n[x]))
  const j = Object.fromEntries(keep.map(x => [x, n[x]]))
  for (const x of names) {
    for (const a of p[x]) if (names.includes(a)) assert.ok(keep.includes(a))
    assert.equal(sub(j, p[x]), n[x])
    assert.equal(sub(p, n[x]), p[x])
  }
  for (const k of keep) assert.equal(sub(p, j[k]), k)
  return keep
}

const permutations = []
for (const x of names) for (const y of names) for (const z of names) {
  if (new Set([x, y, z]).size === 3) permutations.push({x, y, z})
}
const stats = {total: 0, idempotents: 0, ranks: [0, 0, 0, 0],
  needsBeta: 0, missedByLiteralFixedNames: 0}
for (const x of terms) for (const y of terms) for (const z of terms) {
  const n = {x, y, z}
  stats.total++
  if (!names.every(a => sub(n, n[a]) === n[a])) continue
  stats.idempotents++
  const keep = split(n)
  stats.ranks[keep.length]++
  if (names.some(a => raw(n, n[a]) !== n[a])) stats.needsBeta++
  if (keep.some(a => n[a] !== a)) stats.missedByLiteralFixedNames++
  for (const perm of permutations) {
    const m = Object.fromEntries(names.map(a => [perm[a], sub(perm, n[a])]))
    assert.ok(same(square(m), m))
    assert.deepEqual(split(m), keep.map(a => perm[a]).sort())
  }
}

// A surviving coordinate need not occur as a literally fixed name.
assert.deepEqual(split({x: 'rxy', y: '*', z: 'rxy'}), ['x'])
// Merely selecting plausible coordinates does not prove idempotence.
const bad = {x: 'rxy', y: 'y', z: '*'}
assert.ok(!same(square(bad), bad))

// z is the formal argument of F, with x and y held fixed.
const pointed = terms.filter(z => sub({x:'x', y:'y', z:'*'}, z) === '*')
const forms = pointed.filter(z => sub({x:'x', y:'y', z}, z) === z)
assert.deepEqual(forms, ['*', 'z'])
assert.deepEqual(stats, {total: 1_000_000, idempotents: 557,
  ranks: [1, 366, 189, 1], needsBeta: 138, missedByLiteralFixedNames: 138})
assert.equal(pointed.length, 10)
console.log('Unit substitution image census', stats, {pointed: pointed.length, forms})
