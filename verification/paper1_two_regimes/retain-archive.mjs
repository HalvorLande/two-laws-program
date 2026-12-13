// V22 supplied contract variants. Both generators have accepted EQ21
// certificates. Their payload actions and the additional swap permission
// are hypotheses of this archive, not new public B3 events.
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {readFileSync} from 'node:fs'
import {resolve} from 'node:path'
import {isDeepStrictEqual as same} from 'node:util'

const [repository] = process.argv.slice(2)
assert.ok(repository, 'Pass the path to atomic-m1-integrated')
function pinned(file, hash) {
  const path = resolve(repository, 'docs/open_s0/route_descent_v22', file)
  const raw = readFileSync(path)
  assert.equal(createHash('sha256').update(raw).digest('hex'), hash, path)
  return JSON.parse(raw)
}
const fixture = pinned('fixtures.json',
  'd6a02c3dabd84df15e022cf8dc65ca7f8123c6a6dfa268a0d329480d4e10f9b2')
const report = pinned('finite.json',
  '269cee9ba3d6fe22d5b63392b8c25a0c31dafceb0feb18ff33957f0e9aa4d004')
assert.equal(fixture.schema, 'route-descent-v22-fixtures')
assert.equal(report.schema, 'route-descent-v22-finite')
assert.equal(report.scope, 'conditional-controls-not-native-admission')

// Check only the five frozen arity-zero invariant claims. Reconstruct the
// common machine and both endpoints. Every transition from a certified
// state must remain in the finite invariant and stay away from halt 3.
const machine = {start:0, table:[0,1,2].map(i => [0,1,2].map(a =>
  i === 2 ? [3,a,1] : [i,(a+1)%3,1]))}
const empty = ['lit',[]]
function accepts({proof, ...judgment}) {
  const {states, ...rule} = proof
  return same(rule, {arity:0, rule:'inv', input:empty, machine}) &&
    same(judgment, {arity:0, left:['pulse',machine,empty], right:['raw',empty,0]}) &&
    Array.isArray(states) && states.includes(machine.start) &&
    states.every((i,k) => Number.isInteger(i) && i >= 0 && i < 3 &&
      (!k || states[k-1] < i) &&
      machine.table[i].every(([target]) => states.includes(target)))
}
const certificates = fixture.certificates.map(({name,claim,expected}) => {
  const accepted = accepts(claim)
  assert.equal(accepted, expected, name)
  return {name,accepted}
})
assert.deepEqual(certificates, report.certificates)
assert.deepEqual(certificates.filter(c => c.accepted).map(c => c.name), ['p','q'])
assert.deepEqual(fixture.certificates.slice(0,2).map(c => c.claim.proof.states), [[0],[0,1]])
assert.equal(certificates.length, 5)

// Close the visible readout under all permitted continuations, then
// compare states by their responses to every test in that closure.
function inspect(model) {
  const tests = [model.read]
  for (const test of tests) for (const op of model.operations) {
    const pre = op.map(i => test[i])
    if (!tests.some(t => same(t,pre))) tests.push(pre)
  }
  const blocks = new Map()
  for (const i of model.read.keys()) {
    const key = tests.map(t => t[i]).join(',')
    if (!blocks.has(key)) blocks.set(key,[])
    blocks.get(key).push(i)
  }
  const partition = [...blocks.values()]
  const invisible = partition.every(b => b.every(i => b.includes(model.loop[i])))
  assert.deepEqual(partition, model.expected_partition)
  assert.equal(invisible, model.expected_loop_invisible)
  assert.deepEqual(report.models.find(m => m.name === model.name),
    {name:model.name, future_partition:partition, loop_invisible:invisible})
  return partition
}
const old = fixture.models.find(m => m.name === 'hidden_bit')
const later = fixture.models.find(m => m.name === 'hidden_bit_with_swap')
const [id,flip] = old.operations
const swap = [0,2,1,3]
assert.deepEqual(old.read, [0,0,1,1])
assert.deepEqual(later.read, old.read)
assert.deepEqual(old.operations, [[0,1,2,3],[1,0,3,2]])
assert.deepEqual(later.operations, [id,flip,swap])
assert.deepEqual(old.loop, flip)
assert.deepEqual(later.loop, flip)
const before = inspect(old), after = inspect(later)
assert.deepEqual(before, [[0,1],[2,3]])
assert.deepEqual(after, [[0],[1],[2],[3]])

// Use exactly the same issued actions, input and eventual test for all
// three encodings. A state i encodes (visible,hidden) as 2*visible+hidden.
const actions = {p:id,q:flip}
const act = (route,input) => route.reduce((x,key) => actions[key][x], input)
const parity = route => route.reduce((p,key) => p ^ Number(key === 'q'), 0)
const test = i => later.read[swap[i]]
const input = 3
const trials = [['p'],['q']]
const coarse = trials.map(route => old.read[act(route,input)])
const full = trials.map(route => test(act(route,input)))
const receipt = trials.map(route => parity(route))
const replay = receipt.map(bit => test([id,flip][bit][input]))
assert.deepEqual(coarse,[1,1])
assert.deepEqual(full,[1,0])
assert.deepEqual(replay,full)
// Any decoder given only that single class and this fixed input/test
// must give the same bit twice. Check both possible answers.
const exact = [0,1].filter(bit => full.every(v => v === bit))
assert.deepEqual(exact,[])

// Given the endpoints, one bit also suffices on all bounded routes.
// Replaying the exact action on every input is stronger than this
// single observation. Different routes can share the same receipt.
const words = [[]]
const codes = new Set()
for (const word of words) {
  if (word.length < fixture.max_length)
    for (const key of ['p','q']) words.push([...word,key])
  for (const i of id) assert.equal(act(word,i), [id,flip][parity(word)][i])
  for (const source of [0,1])
    codes.add([source,source ^ (word.length % 2),parity(word)].join(','))
}
assert.equal(words.length * 2, report.routes.raw)
assert.equal(codes.size, report.action_quotient.arrows)
console.log(JSON.stringify({scope:report.scope,certificates,before,after,input:[1,1],
  coarse,full,exactClassDecoders:exact.length,receipt,replay,
  routes:words.length * 2,actionCodes:codes.size}))
