// Trace the one archived contract from H3 through H4. This checks an
// archived witness and its raw syntax, not an alternative Rust verifier.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'

const [file] = process.argv.slice(2)
assert.ok(file, 'Pass docs/open_s0/fresh_head_admission/result.json')
const raw = readFileSync(file)
assert.equal(createHash('sha256').update(raw).digest('hex'),
  '6266b4bcd31cc4599445774afe51999fc1bcd6e0c14112be42a53f459224e438')
const archived = JSON.parse(raw)
const h3 = archived.h3.report, h4 = archived.h4.report
const eq = h3.equation_extension, seal = h4.free_seal
assert.equal(archived.b3,'blake3:4ca5ab35cee3dd5b4773370648fdf5b02fb65a697ac7dee2603ad2ac3c4705d4')
assert.equal(archived.h4_replay,true)
assert.equal(seal.pre_boundary_digest,archived.b3)
assert.equal(seal.post_boundary_digest,eq.extended_signature_digest)
assert.equal(seal.equation_set_digest,eq.set_digest)
assert.equal(eq.clause_count,1)
assert.equal(eq.exact_generated_substitution_preserves_equation,true)
assert.equal(seal.exact_old_boundary_prefix_preserved,true)
assert.equal(seal.exact_one_bodyless_generator,true)
assert.equal(seal.exact_one_generated_equation,true)
assert.deepEqual(seal.extension,{id:eq.fresh_head,ty:eq.head_type,body:null})
const decisions = h4.prospective_census.decisions
assert.equal(decisions.length,2)
const compute = decisions.find(d => d.rule === 'compute')
const use = decisions.find(d => d.rule === 'use')
assert.equal(compute.disposition,'derived')
assert.equal(use.disposition,'derived')
assert.equal(compute.evidence_digest,eq.set_digest)
assert.deepEqual(use.port,eq.substitution_source_port)

const variable = index => ({form:'var',index})
const apply = (fn,argument) => ({form:'apply',function:fn,argument})
const pi = (parameter,body) => ({form:'pi',parameter,body})
const point = {form:'unit'}, unit = {form:'unit_type'}
const head = {form:'global',id:eq.fresh_head}
const family = pi(unit,{form:'sort',level:0})
const seed = apply(variable(0),point)
const section = pi(unit,apply(variable(2),variable(0)))
assert.deepEqual(eq.context,[family,seed])
assert.deepEqual(eq.head_type,pi(family,pi(seed,section)))
assert.deepEqual(eq.substitution_target_context,eq.context)
assert.deepEqual(eq.substitution_source_context,[family,seed,section])

// These four terms contain no binders. Reject unexpected constructors
// instead of silently treating unknown syntax as closed.
function under(t,n) {
  switch (t.form) {
    case 'var': return variable(t.index+n)
    case 'apply': return apply(under(t.function,n),under(t.argument,n))
    case 'unit': case 'global': return t
    default: throw Error('Unsupported term in the archived contract')
  }
}
for (let n=0; n<=64; ++n) {
  const P = variable(n+1), b = variable(n)
  const f = apply(apply(head,P),b)
  assert.deepEqual(under(eq.substitution_filler,n),f)
  assert.deepEqual(under(eq.left,n),apply(f,point))
  assert.deepEqual(under(eq.right,n),b)
  assert.deepEqual(under(eq.ty,n),apply(P,point))
}
console.log('Checked the archived H3 equation, H4 seal and replay, and 65 raw weakening depths.')
