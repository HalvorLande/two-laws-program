// Inspect the registered B3 inventory separately from the byte pin in
// verify.ps1. These are exact checks of this wire and its contexts, not a
// kernel replay, a digest implementation or a policy for future exports.
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const [file] = process.argv.slice(2)
assert.ok(file, 'Pass docs/open_s0/source_adequacy/source.json')
const source = JSON.parse(readFileSync(file, 'utf8'))

// From the H3 registered frame and the H4 prospective census. The Use
// output ID occurs only in references on the source wire. Check it against
// the archived key even if both references change in concert.
const former = 'blake3:2e86606000d7de16285c1843f8d83c525ceb682dc80ffc83feb14198957d2eb3'
const useKey = {
  family_id:'blake3:8b013de648b7776703e2394effda151f33d4f4758915ec4fcbe686970422c3c9',
  output_port_id:'blake3:176a97f4c01797f38a117cf8b02818dbe737a36c069b502ab698e81a9f8ebbf0'
}
const computeId = 'blake3:4836eb9e224b7a8f1876ac9ed05dd4ac9e6abc149a3ec58c6c6356db6501c8db'
const unit = {form:'unit_type'}, point = {form:'unit'}
const v = index => ({form:'var',index})
const app = (index,argument) => ({form:'apply',function:v(index),argument})
const pi = body => ({form:'pi',parameter:unit,body})
const parameters = [pi({form:'sort',level:0}),app(0,point)] // P, b:P(*)
const section = pi(app(2,v(0))) // (z:U) → P(z)
const extended = [...parameters,section] // P, b, f
const useRole = {role:'use_port',former}
const mode = 'judgmental_fresh_head'
const family = (s,rule) => s.families.find(f => f.wire.rule === rule)

function inspect(s) {
  assert.equal(s.boundary,'blake3:4ca5ab35cee3dd5b4773370648fdf5b02fb65a697ac7dee2603ad2ac3c4705d4')
  assert.equal(s.history,'blake3:5b8a6bd22fd77519b3287ca7d67a3fc5e3f73c29a17e5e74584a3cba119ec172')
  assert.equal(s.inventory,'blake3:3373e6a168e258a39384bef307c2fc91dbf257040e35ccef5450ccca1de04150')
  assert.equal(s.new_frame_registered,false)
  assert.equal(s.new_history_event,false)
  assert.equal(s.actual_frame_count,1)
  assert.deepEqual(s.code,{
    constructors:[{arguments:[],boundary_ports:[],recursive_positions:[],result_indices:[]}],
    generated_computation_mode:mode,indices:[],parameters:[],schema_version:1,universe_level:0
  })
  const frame = s.frame
  assert.equal(frame.introductions.length,1)
  const {constructor, introduction} = frame.introductions[0]
  assert.equal(constructor,'blake3:2b4e9925ff8c37d76e9df52267f5782046e6904906038bdbc8a362c4f18c857c')
  assert.deepEqual(frame.source_declarations,[frame.owner,introduction])

  // Find by role, independent of the order of the two family records.
  assert.equal(s.families.length,2)
  const use = family(s,'use'), compute = family(s,'compute')
  assert.equal(use?.id,useKey.family_id)
  assert.equal(compute?.id,computeId)
  for (const {wire} of [use,compute]) {
    assert.equal(wire.schema_version,2)
    assert.equal(wire.semantic_manifest_digest,
      'blake3:d61458ebd47036861e48af9ef458df1b2b3dc890194069958ef2f14d4afdd11e')
    assert.deepEqual(wire.birth_support,frame.birth_support)
    assert.deepEqual(wire.fixed_type_support,frame.source_declarations)
    assert.deepEqual(wire.principal_sources,frame.principal_sources)
    assert.deepEqual(wire.parameter_context,parameters)
    // Positions of P and b in the source telescope, not program tags.
    assert.deepEqual(wire.parameter_support_projections,[0,1])
  }
  assert.deepEqual(use.wire.premise_refs,[])
  assert.deepEqual(use.wire.output_clauses,[
    {clause:'term_port',context:parameters,motive:section,role:useRole}
  ])
  assert.deepEqual(use.wire.verification_judgments,[
    {judgment:'type_formation',context:parameters,term:section}
  ])
  assert.deepEqual(compute.wire.premise_refs,[{
    context_map:'identity_v1',expected_role:useRole,source:{source:'generated',port:useKey}
  }])
  assert.deepEqual(compute.wire.output_clauses,[{
    clause:'equation_port',context:extended,
    role:{role:'computation_port',former,constructor,computation_mode:mode},
    equation_code:{equation:'generated_use_beta',former,constructor,use_port:useKey}
  }])
  // f(*) and b at P(*) with the very same f. These are typing goals,
  // not proof of their equality or publication of a specialized call.
  assert.deepEqual(compute.wire.verification_judgments,
    [app(0,point),v(1)].map(term => ({judgment:'has_type',context:extended,term,ty:app(2,point)})))
}

inspect(source)
const reordered = structuredClone(source)
reordered.families.reverse()
inspect(reordered)

// Perturb only the in-memory copies. Reject well-shaped but crossed
// references as well as extra outputs, clients and changed contexts.
const controls = {
  boundary: s => { s.boundary = s.history },
  newEvent: s => { s.new_history_event = true },
  extraFamily: s => { s.families.push(family(s,'use')) },
  extraOutput: (_,u) => { u.output_clauses.push(u.output_clauses[0]) },
  role: (_,u,c) => { c.output_clauses[0].role = u.output_clauses[0].role },
  extraPremise: (_,u,c) => { c.premise_refs.push(c.premise_refs[0]) },
  selector: (_,u,c) => { for (const w of [u,c]) w.parameter_context.push(unit) },
  newFiller: (_,u,c) => { c.output_clauses[0].context.push(section) },
  changedMap: (_,u,c) => { c.premise_refs[0].context_map = 'swap' },
  crossedFamily: (_,u,c) => { c.premise_refs[0].source.port.family_id = computeId },
  crossedPort: (_,u,c) => { c.output_clauses[0].equation_code.use_port.output_port_id = computeId },
  coordinatedChange: (_,u,c) => {
    c.premise_refs[0].source.port.output_port_id = computeId
    c.output_clauses[0].equation_code.use_port.output_port_id = computeId
  },
  changedSeed: (_,u,c) => { c.verification_judgments[1].term = app(0,point) }
}
for (const [name,change] of Object.entries(controls)) {
  const copy = structuredClone(source)
  change(copy,family(copy,'use').wire,family(copy,'compute').wire)
  assert.throws(() => inspect(copy),assert.AssertionError,name)
}
console.log('Checked one B3 Use key and linked Compute with identity map. Rejected',
  Object.keys(controls).length,'altered inventories.')
