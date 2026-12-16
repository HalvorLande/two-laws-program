// Independent finite controls for OpenNormalization, FixedNeutral,
// MovingNeutral and the marked-output model in MarkedContinuation.
import assert from 'node:assert/strict'

// Trees have leaves star,z and binary heads R or a selector number.
// Only substitution bodies may also contain the two parameters p,q.
const star = '*', z = 'z', p = 'p', q = 'q'
const R = (a,x) => ['R',a,x]
const N = (a,b) => R(a,R(b,z))
const key = JSON.stringify
function enumerate(heads,depth) {
  const terms = [star,z]
  if (depth) {
    const smaller = enumerate(heads,depth-1)
    for (const h of heads) for (const a of smaller) for (const b of smaller)
      terms.push([h,a,b])
  }
  return terms
}
function nf(t) {
  if (!Array.isArray(t)) return t
  const [h,l,r] = t, a = nf(l), b = nf(r)
  return h==='R' && b===star ? a : [h,a,b]
}
function fill(body,a,b) {
  if (body===p) return a
  if (body===q) return b
  if (!Array.isArray(body)) return body
  return [body[0],fill(body[1],a,b),fill(body[2],a,b)]
}
function sub(s,t) {
  if (!Array.isArray(t)) return t===z ? s.image : t
  const [h,l,r] = t, a = sub(s,l), b = sub(s,r)
  if (h==='R') return R(a,b)
  assert.ok(h<s.ops.length)
  return fill(s.ops[h],a,b)
}
const map = (s,f) => ({image:f(s.image),ops:s.ops.map(t=>f(t))})
const compose = (s,t) => map(s,u=>sub(t,u))
const close = {image:star,ops:[]}
function checkCuts(terms) {
  // Two selectors to one, then no selectors. The second map keeps
  // a target z in its body even as the original z is sent to star.
  const a = {image:R(z,star),ops:[R([0,p,q],star),R(p,[0,q,z])]}
  const b = {image:star,ops:[N(p,q)]}
  const ab = compose(a,b), abc = compose(ab,close)
  assert.deepEqual(abc,compose(a,compose(b,close)))
  const first = map(a,nf), second = map(b,nf)
  for (const t of terms) {
    const raw = sub(b,sub(a,t))
    assert.deepEqual(raw,sub(ab,t))
    const cut = nf(sub(second,nf(sub(first,nf(t)))))
    assert.deepEqual(cut,nf(raw))
    assert.deepEqual(sub(close,raw),sub(abc,t))
    assert.equal(nf(sub(close,cut)),star)
    assert.equal(nf(sub(abc,t)),star)
  }
  assert.deepEqual(sub(close,nf(R(z,z))),R(star,star))
  assert.equal(nf(sub(close,R(z,z))),star)
}

const plain = {image:z,ops:[star,star].map(t=>N(t,N(p,q)))}
const tagged = {image:z,ops:[z,N(star,z)].map(t=>N(t,N(p,q)))}
const unpair = t => [t[1],t[2][1]]
function decodeFixed(a,b) {
  if (!Array.isArray(a)) return a
  // No source term has a star image on only one of the two tests.
  if (a[1]===star && b[1]!==star) {
    const [l,r] = unpair(unpair(a)[1]), [u,v] = unpair(unpair(b)[1])
    return [b[1]===z ? 0 : 1,decodeFixed(l,u),decodeFixed(r,v)]
  }
  return R(decodeFixed(a[1],b[1]),decodeFixed(a[2],b[2]))
}
function checkFixed(terms) {
  for (const t of terms) {
    const a = sub(plain,t), b = sub(tagged,t)
    assert.deepEqual(decodeFixed(a,b),t)
    assert.deepEqual(decodeFixed(nf(a),nf(b)),nf(t))
  }
  // A single fixed-z assignment can be copied in the source syntax,
  // even if that spelling falls outside the enumerated depth bound.
  for (const s of [plain,tagged,{image:z,ops:[p,q]},moving(z)]) {
    const source = [0,star,star], copy = sub(s,source)
    assert.notDeepEqual(nf(source),nf(copy))
    assert.deepEqual(sub(s,copy),sub(s,source))
  }
}

const moving = w => ({image:w,ops:[z,R(star,z)].map(t=>R(z,R(t,R(p,R(q,w)))))})
function decodeMoving(w,t) {
  if (key(t)===key(w)) return z // w can itself start with the marker
  if (t===star) return star
  if (t[1]===z) {
    const [,tag,[,l,[,r,tail]]] = t[2]
    assert.deepEqual(tail,w)
    return [tag===z ? 0 : 1,decodeMoving(w,l),decodeMoving(w,r)]
  }
  return R(decodeMoving(w,t[1]),decodeMoving(w,t[2]))
}
function checkMoving(terms) {
  const images = enumerate(['R'],2).filter(t=>Array.isArray(t) && key(nf(t))===key(t))
  assert.equal(images.length,12)
  images.push(R(z,R(z,R(star,R(star,z))))) // even the shape of a call
  for (const w of images) {
    const s = moving(w)
    for (const t of terms) {
      const raw = sub(s,t), normal = nf(raw)
      assert.deepEqual(decodeMoving(w,raw),t)
      assert.deepEqual(normal,sub(s,nf(t)))
      assert.deepEqual(decodeMoving(w,normal),nf(t))
    }
  }
  for (const w of [star,R(star,star)]) {
    const s = moving(w)
    assert.equal(nf(sub(s,z)),nf(sub(s,star)))
  }
  const s = moving(R(z,star)), source = [0,star,star], copy = nf(sub(s,source))
  assert.notDeepEqual(copy,source)
  assert.deepEqual(nf(sub(s,copy)),copy)
}

function checkMarks() {
  const observe = (literal,x,f) => literal ? f(x) : x
  for (const literal of [false,true]) {
    for (const image of [star,z,R(z,star),R(star,z)]) {
      const value = observe(literal,sub({image,ops:[]},z),x=>x)
      assert.deepEqual(nf(value),nf(image)) // transport the mark too
      assert.equal(nf(value)===z,image===z || key(image)===key(R(z,star)))
    }
    assert.equal(observe(literal,z,()=>star),literal ? star : z)
  }
}

function distinctCalls(t,calls=new Set()) {
  if (Array.isArray(t)) {
    if (t[0]!=='R') calls.add(key(t))
    distinctCalls(t[1],calls)
    distinctCalls(t[2],calls)
  }
  return calls.size
}
const occurrences = t => Array.isArray(t)
  ? Number(t[0]!=='R')+occurrences(t[1])+occurrences(t[2]) : 0

// Global breadth-first search on sets of retained results. In normal
// form a free R either keeps both arguments or returns the first
// unchanged. No instruction extracts a child of an existing result.
// Thus any useful intermediate normal call occurs as a proper subterm
// of some target. Other calls may finish a target but need no storage.
function search(targets) {
  const ids = new Map(), nodes = [], reusable = new Set()
  function intern(t) {
    const k = key(t)
    if (ids.has(k)) return ids.get(k)
    let node = null
    if (Array.isArray(t)) {
      const l = intern(t[1]), r = intern(t[2])
      reusable.add(l)
      reusable.add(r)
      node = {head:t[0],l,r}
    }
    ids.set(k,nodes.length)
    return nodes.push(node)-1
  }
  const goals = targets.map(intern)
  const best = nodes.map(()=>Infinity), queue = [[]], seen = new Set([''])
  for (const paid of queue) {
    const ready = new Set(paid)
    // Children precede their parents, so one pass closes under free R.
    for (const [id,node] of nodes.entries()) {
      if (node && !(ready.has(node.l) && ready.has(node.r))) continue
      if (!node || node.head==='R') ready.add(id)
      if (ready.has(id)) {
        best[id] = Math.min(best[id],paid.length)
        continue
      }
      best[id] = Math.min(best[id],paid.length+1)
      if (!reusable.has(id)) continue
      const next = [...paid,id].sort((a,b)=>a-b), state = next.join(',')
      if (!seen.has(state)) {
        seen.add(state)
        queue.push(next)
      }
    }
  }
  return {costs:goals.map(i=>best[i]),states:queue.length}
}

function checkCosts(terms) {
  const targets = terms.map(nf)
  const {costs,states} = search(targets)
  assert.deepEqual(costs,targets.map(t=>distinctCalls(t)))
  assert.equal(states,256)
  const minima = [...new Map(targets.map((t,i)=>[key(t),costs[i]])).values()]
  assert.deepEqual([0,1,2,3].map(k=>minima.filter(c=>c===k).length),[14,96,200,112])

  const a = [0,star,z], duplicate = [1,a,a], merged = [1,a,[0,R(star,star),z]]
  // Beta removes R wrappers. It preserves every call occurrence here,
  // though two previously distinct calls can become shareable.
  const wrapped = R(a,R(star,star))
  assert.deepEqual(nf(wrapped),a)
  for (const t of [...terms,wrapped,merged]) assert.equal(occurrences(nf(t)),occurrences(t))
  assert.equal(distinctCalls(merged),3)
  assert.deepEqual(nf(merged),duplicate)
  assert.deepEqual(search([a,wrapped,duplicate,merged].map(nf)).costs,[1,1,2,2])

  // One selector reused along a growing chain, then a family with
  // selector depth just one but ten incomparable argument pairs.
  const chain = [star]
  for (let i=0; i<32; i++) chain.push([0,chain.at(-1),z])
  assert.deepEqual(search(chain).costs,chain.map((_,i)=>i))
  let wide = star, arg = z
  for (let i=0; i<10; i++) {
    wide = R(wide,[0,arg,star])
    arg = R(star,arg)
  }
  assert.equal(distinctCalls(wide),10)
  assert.deepEqual(search([wide]),{costs:[10],states:1024})
}

// Compile once before receiving the operation. Numbered template slots
// address the newest result first, as in SelectorReceiver.
function plan(t) {
  const steps = [], positions = new Map()
  function template(u) {
    if (!Array.isArray(u)) return u
    if (u[0]==='R') return R(template(u[1]),template(u[2]))
    return steps.length-1-positions.get(key(u))
  }
  function visit(u) {
    if (!Array.isArray(u) || positions.has(key(u))) return
    visit(u[1])
    visit(u[2])
    if (u[0]==='R') return
    assert.equal(u[0],0)
    positions.set(key(u),steps.length)
    steps.push([template(u[1]),template(u[2])])
  }
  const normal = nf(t)
  visit(normal)
  return {steps,result:template(normal)}
}
function run({steps,result},op) {
  const stack = []
  function read(u) {
    if (Number.isInteger(u)) return stack[u] ?? star
    return Array.isArray(u) ? R(read(u[1]),read(u[2])) : u
  }
  for (const [a,b] of steps) stack.unshift(op(read(a),read(b)))
  return read(result)
}
const probes = [(a,b)=>N(star,N(a,b)),(a,b)=>N(z,N(a,b))]

// Extra metalevel inspection, unavailable to the straight-line receiver.
// The branch sees only the normal key and receives no operation index.
function branch(k) {
  const t = nf(k)
  return Array.isArray(t) && t[0]==='R' && t[1]!==star ? (a,b)=>b : (a,b)=>a
}
function checkReceiver() {
  const terms = enumerate(['R',0],2)
  const targets = terms.map(nf), {costs,states} = search(targets)
  assert.deepEqual([terms.length,new Set(targets.map(t=>key(t))).size,states],[202,122,16])
  for (const [i,t] of terms.entries()) {
    const program = plan(t)
    assert.equal(program.steps.length,costs[i])
    assert.deepEqual(run(program,(a,b)=>[0,a,b]),targets[i])
    const outputs = probes.map(op=>run(program,op))
    assert.deepEqual(outputs,[plain,tagged].map(s=>nf(sub(s,t))))
    assert.deepEqual(decodeFixed(...outputs),targets[i])
  }
  // Scope control. Disclosing which test was chosen permits two stored
  // answers and zero calls. A destructor inspecting a probe result also
  // identifies the test in one call. Neither facility occurs in run.
  const i = costs.indexOf(3)
  assert.ok(i>=0)
  const answers = [plain,tagged].map(s=>nf(sub(s,terms[i])))
  assert.notDeepEqual(answers[0],answers[1])
  for (const [index,op] of probes.entries()) {
    const expected = run(plan(terms[i]),op)
    assert.deepEqual(run({steps:[],result:answers[index]},()=>assert.fail()),expected)
    assert.deepEqual(branch(op(star,star))(...answers),expected)
  }
}

function checkBranches(terms) {
  const answers = enumerate(['R'],2)
  assert.equal(answers.length,38)
  const trial = [...probes.map(op=>op(star,star)),...answers]
  function verify([left,right,...outputs],image) {
    const pick = branch(left), other = branch(right)
    if (nf(image)===star) {
      assert.equal(nf(left),star)
      assert.equal(nf(right),star)
      for (const a of outputs) assert.equal(nf(a),star)
    } else {
      assert.equal(pick(0,1),0)
      assert.equal(other(0,1),1)
    }
    const normalized = outputs.map(nf)
    for (const a of normalized) for (const b of normalized) {
      assert.equal(pick(a,b),a)
      assert.equal(other(a,b),b)
    }
  }
  for (const image of terms) {
    const move = {image,ops:[]}
    const moved = trial.map(t=>sub(move,t))
    verify(moved,image)
    // Close z first, keeping the new selectors open. Then close the
    // remaining selectors by projections. Recheck direct vs staged.
    let staged = moved.map(nf), direct = move
    for (const s of [{image:star,ops:[[0,p,q],[1,p,q]]},{image:star,ops:[p,q]}]) {
      direct = compose(direct,s)
      staged = staged.map(t=>nf(sub(s,t)))
      assert.deepEqual(staged,trial.map(t=>nf(sub(direct,t))))
      verify(staged,direct.image)
    }
    assert.ok(staged.every(t=>t===star))
  }
  // The same choice need not commute at an arbitrary key. With key z
  // and answers star,z, moving z to R(z,z) changes the selected branch.
  const move = {image:R(z,z),ops:[]}
  assert.notDeepEqual(sub(move,branch(z)(star,z)),branch(move.image)(star,move.image))
}

// A small simply typed language. Only the test harness compares Unit
// values. The evaluator has lambda, application, pairing, projection,
// and constructors for star, z, R. A selector is a supplied operation.
const U = 'Unit', arrow = (a,b)=>['->',a,b]
const endo = arrow(U,U), binary = arrow(U,endo)
const constant = (type,value) => ({type,eval:()=>value})
function lambda(domain,body) {
  const name = Symbol()
  const term = body({type:domain,eval:env=>env[name]})
  return {type:arrow(domain,term.type),eval:env=>x=>term.eval({...env,[name]:x})}
}
function app(f,x) {
  assert.equal(f.type[0],'->')
  assert.deepEqual(f.type[1],x.type)
  return {type:f.type[2],eval:env=>f.eval(env)(x.eval(env))}
}
const pair = (l,r) => ({type:['*',l.type,r.type],eval:env=>[l.eval(env),r.eval(env)]})
function project(t,i) {
  assert.equal(t.type[0],'*')
  return {type:t.type[i+1],eval:env=>t.eval(env)[i]}
}
const point = constant(U,star), mark = constant(U,z)
const rec = constant(binary,a=>b=>R(a,b))
const call = (f,l,r) => app(app(f,l),r)
// Compile syntax ahead of time. The live carrier has no case analysis.
function compile(t,S,a,b) {
  if (t===star) return point
  if (t===z) return mark
  if (t===p) return a
  if (t===q) return b
  assert.ok(t[0]==='R' || t[0]===0)
  return call(t[0]==='R' ? rec : S,compile(t[1],S,a,b),compile(t[2],S,a,b))
}
function checkTyped() {
  const twice = lambda(endo,f=>lambda(U,x=>app(f,app(f,x))))
  const client = lambda(binary,D=>lambda(binary,S=>{
    const data = pair(lambda(U,u=>call(S,call(D,u,point),u)),mark)
    return app(app(twice,project(data,0)),project(data,1))
  })).eval({})
  const symbolic = i=>a=>b=>[i,a,b]
  const ops = probes.map(op=>a=>b=>op(a,b))
  const tests = [plain,tagged]
  const generic = client(symbolic(1))(symbolic(0))
  const bodies = d => {
    const leaves = [star,z,p,q]
    if (!d) return leaves
    const small = bodies(d-1)
    return [...leaves,...small.flatMap(a=>small.map(b=>R(a,b)))]
  }
  const early = bodies(2)
  assert.equal(early.length,404)
  for (const body of early) {
    const D = lambda(U,a=>lambda(U,b=>compile(body,null,a,b))).eval({})
    const prepared = client(D)
    const open = prepared(symbolic(0))
    assert.deepEqual(open,sub({image:z,ops:[[0,p,q],body]},generic))
    for (const [i,op] of ops.entries()) {
      const direct = prepared(op)
      assert.deepEqual(direct,sub({image:z,ops:[tests[i].ops[0],body]},generic))
      assert.deepEqual(direct,sub(tests[i],open))
      assert.deepEqual(nf(direct),nf(sub(tests[i],nf(open))))
    }
  }

  // Changing the payload type to (Unit -> Unit -> Unit) -> Unit permits
  // a single evaluator. Its argument can itself call the late selector.
  const evaluate = lambda(arrow(binary,U),k=>lambda(binary,S=>app(k,S))).eval({})
  const terms = enumerate(['R',0],2)
  assert.equal(terms.length,202)
  for (const t of terms) {
    const payload = lambda(binary,S=>compile(t,S)).eval({})
    const receive = evaluate(payload)
    assert.deepEqual(receive(symbolic(0)),t)
    for (const [i,op] of ops.entries()) {
      // Count completed calls externally. One evaluator application
      // need not be just one use of the supplied selector.
      let calls = 0
      const result = receive(a=>b=>{
        calls++
        return op(a)(b)
      })
      assert.equal(calls,occurrences(t))
      assert.deepEqual(result,sub(tests[i],t))
      assert.deepEqual(nf(result),nf(sub(tests[i],nf(t))))
    }
  }
}

export function checkOpenNormalization() {
  const terms = enumerate(['R',0,1],2)
  const raw = new Set(terms.map(t=>key(t)))
  const normal = new Set(terms.map(t=>key(nf(t))))
  assert.deepEqual([terms.length,raw.size,normal.size],[590,590,422])
  checkCuts(terms)
  checkFixed(terms)
  checkMoving(terms)
  checkMarks()
  checkCosts(terms)
  checkReceiver()
  checkBranches(terms)
  checkTyped()
  console.log('Open Unit: 590 raw terms, 422 normal forms. Two fixed tests, 13 moved neutrals, staged cuts and marked outputs.')
  console.log('Selector costs: 256 retained states, chains through 32 calls, ten independent calls at selector depth one.')
  console.log('Opaque receiver: 202 one-selector terms, 122 normal forms. Both outputs and minimum calls checked.')
  console.log('Probe branching: 38 x 38 answer pairs for each of 590 mark images, including staged closure.')
  console.log('Typed application: 404 early bodies under twice and projection, 202 functional payloads, both probes.')
}
