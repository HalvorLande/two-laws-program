// Independent finite controls for IndependentSlots and ContextualSeeds.
import assert from 'node:assert/strict'

const vectors = n => Array.from({length:2**n},(_,x)=>
  Array.from({length:n},(_,j)=>(x>>(n-j-1))&1))
const key = xs => xs.join('')
const I = [0,1,2,3], q = [1,0,3,2], view = [0,0,1,1]
const then = (a,b) => a.map(z=>b[z])

// A letter is a slot index or an actual permutation. Adding an unused
// place on the right leaves all indices unchanged. Filling the first
// position substitutes a closed command at every occurrence of 0.
function checkSlots(g,n) {
  const fillers = [g,then(g,g)]
  const left = u => u.map(a=>Number.isInteger(a) ? a+1 : a)
  const plug = (b,u) => u.map(a=>!Number.isInteger(a) ? a : a===0 ? fillers[b] : a-1)
  const close = (u,x) => x.reduce((p,b)=>plug(b,p),u).reduce(then,I)
  const ports = [[0]]
  while (ports.length<=n) ports.push(left(ports.at(-1)))
  const letters = [[q],...ports]
  const assignments = vectors(n)
  const start = b => I.find(z=>view[z]===0 && view[g[z]]===b)
  const zero = start(0), probe = start(1)
  assert.notEqual(zero,undefined)
  assert.notEqual(probe,undefined)
  assert.notDeepEqual(fillers[0],fillers[1])
  for (const b of [0,1]) {
    for (const u of letters) {
      assert.deepEqual(plug(b,left(u)),u)
      for (const v of letters)
        assert.deepEqual(plug(b,[...u,...v]),[...plug(b,u),...plug(b,v)])
    }
    for (const x of assignments) {
      const env = [b,...x]
      for (const [i,port] of ports.entries())
        assert.deepEqual(close(port,env),fillers[env[i]])
      // Appending reference, q, reference, reference flips the visible
      // output for every prior command, since all four inputs are tested.
      const complement = close([0,q,0,0],env)
      assert.deepEqual(then(complement,view),view.map(v=>1-v))
    }
  }

  const gate = (j,x) => close([0,0,j+1],[0,...x])
  for (const x of assignments) {
    assert.deepEqual(x.map((_,j)=>view[gate(j,x)[probe]]),x)
  }
  if (n===2) {
    for (const b of [0,1]) for (const rename of vectors(2)) {
      const sync = [b,b]
      for (const j of [0,1]) assert.deepEqual(gate(rename[j],sync),gate(j,sync))
    }
    assert.notEqual(view[gate(0,[0,1])[probe]],view[gate(1,[0,1])[probe]])
  }

  // Explore only the states reached from the fixed 00 start. Every
  // transition appends the same letter across all later fillings.
  const commands = letters.map(u=>assignments.map(x=>close(u,[0,...x])))
  const initial = assignments.map(()=>zero)
  const reached = new Map([[key(initial),initial]])
  for (const state of reached.values()) for (const letter of commands) {
    const next = state.map((z,i)=>letter[i][z])
    reached.set(key(next),next)
  }
  const replies = new Set([...reached.values()].map(state=>key(then(state,view))))
  const sync = new Set([...replies].map(r=>r[0]+r.at(-1)))
  assert.equal(replies.size,2**(2**n))
  assert.equal(sync.size,n===0 ? 2 : 4)
  return [replies.size,sync.size]
}

// Leaves 0 and 1 label the two open endpoints. The algebra interpreting
// a branching node is deliberately separate from syntactic substitution.
const ask = (i,l,r) => ({i,l,r})
const fold = (t,op,mark=b=>b) => Number.isInteger(t) ? mark(t)
  : op(t.i,fold(t.l,op,mark),fold(t.r,op,mark))
const project = (t,x) => fold(t,(i,l,r)=>{
  assert.ok(i>=0 && i<x.length)
  return x[i] ? r : l
})
const signature = (t,n) => vectors(n).map(x=>project(t,x))
function plant(table,i=0) {
  if (table.length===1) return table[0]
  const m = table.length/2
  return ask(i,plant(table.slice(0,m),i+1),plant(table.slice(m),i+1))
}
function take(b,t) {
  if (Number.isInteger(t)) return t
  if (t.i===0) return take(b,b ? t.r : t.l)
  return ask(t.i-1,take(b,t.l),take(b,t.r))
}

function checkSeeds() {
  let tables=0, queries=0
  for (const n of [0,1,2]) {
    const inputs = vectors(n), codes = new Set(), constantRecords = new Set()
    for (const table of vectors(inputs.length)) {
      const t = plant(table)
      tables++
      codes.add(key(signature(t,n)))
      // Independent constant-record control. Identifying both endpoints
      // in a singleton world loses even the distinction at arity zero.
      constantRecords.add(fold(t,()=>0,()=>0))
      for (const [i,x] of inputs.entries()) {
        assert.equal(project(t,x),table[i])
        assert.equal(x.reduce((u,b)=>take(b,u),t),table[i])
        queries++
      }
      if (n>0) {
        // An extra outer test can repeat an inner name or ask out of
        // order. Equal projection codes must have equal residual codes.
        const duplicate = ask(n-1,t,t)
        assert.deepEqual(signature(duplicate,n),table)
        for (const b of [0,1]) {
          const half = table.length/2
          const expected = table.slice(b*half,(b+1)*half)
          for (const u of [t,duplicate])
            assert.deepEqual(signature(take(b,u),n-1),expected)
        }
      }
    }
    assert.equal(codes.size,2**inputs.length)
    assert.equal(constantRecords.size,1)
  }
  assert.deepEqual([tables,queries],[22,74])
  // A binary operation returning a constant separates terms that every
  // projection identifies. Hence the larger fold cannot use this quotient.
  for (const b of [0,1]) {
    const repeat = ask(0,b,b), constant = ()=>1-b
    assert.deepEqual(signature(repeat,1),signature(b,1))
    assert.notEqual(fold(repeat,constant),fold(b,constant))
  }
}

// A bit of a row records one simultaneous assignment of selectors.
// The four choices at a name are left, right, always-star, always-z.
// Saturate the two endpoints under arbitrary trees, including repeated
// names. Only the indicated part of each child can affect a new row.
function selectorClosure(n) {
  const width = 4**n
  const all = (1n<<BigInt(width))-1n
  const masks = Array.from({length:n},()=>[0n,0n,0n,0n])
  let projections = 0n
  for (let x=0; x<width; x++) {
    const bit = 1n<<BigInt(x)
    let pure = true
    for (let j=0; j<n; j++) {
      const choice = (x>>(2*j))&3
      masks[j][choice] |= bit
      if (choice>=2) pure = false
    }
    if (pure) projections |= bit
  }
  const rows = new Set([0n,all])
  let depth = 0
  for (;;) {
    const before = [...rows]
    for (const [left,right,,z] of masks) {
      const ls = new Set(before.map(r=>r&left))
      const rs = new Set(before.map(r=>r&right))
      for (const a of ls) for (const b of rs) rows.add(a|b|z)
    }
    if (rows.size===before.length) break
    depth++
  }
  assert.equal(depth,n)
  const quotient = new Set()
  for (const row of rows) {
    quotient.add(row&projections)
    // A root is forced to output 0 and 1 on its two constant slices.
    // Distinct names can be assigned opposite constants independently.
    const roots = masks.filter(([,,star,z])=>(row&star)===0n && (row&z)===z)
    assert.equal(roots.length,row===0n || row===all ? 0 : 1)
  }
  return {rows,masks,quotient}
}

// Fix a selector at one name. The surviving assignments, in order, are
// exactly the assignments of the remaining names. Insert a smaller row
// into those columns, leaving zeros at all other positions.
function insert(row,columns) {
  let result = 0n
  while (columns) {
    const bit = columns & -columns
    if (row & 1n) result |= bit
    columns ^= bit
    row >>= 1n
  }
  assert.equal(row,0n)
  return result
}

function checkSelectors() {
  const closures = [0,1,2,3].map(selectorClosure)
  const counts = closures.map(({rows,quotient})=>[rows.size,quotient.size])
  assert.deepEqual(counts,[[2,2],[6,4],[74,16],[16430,256]])
  // Only after all arities have saturated, check that every possible
  // child can be replaced by one omitting the name tested at the root.
  for (const [n,{rows,masks}] of closures.entries()) {
    for (const [left,right] of masks) for (const columns of [left,right]) {
      const residuals = new Set([...rows].map(r=>r&columns))
      const smaller = new Set([...closures[n-1].rows].map(r=>insert(r,columns)))
      assert.deepEqual(residuals,smaller)
    }
  }
  // The four selectors still lose syntax. The repeated test has the
  // same row, but a binary operation using both arguments separates it.
  const single = ask(0,0,1), repeated = ask(0,single,1)
  assert.notDeepEqual(single,repeated)
  for (const op of [(_,l,r)=>l,(_,l,r)=>r,()=>0,()=>1])
    assert.equal(fold(single,op),fold(repeated,op))
  const xor = (_,l,r)=>l^r
  assert.notEqual(fold(single,xor),fold(repeated,xor))
  return counts
}

export function checkSubstitution(winners) {
  assert.equal(winners.length,8)
  for (const g of winners) {
    const counts = [0,1,2].map(n=>checkSlots(g,n))
    assert.deepEqual(counts,[[2,2],[4,4],[16,4]])
  }
  checkSeeds()
  const counts = checkSelectors()
  console.log('Slots: 8 winners, independent 2/4/16 vs synchronized 2/4/4, mixed test and complement.')
  console.log('Seeds: 22 tables, 74 queries, residuals checked. Constant-record and binary-operation losses witnessed.')
  console.log('Selector closure n=0,1,2,3 [all four, projections]:',JSON.stringify(counts))
}
