// Independent finite controls for the open Unit experiment and the
// hierarchy starting at the actual postfix archive decoder.
import assert from 'node:assert/strict'

// [a,x] denotes R a x. Only the constructor scrutinee reduces.
const pair = (a,b) => [a,[b,'z']]
const tag = i => i===0 ? '*' : pair('*',tag(i-1))
const probe = t => Array.isArray(t) ? pair(tag(t[0]),pair(probe(t[1]),probe(t[2]))) : t
function normal(t,closed=false) {
  if (!Array.isArray(t)) return closed ? '*' : t
  const a = normal(t[0],closed), x = normal(t[1],closed)
  return x==='*' ? a : [a,x]
}
function recover(t) {
  if (!Array.isArray(t)) return t
  const [label,[[l,[r]]]] = t
  const index = s => s==='*' ? 0 : 1+index(s[1][0])
  return [index(label),recover(l),recover(r)]
}
function checkNeutral() {
  let seeds = ['*','z']
  for (let depth=1; depth<=2; depth++) {
    const next = ['*','z']
    for (const i of [0,1]) for (const l of seeds) for (const r of seeds) next.push([i,l,r])
    seeds = next
  }
  const replies = new Set()
  for (const t of seeds) {
    const p = probe(t)
    const reply = normal([p,['*','*']])
    assert.deepEqual(reply,p)
    assert.deepEqual(recover(reply),t)
    assert.equal(normal(p,true),'*')
    replies.add(JSON.stringify(reply))
  }
  assert.deepEqual([seeds.length,replies.size],[202,202])
}

// A leaf is the four-bit integer rrps (rotation, then two signs).
// Each postfix 0 pushes one leaf, each 1 joins two trees, left first.
const bits = (x,n) => x.toString(2).padStart(n,'0')
const name = t => Array.isArray(t) ? name(t[0])+name(t[1])+'1' : '0'+bits(t,4)
function parse(code) {
  const stack = []
  for (let i=0; i<code.length;) {
    if (code[i++]==='0') {
      if (i+4>code.length) return 0
      const leaf = parseInt(code.slice(i,i+4),2)
      stack.push(leaf>=12 ? leaf-4 : leaf) // rotation 11 aliases 10
      i+=4
    } else {
      if (stack.length<2) return 0
      const r = stack.pop(), l = stack.pop()
      stack.push([l,r])
    }
  }
  return stack.length===1 ? stack[0] : 0
}
function read(t,x) {
  let i=0
  while (Array.isArray(t)) t=t[x[i++]==='1' ? 1 : 0]
  // At packet 000, appending G exposes just the second sign.
  return t&1
}
const archive = (s,x) => read(parse(s),x)
const depth = t => Array.isArray(t) ? 1+Math.max(depth(t[0]),depth(t[1])) : 0
const build = (n,f,x='') => n ? [build(n-1,f,x+'0'),build(n-1,f,x+'1')] : f(x)
const prefix = (x,n) => x.slice(0,n).padEnd(n,'0')
const parity = x => (x.split('1').length-1)&1
const scan = x => [...x].reduce((b,d)=>b^Number(d),0)
function checkArchive(inputs) {
  const leaves = Array.from({length:12},(_,i)=>i)
  const trees = [...leaves,[1,[2,[5,11]]],[[9,7],[8,0]]]
  for (const l of leaves) for (const r of leaves) trees.push([l,r])
  for (const t of trees) {
    assert.deepEqual(parse(name(t)),t)
    for (const x of inputs) assert.equal(read(t,x),read(t,prefix(x,depth(t))))
  }
  for (const bad of ['','1','100001','000011','000010','0000100001']) assert.equal(parse(bad),0)
  for (let s=0; s<4; s++) assert.equal(parse('011'+bits(s,2)),8+s)
  for (const x of inputs) assert.equal(scan(x),parity(x))
  for (let d=0; d<=8; d++) {
    const t = build(d,parity)
    assert.equal(depth(t),d)
    assert.deepEqual(parse(name(t)),t)
    for (const x of inputs) assert.equal(read(t,x),parity(prefix(x,d)))
    const a = '0'.repeat(d)+'0', b = '0'.repeat(d)+'1'
    assert.equal(read(t,a),read(t,b))
    assert.notEqual(scan(a),scan(b))
  }
  return trees.map(name)
}

// A unary call consists of a sign and two arguments. null is the
// variable, even the empty string is a literal. Escape only field one.
const field = a => a===null ? '' : '1'+a
const arg = s => s==='' ? null : s.slice(1)
const encode = ([b,l,r]) => String(b)+[...field(l)].map(d=>'1'+d).join('')+'0'+field(r)
function decode(s) {
  if (!s) return [0,null,null]
  let i=1, l=''
  while (s[i]==='1' && i+1<s.length) {
    l+=s[i+1]
    i+=2
  }
  return [Number(s[0]),arg(l),arg(s.slice(i+1))]
}
const call = (U,[b,l,r],x) => b^U(l??x,r??x)
const next = U => (s,x) => call(U,decode(s),x)
const fresh = encode([1,null,null])
const keep = s => encode([0,s,null])
function checkLevels(inputs,names) {
  assert.equal(fresh,'10')
  assert.equal(keep('01'),'01110110')
  assert.deepEqual(decode(''),[0,null,null])
  assert.deepEqual(decode('0111'),[0,'',null]) // incomplete final escape
  assert.deepEqual(decode('01101'),[0,'',''])
  const args = [null,'','0','1','10',name(1),name([2,7])]
  const calls = []
  for (const b of [0,1]) for (const l of args) for (const r of args) {
    const t = [b,l,r]
    assert.deepEqual(decode(encode(t)),t)
    calls.push(t)
  }
  // At each length the diagonal still admits an ordinary finite tree.
  const challenge = x => next(archive)(fresh,x)
  for (let n=0; n<=8; n++) {
    const t = build(n,challenge)
    for (const x of inputs) if (x.length===n) assert.equal(read(t,x),challenge(x))
  }
  const samples = [...inputs,...names]
  const plus = (s,x) => s ? archive(s.slice(1),x) : scan(x)
  for (const x of inputs) assert.equal(plus('',x),parity(x))
  for (const seed of [archive,plus]) {
    let U = seed
    for (let n=0; n<5; n++) {
      const V = next(U)
      for (const s of samples) {
        assert.notEqual(V(fresh,s),U(s,s))
        for (const x of ['','0','1','011']) assert.equal(V(keep(s),x),U(s,x))
      }
      for (const t of calls) for (const x of args.slice(1))
        assert.equal(V(encode(t),x),call(U,t,x))
      U=V
    }
  }
}

export function checkEvaluation() {
  const inputs = ['']
  for (let n=1; n<=9; n++) for (let i=0; i<2**n; i++) inputs.push(bits(i,n))
  checkNeutral()
  checkLevels(inputs,checkArchive(inputs))
  console.log('Neutral replay: 202 open seeds, one closed result. Archive parity depths 0–8, inputs through length 9.')
  console.log('Postfix and call round trips. Five diagonal extensions each from archive and archive plus scanner.')
}
