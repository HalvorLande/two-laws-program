// A finite typed family with P constant at U. Stock application reduces
// host closures. The Unit head is always opaque, even at the point.
// Selectors, constructors and the two inputs all stay independent.
import assert from 'node:assert/strict'

const U='U', point='*', seed='v', other='w'
const app=(f,x)=>typeof f==='function' ? f(x) : ['app',f,x]
const two=(f,x,y)=>app(app(f,x),y)
const motive=body=>['lam',U,body]
const use=(a,b,t)=>app(two('E',motive(a),b),t)
const hidden=(x,y)=>app(use(['pi',U,U],['lam',U,'#0'],x),y)
const left=x=>_=>x, right=_=>y=>y
const id=x=>x
const fst=pair=>pair[0], snd=pair=>pair[1]

// Classify the normal form from scratch using the arities of the head
// symbols. Public arguments of S must themselves be complete.
function exposed(t) {
  const args=[]
  while (t instanceof Array && t[0]==='app') {
    args.unshift(t[2])
    t=t[1]
  }
  if (t==='S') return args.length===2 && args.every(exposed)
  if (t==='E') return args.length===3 && args[0][0]==='lam' &&
    args[0][1]===U && exposed(args[0][2]) && exposed(args[1]) && exposed(args[2])
  return args.length===0 && [U,point,seed,other,'z','b'].includes(t)
}

// Generate all trees through a given height exactly once. R is the
// constant-Unit eliminator. H denotes the complete hidden call.
function* trees(n) {
  yield* [seed,other,'z','b',point,'H']
  if (!n) return
  const children=[...trees(n-1)]
  for (const f of ['S','R']) for (const a of children)
    for (const b of children) yield [f,a,b]
}

function evaluate(t,S,z,b) {
  if (t==='H') return hidden(z,b)
  if (t==='z') return z
  if (t==='b') return b
  if (!Array.isArray(t)) return t
  const [f,l,r]=t, x=evaluate(l,S,z,b), y=evaluate(r,S,z,b)
  return f==='S' ? two(S,x,y) : use(U,x,y)
}

export function checkReflection() {
  let total=0, visible=0, erased=0, samples=0
  const diagonals=new Set(), generics=new Set()
  const tests=[[point,point],[point,'b'],['z',point],['z','z'],
               [use(U,point,'b'),two('S',seed,other)]]
  for (const t of trees(2)) {
    total++
    const f=S=>z=>b=>evaluate(t,S,z,b)
    const term=two(f('S'),'z','b')
    const yes=exposed(term)
    if (yes) visible++
    generics.add(JSON.stringify(term))
    for (const [x,y] of tests) {
      // Both beta and projection detours precede observation.
      const delivered=two(app(id,f('S')),fst([x,point]),snd([point,y]))
      assert.equal(exposed(delivered),yes)
      samples++
    }
    diagonals.add(JSON.stringify(two(f('S'),'z','z')))
    if (!yes && [left,right].every(s=>exposed(two(f(s),'z','b')))) erased++
  }
  const a=['S',seed,other], b=['S',seed,['S','H',other]]
  assert(exposed(evaluate(a,'S','z','b')))
  assert(!exposed(evaluate(b,'S','z','b')))
  for (const projection of [left,right])
    assert.equal(evaluate(a,projection,'z','b'),evaluate(b,projection,'z','b'))
  assert(!exposed(hidden(point,'b')))
  assert.equal(generics.size,total)
  assert.equal(total,6+2*(6+2*6**2)**2)
  assert.equal(visible,5+2*(5+2*5**2)**2)
  assert.equal(diagonals.size,5+2*(5+2*5**2)**2)
  // At height one either fixed projection admits 60 choices, their
  // intersection 55. An S root checks a different child on each test.
  assert.equal(erased,5+60**2+55**2-visible)
  return {total,visible,samples,erased,diagonalForms:diagonals.size}
}
