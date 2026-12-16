// Additional checks on the original four states, independent of the
// triple representation. Words and longer programs execute left to right.
import assert from 'node:assert/strict'

const I = [0,1,2,3], q = [1,0,3,2], view = [0,0,1,1]
const then = (a,b) => a.map(x=>b[x])
const inverse = a => I.map(x=>a.indexOf(x))
const id = a => a.join('')
const row = t => id(then(t,view))
const after = (t,g) => row(then(t,g))
const combine = (a,b) => a.map((t,i)=>then(t,b[i]))
const key = a => a.map(id).join(',')
const rows = a => a.map(row).join(',')

// Close actions on the actual states for a list of environments.
// A program must be the same word across every environment.
function closure(generators) {
  const initial = generators[0].map(()=>I)
  const states = new Map([[key(initial),initial]])
  for (const a of states.values()) for (const letter of generators) {
    const next = combine(a,letter)
    if (!states.has(key(next))) states.set(key(next),next)
  }
  return [...states.values()]
}

function checkRights(g) {
  const gi = inverse(g)
  const actions = closure([[q],[g]]).map(([t])=>t)
  const put = t => then(gi,t)
  const audit = t => row(t)+row(inverse(t))
  const shift = t => row(inverse(t))+row(inverse(put(t)))
  const size = f => new Set(actions.map(f)).size
  assert.deepEqual([size(row),size(audit),size(shift),actions.length],[6,10,12,12])
  for (const t of actions) {
    assert.deepEqual(inverse(put(inverse(t))),then(t,g))
    for (const s of actions) {
      if (row(s)===row(t)) {
        for (const h of actions) assert.equal(row(then(h,t)),row(then(h,s)))
      }
      if (audit(s)===audit(t)) assert.equal(audit(inverse(s)),audit(inverse(t)))
    }
  }
  assert.equal(audit(I),audit(q))
  assert.notEqual(audit(put(I)),audit(put(q)))
  assert.notEqual(after(I,g),after(q,g))
}

function checkBlocks(g) {
  const block = [[g,q,g,g],[g,g,q,g]].map(w=>w.reduce(then,I))
  for (let n=0; n<=8; n++) {
    const family = Array.from({length:2**n},(_,x)=>{
      let t=I, parity=0
      for (let j=0; j<n; j++) {
        const bit = (x>>j)&1
        t=then(t,block[bit])
        parity ^= bit
      }
      for (const i of I) {
        assert.equal(view[t[i]],view[i]^(n&1))
        assert.equal(view[inverse(t)[i]],view[i]^(n&1))
        assert.equal(view[g[t[i]]],view[g[i]]^parity)
      }
      return after(t,g)
    })
    // Each bit remains individually decisive on every execution.
    for (let x=0; x<family.length; x++) for (let j=0; j<n; j++) {
      assert.notEqual(family[x],family[x^(1<<j)])
    }
  }
}

// Enumerate simultaneous valuations. No conditional on the choice is
// available in this grammar. Every occurrence reuses its port's binding.
function checkPrograms(g,n) {
  const m = 2**n
  const fixed = Array(m).fill(g), old = Array(m).fill(q)
  const port = Array.from({length:n},(_,j)=>
    Array.from({length:m},(_,b)=>(b>>j)&1 ? then(g,g) : g))
  // Bind first. One late word ggX_j reads the j-th relative choice
  // from the same calibrated start, with no further suffix.
  const start = I.find(i=>view[i]===0 && view[g[i]]===1)
  assert.notEqual(start,undefined)
  const recovered = new Set()
  for (let b=0; b<m; b++) {
    const bits = port.map(letters=>view[letters[b][g[g[start]]]])
    assert.equal(bits.reduceRight((acc,bit)=>2*acc+bit,0),b)
    recovered.add(id(bits))
  }
  assert.equal(recovered.size,m)
  const all = closure([fixed,old,...port])
  const finished = new Set(all.map(rows))
  const prefixes = new Set(all.map(a=>rows(a)+'|'+rows(combine(a,fixed))))
  const flips = all.filter(a=>a.every(t=>id(t)===id(I) || id(t)===id(q)))
  assert.equal(flips.length,2**m)
  assert.equal(new Set(flips.map(a=>rows(combine(a,fixed)))).size,2**m)
  assert.equal(finished.size,3**(n+1)*2**m)
  assert.equal(all.length,3**(n+1)*4**m)
  assert.equal(prefixes.size,all.length)
  // Actions that descend to the individual orbit labels must be
  // independent of every relative binding.
  assert.equal(all.filter(a=>a.every(t=>id(t)===id(a[0]))).length,12)
  assert.equal([...finished].filter(r=>new Set(r.split(',')).size===1).length,6)
  if (n>0) {
    // Tie every port to the same binding. The effective arity drops to one.
    const diagonal = all.map(a=>[a[0],a[m-1]])
    assert.equal(new Set(diagonal.map(key)).size,144)
    assert.equal(new Set(diagonal.map(rows)).size,36)
  }
  // Now all n+1 ports arrive late. Simultaneously complementing their
  // choices is a single old renaming. No fixed reference command is stored.
  const late = [fixed,...port].map(a=>[...a,...a.map(inverse)])
  const free = closure([[...old,...old],...late])
  assert.equal(free.length,all.length)
  assert.equal(new Set(free.map(rows)).size,finished.size)
  const renaming = [I,q,[1,0,2,3],[0,1,3,2]].find(h=>id(then(h,g))===id(then(inverse(g),h)))
  assert.ok(renaming)
  for (const a of free) for (let i=0; i<m; i++) {
    assert.deepEqual(then(renaming,a[m+i]),then(a[i],renaming))
  }
  return [flips.length,finished.size,all.length]
}

export function checkContinuation(winners) {
  const counts = []
  for (const g of winners) {
    assert.ok(winners.some(t=>id(t)===id(then(g,g))))
    checkRights(g)
    checkBlocks(g)
    counts.push([0,1,2].map(n=>checkPrograms(g,n)))
  }
  assert.equal(counts.length,8)
  for (const c of counts) assert.deepEqual(c,counts[0])
  console.log('Continuation: 6 current, 10 inverse audit, 12 joint. All block words through 8.')
  console.log('Relative ports n=0,1,2 [conditional flips, final, full]:',JSON.stringify(counts[0]))
}
