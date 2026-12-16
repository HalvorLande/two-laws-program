// Oriented public constructor steps, separate from stock conversion.
// An edge spends one specified instance R(a,*) -> a at a nonempty
// subset of identical occurrences. B(x) models E P v x with fresh P,v.
import assert from 'node:assert/strict'

const point='*', hole='u', r='R**'

// Prefix codes mark actual subtree boundaries unambiguously. Generate all
// trees of height <= depth and compute their normal forms bottom up.
function trees(leaves,depth) {
  let rows=new Map(leaves.map(t=>[t,{nf:t,height:0}]))
  for (let h=1;h<=depth;h++) {
    const next=new Map(rows)
    for (const [a,left] of rows) for (const [b,right] of rows) {
      if (1+Math.max(left.height,right.height)!==h) continue
      const nf=right.nf===point ? left.nf : 'R'+left.nf+right.nf
      next.set('R'+a+b,{nf,height:h})
    }
    rows=next
  }
  return rows
}

// Independently parse this source and group its redexes by exact receipt.
// Occurrences of the same finite subtree cannot properly contain each other.
function* steps(t) {
  const sites=new Map()
  function walk(i) {
    if (t[i]!=='R') return i+1
    const middle=walk(i+1), end=walk(middle)
    if (t[middle]===point) {
      const source=t.slice(i,end)
      if (!sites.has(source)) sites.set(source,[])
      sites.get(source).push(i)
    }
    return end
  }
  assert.equal(walk(0),t.length)
  for (const [source,positions] of sites) {
    const target=source.slice(1,-1)
    for (let mask=1;mask<2**positions.length;mask++) {
      let output='', start=0, count=0
      for (let j=0;j<positions.length;j++) if (mask & (1<<j)) {
        const i=positions[j]
        assert(i>=start)
        output+=t.slice(start,i)+target
        start=i+source.length
        count++
      }
      yield {source,count,result:output+t.slice(start)}
    }
  }
}

function openCheck() {
  const rows=trees([point,hole],3)
  const nf=t=>rows.get(t).nf, close=t=>t.replaceAll(hole,point)
  const forms=new Set(), closed=new Set()
  let moves=0, single=0, equalOpen=0, equalClosed=0, equalBoth=0
  for (const [t,row] of rows) {
    forms.add(row.nf)
    closed.add(close(t))
    assert.equal(nf(close(t)),point)
    assert.equal(nf(close(row.nf)),point)
    let exits=0
    for (const {count,result} of steps(t)) {
      assert.equal(t.length-result.length,2*count)
      assert.equal(nf(result),row.nf)
      if (count===1) single++
      moves++
      exits++
    }
    assert.equal(exits===0,t===row.nf)
    // Compare open public reduction with literal stock equality after closing.
    for (const s of rows.keys()) {
      const a=row.nf===nf(s), b=close(t)===close(s)
      equalOpen+=a
      equalClosed+=b
      equalBoth+=a&&b
    }
  }
  const L='R*u', D='Ruu'
  assert.equal(close(L),close(D))
  assert.notEqual(nf(L),nf(D))
  assert.equal(nf('Ru*'),nf(hole))
  assert.notEqual(close('Ru*'),close(hole))
  return {trees:rows.size,moves,single,openForms:forms.size,closedStock:closed.size,
          pairs:rows.size**2,equalOpen,equalClosed,equalBoth}
}

// Reverse BFS computes every source distance from its terminal in one pass.
// Retain all available schedules, including contractions above other redexes.
function distances(rows,outer,allow) {
  const end=outer?'v':point, before=new Map()
  function edge(a,b) {
    if (!before.has(b)) before.set(b,new Set())
    before.get(b).add(a)
  }
  for (const [a,moves] of rows) for (const move of moves) if (allow(move))
    edge(outer?'B'+a:a,outer?'B'+move.result:move.result)
  if (outer) edge('B*',end)
  const queue=[end], dist=new Map([[end,0]])
  for (let i=0;i<queue.length;i++) {
    const b=queue[i]
    for (const a of before.get(b)??[]) if (!dist.has(a)) {
      dist.set(a,dist.get(b)+1)
      queue.push(a)
    }
  }
  assert.equal(dist.size,rows.size+Number(outer))
  return dist
}

function groundCheck() {
  const trees4=trees([point],4)
  const rows=new Map()
  let moves=0, single=0, reuse=0, maxSaving=0, naiveTotal=0, bestTotal=0
  for (const [t,row] of trees4) {
    const options=[...steps(t)]
    for (const {count,result} of options) {
      assert.equal(t.length-result.length,2*count)
      assert.equal(trees4.get(result).nf,row.nf)
      moves++
      if (count===1) single++
    }
    // Explicit optimal candidate using every leaf redex in each round.
    let current=t
    for (let i=0;i<row.height;i++) {
      const next=current.replaceAll(r,point)
      assert.notEqual(next,current)
      current=next
    }
    assert.equal(current,point)
    rows.set(t,options)
  }
  for (const outer of [false,true]) {
    const one=distances(rows,outer,m=>m.count===1)
    const best=distances(rows,outer,()=>true)
    const fixed=distances(rows,outer,m=>m.source===r)
    for (const [t,{height}] of trees4) {
      const start=outer?'B'+t:t
      const naive=one.get(start), cost=best.get(start)
      assert.equal(naive,(t.length-1)/2+Number(outer))
      assert.equal(cost,height+Number(outer))
      assert.equal(fixed.get(start),cost)
      if (!outer) {
        reuse+=cost<naive
        maxSaving=Math.max(maxSaving,naive-cost)
        naiveTotal+=naive
        bestTotal+=cost
      }
    }
  }
  return {trees:rows.size,moves,single,reuse,maxSaving,naiveTotal,bestTotal}
}

// A live normal form ends on the right in u. Substitution of another
// such form therefore creates no constructor step. A ground input
// collapses every tree to the point. Work on canonical classes here.
function observationCheck() {
  const classes=[...new Set([...trees([point,hole],3).values()].map(x=>x.nf))]
  const plug=(t,c)=>c===point ? point : t.replaceAll(hole,c)
  const probes=['R*u','Ruu']
  let factors=0, projections=0, tested=0, failures=0
  for (const t of classes) {
    const image=new Set(classes.map(c=>plug(t,c)))
    for (const s of classes) {
      // Brute-force all candidate fillers through depth three.
      // A live filler appears as a subtree of the normal target.
      const possible=image.has(s), easy=t===s || s===point
      factors+=possible
      projections+=easy
      if (easy) assert(possible)
      let ok=true
      const trial=(g,a,h,b)=>{
        const result=(u,j,x)=>plug(j,plug(u,x))
        assert.equal(result(t,g,point),result(t,h,point))
        assert.equal(result(t,g,a),result(t,h,b))
        tested++
        if (result(s,g,a)!==result(s,h,b)) {
          failures++
          ok=false
        }
      }
      if (t===point) trial(hole,hole,hole,point)
      else for (const c of probes) trial(plug(t,c),hole,hole,plug(c,t))
      assert.equal(ok,easy)
    }
  }
  const L='R*u', D='Ruu'
  assert.equal(plug(L,D),'R*Ruu')
  assert(!classes.some(c=>plug(L,c)===D))
  return {classes:classes.length,pairs:classes.length**2,factors,projections,tested,failures}
}

export function checkTransport() {
  const open=openCheck(), ground=groundCheck()
  assert.deepEqual(open,{trees:1446,moves:2866,single:2318,openForms:184,closedStock:26,
    pairs:2090916,equalOpen:30642,equalClosed:163220,equalBoth:2510})
  assert.deepEqual(ground,{trees:677,moves:15406,single:3406,reuse:661,maxSaving:11,
    naiveTotal:6136,bestTotal:2674})
  const readers=observationCheck()
  assert.deepEqual(readers,{classes:184,pairs:33856,factors:593,projections:367,tested:67528,failures:66767})
  return {open,ground,readers}
}
