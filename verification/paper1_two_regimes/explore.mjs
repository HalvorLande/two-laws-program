import {laboratory} from './model.mjs'
import {createHash} from 'node:crypto'

const key = xs => [...xs].sort().join('|')
const hash = s => createHash('sha256').update(s).digest('hex')
const names = xs => xs.map(x => x.id)

// Enumerate the quotient DAG of installed declarations, retaining every
// eligible edge. Marginal judgments depend on the whole installed basis,
// not chronology. Count histories with arbitrary precision.
export function explore(acts, config) {
  const {space, all, frontier} = laboratory(acts,config)
  const dag = new Map(), ends = new Map()
  const digest = createHash('sha256')
  let edges=0, comparisons=0, primePackages=0, pruned=0, dominated=0
  let initial, open
  const summary = f => f.candidates.map(x => ({
    id:x.id, cost:x.cost, gain:[...x.gain].sort(),
    verdict:f.eligible.includes(x) ? 'eligible' : f.prime.includes(x) ? 'dominated'
          : f.sufficient.includes(x) ? 'not-prime-or-connected' : 'insufficient'
  }))

  function visit(installed, path) {
    const id = key(names(installed))
    if (dag.has(id)) return dag.get(id)
    const f = frontier(installed)
    if (f.result==='blocked' || f.result==='pending') throw Error(f.result)
    if (path.length===0) initial=summary(f)
    if (f.which==='open' && open===undefined) open=summary(f)
    comparisons += f.candidates.length
    primed(f)
    const node={id, profile:key(f.before), next:new Map(), tip:new Set(), histories:0n}
    dag.set(id,node)
    digest.update(JSON.stringify([id, node.profile, f.which, summary(f)])+'\n')
    if (f.result==='relative-stop') {
      node.histories=1n
      node.tip.add(node.profile)
      if (!ends.has(node.profile))
        ends.set(node.profile,{profile:[...f.before].sort(),bases:0,witness:path})
      ends.get(node.profile).bases++
    } else for (const c of f.eligible) {
      const child=visit(installed.concat(c.items), [...path,c.id])
      edges++
      node.next.set(c.id,child)
      node.histories+=child.histories
      for (const p of child.tip) node.tip.add(p)
    }
    return node
  }
  function primed(f) {
    primePackages+=f.prime.filter(x=>x.items.length>1).length
    pruned+=f.sufficient.length-f.prime.length
    dominated+=f.prime.length-f.eligible.length
  }
  const root=visit([],[])
  // Count actual local squares, and separately whether two outgoing
  // histories can ever end at the same observable profile.
  let pairs=0, squares=0, unjoinable=0
  for (const v of dag.values()) {
    const choices=[...v.next]
    for (let i=0; i<choices.length; i++) for(let j=0; j<i; ++j) {
      pairs++
      const [x,b]=choices[i], [y,c]=choices[j]
      if (b.next.has(y) && b.next.get(y)===c.next.get(x)) squares++
      if (![...b.tip].some(t=>c.tip.has(t))) unjoinable++
    }
  }
  const endpoints = [...ends.values()].sort((a,b)=>key(a.profile).localeCompare(key(b.profile),'en'))
  return {config,raw:space.raw,atoms:space.list.length,offers:all.length,
    debtChoices:initial.filter(x=>x.verdict==='eligible').map(x=>x.id),
    firstOpen:open.filter(x=>x.verdict==='eligible').map(x=>x.id),
    nodes:dag.size,edges,assessments:comparisons,primePackages,pruned,dominated,
    pairs,squares,unjoinable, histories:String(root.histories),
    terminalBases:endpoints.reduce((n,e)=>n+e.bases,0),
    profiles:ends.size,common:endpoints[0].profile.filter(t=>endpoints.every(e=>e.profile.includes(t))),
    censusSHA256:digest.digest('hex'),endpoints,
    frontiers:{debt:initial,open},dag}
}

export {hash}
