// Inspect one reachable history, its gain witnesses and all competitors.
// This tool reads run settings only, then recomputes the frontier.
import fs from 'node:fs'
import {laboratory} from './model.mjs'
import {explore} from './explore.mjs'

const file=JSON.parse(fs.readFileSync(new URL('results.json',import.meta.url)))
const [label='cost-7-scale-2',...path]=process.argv.slice(2)
if (!Object.hasOwn(file.runs,label)) throw Error('Available runs: '+Object.keys(file.runs).join(', '))
const {config}=file.runs[label]
const {frontier}=laboratory(file.boundary,config)
let where=explore(file.boundary,config).dag.get(''), state=[]
for(const name of path) {
  const e=frontier(state).eligible.find(x=>x.id===name)
  if (!e) throw Error(name+' unavailable after '+where.id+'. Eligible: '+[...where.next.keys()].join(' '))
  state=state.concat(e.items)
  where=where.next.get(name)
  console.log(name,'cost',e.cost,'new tests',[...e.gain].sort().join(' '))
}
const f=frontier(state)
console.log('Public tests', [...f.before].sort().join(' '))
console.log('Census',f.which,f.result,'| continuations',String(where.histories),'| possible final profiles',where.tip.size)
if (f.result==='relative-stop') console.log('Only the specified finite cone has been exhausted.')
for (const x of f.candidates) {
  const verdict=f.eligible.includes(x) ? 'eligible' : f.prime.includes(x) ? 'dominated'
          : f.sufficient.includes(x) ? 'nonprime/unconnected' : 'insufficient'
  if (verdict==='insufficient' && !process.env.SHOW_ALL) continue
  console.log(verdict.padEnd(20),x.id.padEnd(16),'cost',x.cost,'gain',x.gain.size,[...x.gain].sort().join(' '))
}
