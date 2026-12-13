import fs from 'node:fs'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
import {explore,hash} from './explore.mjs'
import {generate} from './generate.mjs'
import {assess} from './assess.mjs'
import {replay} from './emit.mjs'

const read = f => fs.readFileSync(new URL(f,import.meta.url),'utf8').replaceAll('\r\n','\n')
const acts = JSON.parse(read('b3.json'))

// Controls are explicit changes of experiment, never inputs from
// a milestone file. Width restricts every intermediate finite query.
const plain = {budget:5,width:8,scale:5,denominator:1,prefixes:true,data:true,
               cells:false,separate:false,univalence:false,regroup:false,compiler:false}
const paths = {...plain,cells:true}
const rich = {...paths,univalence:true,regroup:true}
const runs = {}
function run(label,config,verbose=false) {
  const r = explore(acts,config)
  const assessment=assess(r)
  assert.equal(r.histories,assessment.historyCount)
  const {dag,frontiers,...s}=r
  if (verbose) s.frontiers=frontiers
  runs[label]={...s,assessment}
  console.log(label.padEnd(25),s.nodes,s.histories.padStart(9),s.terminalBases,s.profiles,
              s.unjoinable,s.firstOpen.join(' '))
}
console.log('Profile                   nodes histories bases profiles disjoint-forks first-open')
run('prefixes-only',{...plain,data:false})
run('ordinary',plain)
run('free-paths',paths)
run('univalent-direct',{...paths,univalence:true,scale:3})
run('restrict-and-reassemble',{...rich,scale:3})
run('full-budget-5',rich,true)
for (const budget of [6,7,8]) for (const scale of [1,2,3])
  run('cost-'+budget+'-scale-'+scale,{...rich,budget,scale})
for (const width of [6,12]) run('table-bound-'+width,{...rich,budget:7,scale:2,width})
run('more-table-tests',{...rich,budget:7,scale:2,separate:true})
for (const compiler of [false,true])
  run('compiler-'+compiler,{...rich,budget:7,scale:5,denominator:2,compiler},true)

// The tests do not depend on d. Every change in the comparisons can
// occur only at cost/gain, so sample all rational breakpoints, including
// the last (all positive gains suffice). A row spans [at,next).
function sweep(config) {
  const list=generate(acts,config).list
  const maxGain=config.width + list.filter(a=>!['repair','finite'].includes(a.kind)).length +
              Number(config.univalence) + Number(config.compiler) +
              (config.separate ? config.width-1 : 0)
  const gcd=(x,y)=> y ? gcd(y,x%y) : x
  const cuts=[[0,1]]
  for (let i=1;i<=config.budget;i++) for(let j=1;j<=maxGain;j++)
    if (gcd(i,j)===1) cuts.push([i,j])
  cuts.sort(([i,j],[p,q])=>i*q-p*j)
  const rows=[]
  for (const [scale,denominator] of cuts) {
    const r=explore(acts,{...config,scale,denominator})
    const prev=rows.at(-1)
    if (prev?.censusSHA256===r.censusSHA256) continue
    rows.push({at:[scale,denominator],nodes:r.nodes,histories:r.histories,bases:r.terminalBases,
      profiles:r.profiles,unjoinable:r.unjoinable,common:r.common,firstOpen:r.firstOpen,
      censusSHA256:r.censusSHA256})
  }
  return {config,cutCount:cuts.length,rows}
}

const sweeps = [plain,{...paths,univalence:true},rich].map(sweep)
const catalog = generate(acts,{...rich,budget:8})
const {source,payments}=replay(catalog.list)
const receipt={schema:1,boundary:acts,catalog,agda:{sourceSHA256:hash(source),payments},runs,sweeps}
const save = process.argv.includes('--write')
const target = new URL('results.json',import.meta.url)
if (save) fs.writeFileSync(target,JSON.stringify(receipt,null,2)+'\n')
else assert.deepEqual(receipt,JSON.parse(read('results.json')),'Census or certificate drift')
console.log(save?'Wrote results.json':'Reproduced results.json')
console.log(sweeps.map(x=>x.cutCount+' cuts / '+x.rows.length+' distinct censuses').join(', '))
if (process.argv.includes('--emit')) {
  const dir=new URL('../../_build/paper1/',import.meta.url)
  fs.mkdirSync(dir,{recursive:true})
  const output=new URL('Replay.agda',dir)
  fs.writeFileSync(output,source)
  console.log(fileURLToPath(output),catalog.list.length,'schemas,',payments,'payment checks')
}
