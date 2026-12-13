// Post-selection diagnostic. Never queried by the grammar or selector.
// A transaction is one accepted edge (including owner repair). A bundle
// can introduce several capabilities at the same transaction.
import assert from 'node:assert/strict'
import fs from 'node:fs'
import {explore} from './explore.mjs'

// Fixing every entry pointwise forbids a moving self-equivalence.
// On the bare carrier a transposition of any two entries suffices.
function moves(n, marked) {
  return !marked && n >= 2
}

function observe(profile, marked) {
  const tests = profile.split('|')
  const table = tests.some(t => /^F\d+$/.test(t) && moves(Number(t.slice(1)), marked))
  const graph = tests.some(t => /^G\([\d,]+\)$/.test(t) &&
    t.slice(2,-1).split(',').some(rank => Number(rank) > 0))
  return {table, graph}
}

function order(t,g) {
  if (!t) return g ? 'graphOnly' : 'neither'
  if (!g) return 'tableOnly'
  return t === g ? 'together' : t < g ? 'tableFirst' : 'graphFirst'
}

function add(hist,key,n) {
  hist.set(key, (hist.get(key) ?? 0n) + n)
}

// Propagate one layer at a time because the same installed basis may
// be reached at multiple depths. Zero means the event has not occurred.
function census(root, marked) {
  assert.deepEqual(observe(root.profile, marked), {table:false, graph:false})
  const joint = new Map()
  let current = new Map([[root,new Map([['0,0',1n]])]])
  for (let depth=1; current.size; depth++) {
    const next = new Map()
    for (const [node,hist] of current) {
      if (!node.next.size)
        for (const [key,n] of hist) add(joint,key,n)
      for (const child of node.next.values()) {
        if (!next.has(child)) next.set(child,new Map())
        const {table,graph} = observe(child.profile,marked)
        for (const [key,n] of hist) {
          const [t,g] = key.split(',').map(Number)
          assert.ok((!t || table) && (!g || graph), 'Capabilities must persist')
          add(next.get(child),[t || (table ? depth : 0),g || (graph ? depth : 0)].join(','),n)
        }
      }
    }
    current = next
  }
  const counts = {tableFirst:0n, graphFirst:0n, together:0n, tableOnly:0n, graphOnly:0n, neither:0n}
  const graphTimes = new Map()
  for (const [key,n] of joint) {
    const [t,g] = key.split(',').map(Number)
    counts[order(t,g)] += n
    add(graphTimes,g,n)
  }
  assert.equal(Object.values(counts).reduce((a,b)=>a+b),root.histories)
  return {counts,graphTimes,joint:Object.fromEntries(joint)}
}

// Independent controls. Test a multi-digit width, a graph with an isolated
// point, and a diamond sharing the same terminal at two different depths.
assert.deepEqual(observe('F0|F1|S3|G(0,0)',false),{table:false,graph:false})
assert.deepEqual(observe('F12|G(0,2)',false),{table:true,graph:true})
assert.deepEqual(observe('F12|G(0,2)',true),{table:false,graph:true})
const state = (profile,...xs) => ({profile,next:new Map(xs.entries())})
const end = state('F3|G(1)')
const start = {...state('F1',end,state('F3',end),state('G(1)',end),state('F3'),state('G(1)'),state('F1')),
               histories:6n}
assert.deepEqual(census(start,false).joint,{'1,1':1n,'1,2':1n,'2,1':1n,'1,0':1n,'0,1':1n,'0,0':1n})
assert.deepEqual(census(start,true).joint,{'0,1':3n,'0,2':1n,'0,0':2n})

const read = name => JSON.parse(fs.readFileSync(new URL(name,import.meta.url),'utf8'))
const {boundary,runs} = read('results.json')
assert.deepEqual(boundary,read('b3.json'))
const results = {}
for (const [label,receipt] of Object.entries(runs)) {
  const run = explore(boundary,receipt.config)
  assert.equal(run.censusSHA256,receipt.censusSHA256)
  assert.equal(run.histories,receipt.histories)
  // The aggregate threshold can be checked against the primitive basis.
  // Starting at widths 0 and 1, totals/sections stay there. Regrouping
  // never invents a positive rank. No claim about individual widths.
  for (const {id,profile} of run.dag.values()) {
    const bare = observe(profile,false)
    assert.deepEqual(bare,observe(id,false))
    assert.equal(profile.split('|').includes('motion'),
                 receipt.config.univalence && bare.table && bare.graph)
  }
  const root = run.dag.get('')
  const bare = census(root,false), fixed = census(root,true)
  assert.deepEqual(bare.graphTimes,fixed.graphTimes)
  assert.equal(fixed.counts.graphOnly+fixed.counts.neither,root.histories)
  results[label] = {histories:root.histories,bare:bare.counts,marked:fixed.counts,
                    firstTableAndGraph:bare.joint}
}
if (process.argv.includes('--json')) {
  // Keys in firstTableAndGraph give transaction numbers "table,graph".
  // Zero in the terminal histogram means absent for that whole history.
  console.log(JSON.stringify(results,(_,v)=>typeof v==='bigint' ? String(v) : v,2))
} else {
  console.log('Bare finite tables. Each column counts maximal histories.')
  console.log('Run                        total      T<G      G<T      T=G   T only   G only  neither')
  for (const [label,{histories,bare}] of Object.entries(results))
    console.log(label.padEnd(23),[histories,...Object.values(bare)].map(n=>String(n).padStart(8)).join(' '))
  console.log('T = table permitting a moving bijection. G = graph of positive cycle rank.')
  console.log('Fixing all table entries makes T absent in every run. G times are unchanged.')
  console.log('Use --json for joint first transaction counts (repair is 1, absent is 0).')
}
