import {generate, offers} from './generate.mjs'

// A finite execution is a tagged table. For sums use (index, value);
// for sections use vectors. A table supports arbitrary dependent cases
// by one entry per value. The bound applies also to intermediate tables.
export function table(keep, widths) {
  if (keep === 0)
    return widths.flatMap((w,i) => Array.from({length:w}, (_,j) => [i,j]))
  if (keep !== 1) throw Error('Bad prefix')
  return widths.reduce((rows,w) =>
    rows.flatMap(r => Array.from({length:w}, (_,j) => [...r,j])), [[]])
}

// Compute all possible widths without expanding all families. The table
// order is immaterial. Retain one derivation for each reachable cardinal.
export function finiteClosure(start, keeps, cap) {
  const proofs = new Map(start.map(n => [n, {leaf:n}]))
  let changed = true
  while (changed) {
    const widths = [...proofs.keys()].sort((a,b) => a-b)
    changed = false
    for (const keep of keeps) {
      let sums = new Map([[keep, []]]) // additive/multiplicative unit
      for (let len=0; len<=widths.at(-1); ++len) {
        if (widths.includes(len)) for (const [n, fibers] of sums) {
          if (proofs.has(n)) continue
          if (table(keep, fibers).length !== n) throw Error('Bad table witness')
          proofs.set(n, {keep, owner:len, fibers})
          changed = true
        }
        const next = new Map()
        for (const [total, args] of sums) for (const w of widths) {
          const n = keep ? total*w : total+w
          // An oversized product could only return via zero. In that
          // case zero is already an available width.
          if (n<=cap && !next.has(n)) next.set(n, [...args,w])
        }
        sums = next
      }
    }
  }
  return proofs
}

// Optional broader public conversion. Restrict a disjoint graph to any
// one component by empty/unit fibers, then assemble represented finite
// lists by dependent sums. Only graph questions in this budget are tested.
export function graphCodes(generators, tables, queries) {
  const free = new Set(generators.map(g => g.id))
  if (!tables.has(0)) return free
  const ranks = new Set([0,...generators.flatMap(g => g.ranks)])
  for (const g of queries)
    if (tables.has(g.ranks.length) && g.ranks.every(r => ranks.has(r))) free.add(g.id)
  return free
}

export function observer({width, separate, univalence, regroup, compiler}, list) {
  const cache = new Map()
  return installed => {
    const tests = new Set()
    const sizes = [1]
    const keeps = []
    for (const a of installed) switch (a.kind) {
      case 'repair': break // a local obligation, no new reusable sort
      case 'prefix': keeps.push(a.keep); tests.add(a.id); break
      case 'finite': sizes.push(a.size); break
      case 'graph':
      case 'tree': tests.add(a.id); break
      default: throw Error('Unknown schema')
    }
    const key = JSON.stringify([sizes.sort(), keeps.sort()])
    if (!cache.has(key)) cache.set(key, finiteClosure(sizes, keeps, width))
    const tables = cache.get(key)
    // Sensitivity control only. Count the all-displays substitution
    // compiler as a separate service. Public.assemble builds it from the
    // two operations; derive recovers both with the old unit. This is an
    // extra weighting of a conjunction, not independently established value.
    if (compiler && keeps.includes(0) && keeps.includes(1)) tests.add('over')
    if (regroup && keeps.includes(0))
      for (const id of graphCodes(installed.filter(a => a.kind==='graph'), tables,
                                  list.filter(a => a.kind==='graph'))) tests.add(id)
    for (const n of tables.keys()) {
      tests.add('F'+n)
      // Optional distinct public test. A split injection of k external
      // labels into SOME public finite table, without exhaustiveness.
      if (separate) for (let k=1; k<=n; ++k) tests.add('S'+k)
    }
    // One existential test, independent of the names and number of covers.
    // In this fragment the only declared sources of loop labels are free
    // graph generators. A finite permutation moves a value iff n >= 2
    // is possible and a nonidentity label is chosen. See emitted proof.
    if (univalence && installed.some(x => x.kind==='graph') &&
        sizes.some(n => n>=2)) tests.add('motion')
    return tests
  }
}

export function mode(agenda) {
  if (!agenda.covered || agenda.entries.some(x => !['old','missing'].includes(x)))
    return 'pending'
  return agenda.entries.includes('missing') ? 'debt' : 'open'
}

export function dominates(y,x) {
  return y.cost<=x.cost && (y.cost<x.cost || y.gain.size>x.gain.size) &&
         [...x.gain].every(q => y.gain.has(q))
}

export function sieve(which, candidates, scale, denominator = 1) {
  if (!['open','debt','pending'].includes(which)) throw Error('Unknown regime')
  if (which === 'pending') return {result:'pending', sufficient:[], prime:[], eligible:[]}
  const debt = which === 'debt'
  const sufficient = candidates.filter(x => debt ? x.fills :
    x.gain.size>0 && scale*x.gain.size >= denominator*x.cost)
  const prime = sufficient.filter(x => (!debt || x.connected) &&
    !sufficient.some(y => y.items.length < x.items.length &&
                          y.items.every(a => x.items.includes(a))))
  const eligible = prime.filter(x => debt || !prime.some(y => dominates(y,x)))
  if (!debt && sufficient.length && !eligible.length) throw Error('Broken finite descent')
  const result = eligible.length ? 'advance' : debt ? 'blocked' : 'relative-stop'
  return {result,sufficient,prime,eligible}
}

export function laboratory(acts, config) {
  const {width,budget,scale,denominator=1} = config
  if (![width,budget,denominator].every(n => Number.isSafeInteger(n) && n>=1) ||
      !Number.isSafeInteger(scale) || scale<0 ||
      width<budget-1) throw Error('Invalid finite profile')
  const space = generate(acts,config)
  const {list} = space
  const all = [...offers(list,budget)]
  const obs = observer(config,list)
  function survey(installed) {
    // Exactly one question per owner with a registered introduction
    // contract. New free extensions are atomic, including their eliminators.
    const complete = installed.some(a => a.kind === 'repair')
    return mode({covered:true, entries:[complete ? 'old' : 'missing']})
  }
  function frontier(installed) {
    const which = survey(installed)
    const before = obs(installed)
    const candidates = []
    for (const x of all) {
      if (x.items.some(a => installed.includes(a))) continue
      const filled = x.items.some(a => a.kind==='repair')
      const after = obs(installed.concat(x.items))
      const gain = new Set([...after].filter(t => !before.has(t)))
      candidates.push({...x, gain, fills:filled, connected:filled && x.items.length===1})
    }
    return {which, before, candidates, ...sieve(which,candidates,scale,denominator)}
  }
  return {space,all,obs,frontier}
}
