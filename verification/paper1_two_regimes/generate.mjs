// Only declarations enter as history. This is an explicit choice of free
// extension grammar, not a reconstruction of all possible type theories.
import { isDeepStrictEqual } from 'node:util'

export function parse(acts) {
  const [u, t, c] = acts
  if (acts.length !== 3 || !isDeepStrictEqual(u, {sort: 0, in: 1}) ||
      !isDeepStrictEqual(t, {typeIn: u.sort}) ||
      !isDeepStrictEqual(c, {introductionOf: 1, arguments: []}))
    throw Error('Unsupported boundary or level. Census unknown.')
  return {level: t.typeIn, arities: [c.arguments.length]}
}

// A constructor with r recursive arguments consumes 1+r slots. Enumerate
// all unordered signatures by nondecreasing arity, including the empty one.
export function* signatures(space, min = 0, arities = []) {
  yield arities
  for (let r = min; 1 + r <= space; ++r)
    yield* signatures(space - 1 - r, r, [...arities, r])
}

const sorted = xs => [...xs].sort((a,b) => a-b)
export function polynomial(arities) {
  // Every finite initial tree has a leaf. Without one the unmarked carrier
  // is empty. Recursive signatures with leaves retain their constructor API.
  if (!arities.includes(0)) return finite(0)
  if (!arities.some(Boolean)) return finite(arities.length)
  const a = sorted(arities)
  return {kind: 'tree', id: 'T(' + a.join(',') + ')', arities: a,
          cost: 1 + a.reduce((b,r) => b+1+r, 0)}
}

export function finite(n) {
  return {kind: 'finite', id: 'F' + n, size: n, cost: 1+n}
}

// Second grammar only. Generate all incidence choices, then contract a
// spanning forest. Vertices/edges carry no externally marked labels.
// Isolated points survive, and each remaining chord is a free loop.
export function graph(n, edges) {
  const parent = Array.from({length:n}, (_,i) => i)
  const root = i => parent[i] === i ? i : root(parent[i])
  for (const [a,b] of edges) {
    if (![a,b].every(x => Number.isInteger(x) && x >= 0 && x < n))
      throw Error('Dangling edge')
    parent[root(b)] = root(a)
  }
  const counts = new Map()
  for (let i=0; i<n; ++i) counts.set(root(i), (counts.get(root(i)) ?? 1) - 1)
  for (const [a] of edges) counts.set(root(a), counts.get(root(a))+1)
  const ranks = sorted(counts.values())
  if (!ranks.some(Boolean)) return finite(ranks.length)
  return {kind: 'graph', id: 'G(' + ranks.join(',') + ')', ranks,
          cost: 1 + ranks.reduce((b,r) => b+1+2*r, 0)}
}

function* incidences(n, slots, edges = [], first = 0) {
  if (slots < 2) return
  for (let i=first; i<n*n; ++i) {
    const next = [...edges, [Math.floor(i/n), i%n]]
    yield next
    yield* incidences(n, slots-2, next, i)
  }
}

export function generate(acts, {budget, cells, prefixes = true, data = true}) {
  const origin = parse(acts)
  const atoms = new Map()
  let raw = 0
  function add(x) {
    if (x.cost > budget) return
    ++raw
    atoms.set(x.id, x)
  }
  // The original binder is the only unpaid question. This is the same
  // elimination compiler as for a new signature, applied to an old owner.
  const repair = {kind:'repair', id:'E', arities:origin.arities, cost:1}
  add(repair)
  if (prefixes) {
    // Abstract the small owner and the small dependent motive. Substitute
    // into this two-entry display from every proper prefix. Charge one
    // formation, one introduction, one observation per omitted coordinate.
    const length = ['owner', 'fiber'].length
    for (let keep=0; keep<length; ++keep)
      add({kind:'prefix', id:'D'+keep, keep, cost:2 + length-keep})
  }
  if (data) for (const sig of signatures(budget-1)) add(polynomial(sig))
  if (cells) for (let n=1; n+3<=budget; ++n)
    for (const edges of incidences(n, budget-1-n)) add(graph(n, edges))
  // A new singleton has the old carrier. Only E can complete the old
  // owner's equation. Republishing the type adds no tests after repair.
  atoms.delete(polynomial(origin.arities).id)
  const list = [...atoms.values()].sort((a,b) => a.id < b.id ? -1 : a.id > b.id ? 1 : 0)
  return {origin, raw, list}
}

// All nonempty subsets up to an additive per-transaction bound, including
// packages with individually insufficient parts. A card array is immutable.
export function* offers(list, limit, start=0, items=[], cost=0) {
  for (let i=start; i<list.length; ++i) {
    const amount = cost + list[i].cost
    if (amount > limit) continue
    const next = [...items, list[i]]
    yield {items:next, cost:amount, id:next.map(x => x.id).join('+')}
    yield* offers(list, limit, i+1, next, amount)
  }
}
