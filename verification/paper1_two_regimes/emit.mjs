// Produce a checkable term for each admitted schema, not just its name.
// Ambient Cubical Agda is the certificate checker. Its own operations are
// not enumerated as newly available public primitives.
const range = n => Array.from({length:n},(_,i)=>i)
const app = (f, xs) => [f,...xs].join(' ')
const bind = (xs, ty) => xs.length ? ['('+xs.join(' ')+' : '+ty+')'] : []
const arrow = (...parts) => parts.flat().join(' → ')

function prefix(keep) {
  if (keep===0) return `module _ (A : Type₀) (P : A → Type₀) where
  record C : Type₀ where
    constructor pair
    field first : A
          second : P first
  open C
  β₁ : (x : A) (v : P x) → first (pair x v) ≡ x
  β₁ x v = refl
  β₂ : (x : A) (v : P x) → second (pair x v) ≡ v
  β₂ x v = refl`
  if (keep===1) return `module _ (A : Type₀) (P : A → Type₀) where
  C : Type₀
  C = (x : A) → P x
  intro : ((x : A) → P x) → C
  intro f x = f x
  observe : C → (x : A) → P x
  observe f x = f x
  β : (f : (x : A) → P x) (x : A) → observe (intro f) x ≡ f x
  β f x = refl`
  throw Error('Unknown prefix')
}

function inductive(a) {
  const types = a.arities ?? range(a.ranks?.length ?? a.size).map(()=>0)
  const points = types.map((arity,i) => {
    const args = range(arity).map(k=>'x'+k)
    const lhs = app('k'+i,args)
    return {args,lhs,decl:'  k'+i+' : '+arrow(args.map(()=>'C'),'C'),
      step:'(b'+i+' : '+arrow(bind(args,'C'),args.map(x=>'P '+x),'P ('+lhs+')')+')'}
  })
  const paths = (a.ranks ?? []).flatMap((r,i) => range(r).map(j => ({
    end:'k'+i, edge:'p'+i+'x'+j, val:'b'+i, section:'s'+i+'x'+j})))
  const body = ['data C : Type₀ where', ...points.map(t=>t.decl),
    ...paths.map(t=>'  '+t.edge+' : '+t.end+' ≡ '+t.end),
    '', 'module _ (P : C → Type₀)',
    ...points.map(t=>'         '+t.step),
    ...paths.map(t=>'         ('+t.section+' : PathP (λ i → P ('+t.edge+' i)) '+t.val+' '+t.val+')'),
    '         where','  ind : (x : C) → P x']
  const betas = []
  for (const [i,t] of points.entries()) {
    const rhs=app('b'+i,[...t.args,...t.args.map(x=>'(ind '+x+')')])
    const lhs='ind ('+t.lhs+')'
    body.push('  '+lhs+' = '+rhs)
    betas.push('  β'+i+' : '+arrow(bind(t.args,'C'),lhs+' ≡ '+rhs),
               '  '+app('β'+i,t.args)+' = refl')
  }
  if (!points.length) body.push('  ind ()')
  for (const t of paths) {
    body.push('  ind ('+t.edge+' i) = '+t.section+' i')
    betas.push('  β'+t.section+' : (i : I) → ind ('+t.edge+' i) ≡ '+t.section+' i',
               '  β'+t.section+' i = refl')
  }
  body.push(...betas)
  if (a.kind==='finite' && a.size>=2) {
    body.push('','perm : C → C', ...points.map((_,i)=>'perm k'+i+' = k'+(i<2?1-i:i)),
      'inv : (x : C) → perm (perm x) ≡ x', ...points.map((_,i)=>'inv k'+i+' = refl'),
      'exchange : C ≃ C','exchange = isoToEquiv (iso perm perm inv inv)',
      'bit : C → Bool','bit k0 = true','bit _ = false')
  }
  if (paths.length) {
    body.push('', 'module Label (Y : Type₀) (e : Y ≃ Y) where',
      '  family : C → Type₀', ...points.map((_,i)=>'  family k'+i+' = Y'),
      ...paths.map(t=>'  family ('+t.edge+' i) = ua e i'),
      '  motion : (w : Y) → subst family '+paths[0].edge+' w ≡ fst e w',
      '  motion w = uaβ e w')
  }
  return {text:body.join('\n'), path:paths[0]}
}

export function replay(list) {
  const lines = [`{-# OPTIONS --safe --cubical --guardedness #-}
module Replay where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Wall1.FixedJet using (reader; reader-lift)
open import Wall1.Connection using (request; Problem; restrict)`]
  const graphs=[], tables=[]
  for (const [i,a] of list.entries()) {
    const name='Case'+i
    const code=a.kind==='prefix' ? {text:prefix(a.keep)} : inductive(a)
    lines.push('', '-- '+a.id, 'module '+name+' where',
      code.text.split('\n').map(l=>l ? '  '+l : '').join('\n'))
    if (code.path) graphs.push({name,...code.path})
    if (a.kind==='finite' && a.size>=2) tables.push(name)
  }
  // Conditional control with externally supplied univalence and reader jet.
  // Every qualifying pair has a concrete moved point under the SAME action.
  let count=0
  for (const g of graphs) for (const t of tables) {
    lines.push('',`module Check${count++} where
  module W = ${g.name}.Label ${t}.C ${t}.exchange
  q : Problem
  q = request reader ${g.name}.C W.family ${g.name}.${g.end} ${g.name}.${g.edge} ${t}.k0
  moves : Problem.Motion q
  moves eq = false≢true (cong ${t}.bit (sym (W.motion ${t}.k0) ∙ eq))
  paid : Problem.Payment q
  paid = Problem.complete q moves (restrict reader-lift ${g.name}.C W.family)`)
  }
  return {source:lines.join('\n')+'\n', payments:count}
}
