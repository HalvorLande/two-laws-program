// Downstream only. No call in the grammar, selector, or search reads
// these questions. New capabilities can first appear by compilation.
export const tests = ['D0','D1','T(0,1)','T(0,2)','F2','G(1)','motion']

export function assess({dag, common}) {
  const pairs=new Map()
  const nodes=[...dag.values()].sort((a,b)=>a.id.split('|').length-b.id.split('|').length)
  const counts=new Map([['',1n]])
  const answer={historyCount:'0', firstOpenJoint:'0', gainedJointly:'0', strictBefore:{}}
  const seen = v => new Set(v.profile.split('|').filter(t=>tests.includes(t)))
  for (const v of nodes) {
    const nv=counts.get(v.id), here=seen(v)
    if (!v.next.size) answer.historyCount=String(BigInt(answer.historyCount)+nv)
    for (const w of v.next.values()) {
      const then=seen(w)
      const paths=nv*w.histories
      counts.set(w.id,(counts.get(w.id)??0n)+nv)
      const added=[...then].filter(t=>!here.has(t))
      if (added.includes('D0') && added.includes('D1')) {
        answer.gainedJointly=String(BigInt(answer.gainedJointly)+paths)
        if (v.id==='E') answer.firstOpenJoint=String(BigInt(answer.firstOpenJoint)+paths)
      }
      for (const a of here) for(const b of added) {
        const k=a+' < '+b
        pairs.set(k,(pairs.get(k)??0n)+paths)
      }
    }
  }
  for (const a of tests) for(const b of tests) {
    if (a===b || !common.includes(a) || !common.includes(b)) continue
    const k=a+' < '+b
    answer.strictBefore[k]=String(pairs.get(k)??0n)
  }
  return answer
}
