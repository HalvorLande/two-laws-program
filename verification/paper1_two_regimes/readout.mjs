// Independent finite controls for the occurrence theorem and constant
// predicate transports. Stock conversion below leaves E opaque. Extra
// computation is confined to the literal Unit constructor and congruence.
import assert from 'node:assert/strict'

const inputs=['v','w','x','y']
const family=t=>['P',t]
const use=(motive,method,index)=>['E',motive,method,index]
const fork=(a,b)=>use('U',a,b)
const A=family('*')
const atom=x=>typeof x==='string'

// Generate the exact size layer with n uses of E, including those in
// P(B(t)). The bound local t may occur many times in the index B.
// Its descendants use the constant Unit motive, with no capture of t.
function enumerate(limit,rawLimit) {
  const U=[['*']], open=[['*','t']], P=[inputs], raw=[['*',...inputs]]
  for(let n=1;n<=limit;n++){
    U[n]=[]
    open[n]=[]
    P[n]=[]
    if(n<=rawLimit)raw[n]=[]
    for(let i=0;i<n;i++){
      for(const layer of [U,open])for(const a of layer[i])
        for(const b of layer[n-1-i])layer[n].push(fork(a,b))
      if(n<=rawLimit)for(const a of raw[i])for(const b of raw[n-1-i])
        raw[n].push(fork(a,b))
      for(let j=0;j<n-i;j++){
        const k=n-1-i-j
        for(const index of open[i]){
          const motive=family(index)
          for(const a of P[j])for(const b of U[k])P[n].push(use(motive,a,b))
          // No restriction on the types of either argument here.
          if(n<=rawLimit)for(const a of raw[j])for(const b of raw[k])
            raw[n].push(use(motive,a,b))
        }
      }
    }
  }
  return {U,P,raw}
}

// No object functions are introduced into the four-rule expressions.
// The only type-level application is P, and the only local variable
// in this grammar occurs in a motive index.
function instantiate(t,a) {
  if(t==='t')return a
  if(t==='*')return t
  assert.equal(t[1],'U')
  return fork(instantiate(t[2],a),instantiate(t[3],a))
}
function equal(a,b){
  if(a===b)return true
  return !atom(a)&&!atom(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]))
}
function compute(t) {
  if(atom(t))return t
  assert.equal(t[0],'E')
  const a=compute(t[2]), b=compute(t[3])
  return b==='*' ? a : use(t[1],a,b)
}
function infer(t,conversion,local=false){
  if(t==='*'||(t==='t'&&local))return 'U'
  if(atom(t))return inputs.includes(t)?A:null
  const [op,m,a,b]=t
  if(op!=='E'||infer(b,conversion,local)!=='U')return null
  const method=infer(a,conversion,local)
  if(m==='U')return method==='U'?'U':null
  if(m[0]!=='P'||infer(m[1],conversion,true)!=='U'||method?.[0]!=='P')return null
  const left=method[1], right=instantiate(m[1],'*')
  if(!equal(left,right)&&!(conversion&&equal(compute(left),compute(right))))return null
  return family(instantiate(m[1],b))
}
function sources(t,found=[]){
  if(atom(t)){
    if(inputs.includes(t))found.push(t)
  }else for(let i=1;i<t.length;i++)sources(t[i],found)
  return found
}
function usesLocal(t){
  return atom(t) ? t==='t' : t.some(usesLocal)
}
function rawCheck(U,P,raw){
  const rejected=[]
  for(const [n,terms] of raw.entries()){
    const got=new Set()
    for(const t of terms)if(infer(t,true))got.add(JSON.stringify(t))
    assert.equal(got.size,U[n].length+P[n].length)
    for(const layer of [U,P])for(const t of layer[n])assert(got.delete(JSON.stringify(t)))
    assert.equal(got.size,0)
    rejected.push(terms.length-U[n].length-P[n].length)
  }
  return rejected
}

// Independent annotated identity action. Q,q,z are reserved names,
// absent from the inserted four-rule trees. The motive P in a direct
// E call is kept distinct from its wrapped contextual presentation.
const lam=(name,domain,body)=>['lam',name,domain,body]
const app=(f,a)=>['app',f,a]
function plug(t,name,input) {
  if(atom(t))return t===name?input:t
  const [op,f,x,b]=t
  if(op==='lam')return lam(f,plug(x,name,input),f===name?b:plug(b,name,input))
  return t.map((e,i)=>i?plug(e,name,input):op)
}
function apply(f,a) {
  assert.equal(f[0],'lam')
  const t=plug(f[3],f[1],a)
  if(t[0]==='lam'&&t[2][0]==='app'){
    const [,g,x]=t[2]
    return lam(t[1],apply(g,x),t[3])
  }
  return t
}

function actions(resultType) {
  const predicate=lam('z',A,resultType)
  const rows=[]
  for(const motive of [A,'P',family('t')])for(const method of inputs){
    const left=use(motive,method,'*')
    const receipt=lam('Q',['pi',A,'Sort0'],lam('q',app('Q',left),'q'))
    assert.deepEqual(sources(receipt),[method])
    assert.equal(compute(left),method)
    const partial=apply(receipt,predicate)
    assert.deepEqual(partial,lam('q',resultType,'q'))
    assert.deepEqual(sources(partial),[])
    rows.push(partial)
  }
  return rows
}

// Check counts independently by size. For stock formation the method
// has some exact result P(s). If s has k forks, the motive index must
// recover s at the point. Marking j of the k+1 point leaves as t gives
// that many uses of the actual argument in the result index.
function sizes(max) {
  const unit=[1], payload=[4], fixed=[4], raw=[5]
  const stock=[new Map([[0,4]])]
  for(let n=1;n<=max;n++){
    unit.push(0)
    payload.push(0)
    fixed.push(0)
    raw.push(0)
    stock.push(new Map())
    for(let i=0;i<n;i++){
      unit[n]+=unit[i]*unit[n-1-i]
      raw[n]+=raw[i]*raw[n-1-i]
      for(let m=0;m<n-i;m++){
        const a=n-1-i-m
        const open=unit[i]*2**(i+1)
        payload[n]+=open*payload[m]*unit[a]
        fixed[n]+=unit[i]*fixed[m]*unit[a]
        raw[n]+=open*raw[m]*raw[a]
      }
      for(const [k,count] of stock[i]){
        const a=n-1-i-k
        if(a<0)continue
        let choose=1
        for(let j=0;j<=k+1;j++){
          const at=k+j*a
          stock[n].set(at,(stock[n].get(at)??0)+count*choose*unit[a])
          choose=choose*(k+1-j)/(j+1)
        }
      }
    }
  }
  return {unit,payload,fixed,raw,stock}
}
function expressions(){
  const {U,P,raw}=enumerate(6,3)
  const rejected=rawCheck(U,P,raw)
  const counts=layer=>layer.map(xs=>xs.length)
  const origins=Object.fromEntries(inputs.map(x=>[x,0]))
  const unit=actions('U'), payload=actions(A)
  let dependent=0, stock=0, exactPoint=0, conversions=0, selectors=0, transports=0
  for(const layer of [U,P])for(const terms of layer)for(const t of terms){
    const ty=infer(t,true), literal=infer(t,false)
    const result=compute(t)
    assert(ty)
    const source=sources(t)
    if(layer===U){
      assert.equal(ty,'U')
      assert.equal(literal,'U')
      assert.equal(result,'*')
      assert.equal(source.length,0)
    }else{
      assert.equal(ty[0],'P')
      assert.equal(compute(ty[1]),'*')
      assert.equal(source.length,1)
      assert.equal(result,source[0])
      origins[result]++
      if(usesLocal(t))dependent++
      if(literal){
        stock++
        assert(equal(literal,ty))
        if(equal(ty,A))exactPoint++
      }else conversions++
    }
    // P(*) as predicate result can need constructor conversion to
    // accept the given evidence. The counts above record that boundary.
    for(const partial of (layer===U?unit:payload)){
      const delivered=apply(partial,t)
      assert.equal(delivered,t)
      transports++
      if(layer===U){
        const selector=use(A,'x',delivered)
        assert.deepEqual(sources(selector),['x'])
        assert(equal(infer(selector,false),A))
        assert.equal(compute(selector),'x')
        selectors++
      }
    }
  }
  const tally={raw:counts(raw),rejected,unit:counts(U),payload:counts(P),
               origins,dependent,stock,exactPoint,conversions,transports,selectors}
  const expected=sizes(6),sum=a=>a.reduce((x,y)=>x+y,0)
  assert.deepEqual(tally.unit,expected.unit)
  assert.deepEqual(tally.payload,expected.payload)
  assert.deepEqual(tally.raw,expected.raw.slice(0,4))
  assert.equal(stock,sum(expected.stock.flatMap(row=>[...row.values()])))
  assert.equal(exactPoint,sum(expected.stock.map(row=>row.get(0)??0)))
  assert.equal(dependent,sum(expected.payload)-sum(expected.fixed))
  assert.equal(conversions,sum(expected.payload)-stock)
  for(const i of inputs)assert.equal(origins[i],sum(expected.payload)/4)
  assert.equal(transports,12*(sum(expected.payload)+sum(expected.unit)))
  assert.equal(selectors,12*sum(expected.unit))
  return tally
}

// Enumerate all client response pairs (answer on method 0, answer on
// method 1). Clients form constants, combine earlier results by any
// binary table and query using a method chosen from payload and seed.
const bit=[0,1]
const tables=Array.from({length:16},(_,k)=>(x,y)=>(k>>(2*x+y))&1)
function closure(action){
  const seen=new Set([0,3])
  for(let size=0;size!==seen.size;){
    size=seen.size
    for(const a of [...seen])for(const f of tables){
      const x=a>>1,y=a&1
      seen.add(2*action(f(0,x),x)+action(f(1,y),y))
      for(const b of [...seen])seen.add(2*f(x,b>>1)+f(y,b&1))
    }
  }
  return seen.size===2
}
function binary(){
  const counts={actions:tables.length,independent:0,private:0,essential:0,swaps:0,
                resets:0,natural:0,swapsAndPrivate:0,swapsAndEssential:0}
  for(const a of tables){
    const both=(f)=>bit.every(y=>bit.every(d=>f(y,d)))
    const commutes=f=>both((y,d)=>a(y,f(d))===f(a(y,d)))
    const independent=a(0,0)===a(1,0)
    const same=both((y,d)=>a(y,d)===a(0,d))
    const identity=both((y,d)=>a(y,d)===d)
    const swaps=commutes(x=>1-x),resets=commutes(()=>0)
    const natural=[x=>x,x=>1-x,()=>0,()=>1].every(commutes)
    const selector=(x,y)=>a(y,0)===0?x:1
    const essential=bit.some(y=>selector(0,y)!==selector(1,y))&&
      bit.some(x=>selector(x,0)!==selector(x,1))
    const hidden=closure(a)
    assert.equal(essential,!independent)
    assert.equal(hidden,same)
    assert.equal(resets,bit.every(y=>a(y,0)===0))
    assert.equal(natural,identity)
    if(swaps) {
      assert.equal(hidden,independent)
      assert.equal(resets,identity)
    }
    counts.independent+=independent
    counts.private+=hidden
    counts.essential+=essential
    counts.swaps+=swaps
    counts.resets+=resets
    counts.natural+=natural
    counts.swapsAndPrivate+=swaps&&hidden
    counts.swapsAndEssential+=swaps&&essential
  }
  assert.deepEqual(Object.values(counts),[16,8,4,8,4,4,1,2,2])
  return counts
}

// For one fixed method and one representative per fibre size, find
// all families of endomaps commuting with every permutation. A further
// test independently ranges over all maps between any two of the fibres.
function maps(n,m){
  return Array.from({length:m**n},(_,k)=>
    Array.from({length:n},(_,i)=>Math.floor(k/m**i)%m))
}
function fibres(){
  const endos=[],equivariant=[],families=[[]]
  for(let n=0;n<=5;n++){
    const all=maps(n,n), perms=all.filter(f=>new Set(f).size===n)
    const ok=all.filter(a=>perms.every(f=>a.every((y,d)=>a[f[d]]===f[y])))
    endos.push(all.length)
    equivariant.push(ok.length)
    for(const prior of families.splice(0))for(const a of ok)families.push([...prior,a])
  }
  assert.deepEqual(equivariant,[1,1,2,1,1,1])
  let total=0
  const natural=families.map(()=>true)
  for(let n=0;n<=5;n++)for(let m=0;m<=5;m++)for(const f of maps(n,m)){
    total++
    for(const [i,act] of families.entries())
      if(!act[n].every((y,x)=>act[m][f[x]]===f[y]))natural[i]=false
  }
  for(const [i,act] of families.entries()){
    assert.equal(natural[i],act[2][0]===0)
    assert.equal(natural[i],act.every(a=>a.every((y,x)=>y===x)))
  }
  assert.equal(total,5705)
  assert.equal(natural.filter(Boolean).length,1)
  return {endos,equivariant,families:families.length,maps:total,natural:natural.filter(Boolean).length}
}
export function checkReadout(){
  return {expressions:expressions(),binary:binary(),fibres:fibres()}
}
