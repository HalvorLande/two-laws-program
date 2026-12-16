// Bounded external check of the one-selector fragment. The ambient
// neutral z and unary formal x are distinct. A receipt here is a body,
// not a ground value or a claim about actual kernel permissions.
import assert from 'node:assert/strict';

const R = (a,t) => ['R',a,t];
const S = (a,b) => ['S',a,b];

// Enumerate by the number of binary nodes, including reducible terms.
function terms(leaves, constructors, limit) {
  const layers = [leaves];
  for (let n=1; n<=limit; n++) {
    const layer = [];
    for (let i=0; i<n; i++) {
      for (const l of layers[i]) for (const r of layers[n-i-1]) {
        for (const make of constructors) layer.push(make(l,r));
      }
    }
    layers.push(layer);
  }
  return layers.flat();
}

// Prefix form is injective since symbols have fixed arities.
function print(t) {
  return typeof t === 'string' ? t : t[0]+print(t[1])+print(t[2]);
}

function nf(t) {
  if (typeof t === 'string') return t;
  const [op,a,b] = t;
  const l = nf(a), r = nf(b);
  return op === 'R' && r === '*' ? l : [op,l,r];
}

// Simultaneous replacement. Do not substitute into a replacement.
function plug(t, images) {
  if (typeof t === 'string') return images[t] ?? t;
  return [t[0],plug(t[1],images),plug(t[2],images)];
}

// Here 'a' and 'b' are binary parameters. The chosen late mark
// and the body live in the target context, which may itself use S.
function specialize(t, mark, body) {
  if (t === '*') return '*';
  if (t === 'z') return mark;
  const a = specialize(t[1],mark,body);
  const b = specialize(t[2],mark,body);
  return t[0] === 'R' ? R(a,b) : plug(body,{a,b});
}

// MovingNeutral.Simple, abstracted over x. At arity one the only tag
// is the formal itself. Both old z and each S are eliminated here.
const w = R('*','x');
const code = R('x',R('x',R('a',R('b',w))));
const receipt = p => specialize(p,w,code);
const erase = t => plug(t,{z:'*'});

function open(q) {
  const saved = erase(q);
  assert.equal(print(saved),print(q));
  assert.equal(nf(plug(saved,{x:'*'})),'*');
  // Supply a fresh neutral only after the original mark was erased.
  return nf(plug(saved,{x:'z'}));
}

// Decode only the received value, without source syntax or provenance.
// For w = R(*,z), a right spine shorter than w ending at z is z.
// Reject malformed images rather than using the Agda default output.
function decode(t) {
  if (t === '*') return '*';
  assert.equal(t[0],'R');
  const [,u,v] = t;
  if (v === 'z') {
    assert.equal(u,'*');
    return 'z';
  }
  if (u !== 'z') return R(decode(u),decode(v));
  assert.equal(v[0],'R');
  assert.equal(v[1],'z');
  const pair = v[2];
  assert.equal(pair[0],'R');
  assert.equal(pair[2][0],'R');
  assert.equal(print(pair[2][2]),'R*z');
  return S(decode(pair[1]),decode(pair[2][1]));
}

// FixedNeutral's two selector-free probe results. A single surviving
// target z is used for both the neutral and the selector labels.
const N = (a,b) => R(a,R(b,'z'));
const probes = ['*','z'].map(label => N(label,N('a','b')));

export function checkContextualReceipt() {
  const sources = terms(['*','z'],[R,S],4);
  const ground = terms(['*','z'],[R],4);
  const marks = terms(['*','z'],[R,S],1);
  const bodies = terms(['*','z','a','b'],[R,S],1);
  const normals = new Set(), outputs = new Set(), collapsed = new Set();
  // Verify both directions of the collision criterion. The challenge
  // gets its own fresh neutral only after forgetting the original z.
  const fresh = plug(code,{x:'z'});
  const byKey = new Map(), byTest = new Map();
  function associate(index,k,v) {
    if (index.has(k)) assert.equal(index.get(k),v);
    else index.set(k,v);
  }
  let replayChecks = 0, erasedProbeChecks = 0;

  // Every individual selector-free value becomes the point. Any
  // product of such values with fixed shape has the same limitation.
  for (const t of ground) collapsed.add(print(nf(erase(t))));
  assert.deepEqual([...collapsed],['*']);

  for (const p of sources) {
    const q = receipt(p);
    assert.match(print(q),/^[R*x]+$/);
    const response = open(q);
    const returned = decode(response);
    const expected = print(nf(p));
    assert.equal(print(returned),expected);
    normals.add(expected);
    outputs.add(print(response));
    const key = print(nf(erase(p)));
    const challenge = print(nf(specialize(returned,'*',fresh)));
    assert.equal(challenge,print(nf(specialize(p,'*',fresh))));
    associate(byKey,key,challenge);
    associate(byTest,challenge,key);

    // The two probes are applied BEFORE erasure. Their saved values,
    // including every z in the probe bodies, are then reindexed.
    for (const probe of probes) {
      const prior = specialize(p,'z',probe);
      assert.equal(nf(erase(prior)),'*');
      erasedProbeChecks++;
    }

    for (const mark of marks) for (const body of bodies) {
      const direct = nf(specialize(p,mark,body));
      const replayed = nf(specialize(returned,mark,body));
      assert.equal(print(replayed),print(direct));
      replayChecks++;
    }
  }
  assert.equal(normals.size,outputs.size);
  assert.equal(byKey.size,byTest.size);
  assert.equal(byKey.size,61);
  assert.equal(byKey.get(print(nf(erase('z')))),byKey.get('*'));
  assert.notEqual(byKey.get('S**'),byKey.get('*'));
  assert.deepEqual(
    [sources.length,normals.size,ground.length,erasedProbeChecks,marks.length,bodies.length,replayChecks],
    [7882,3986,550,15764,10,36,2837520]
  );

  // The two delayed questions are different even though both old
  // probes have lost the distinction. Merely erasing the source z
  // before a NEW probe would leave its own target z available.
  const pair = ['*',S('*','*')];
  const old = pair.map(p => probes.map(b => nf(erase(specialize(p,'z',b)))));
  assert.deepEqual(old,[['*','*'],['*','*']]);
  for (const b of probes) {
    assert.notEqual(nf(specialize(erase(pair[1]),'z',b)),'*');
  }
  const delayed = pair.map(p => nf(specialize(decode(open(receipt(p))),'*','z')));
  assert.deepEqual(delayed,['*','z']);

  return {
    sources:sources.length, normalForms:normals.size, distinctReplies:outputs.size,
    residualKeys:byKey.size, freshResponses:byTest.size,
    groundTerms:ground.length, groundClasses:collapsed.size, erasedProbeChecks,
    lateMarks:marks.length, lateBodies:bodies.length, replayChecks, old, delayed
  };
}
