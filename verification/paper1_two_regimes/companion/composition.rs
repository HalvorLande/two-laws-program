//! Two profiles of a single experimental Pi-elimination rule. The stock checker and
//! UPA-1 remain untouched. Serialized inputs have no authority. Rebuild
//! both premises, check the result type, and verify the exact application.
//! The raw outer beta calculation is a diagnostic, not a second rule.
mod proof;

use pen_kernel::{DependentContext as Ctx, OpenJudgment as J, Term};
use pen_m1_open::{shift, subst_top};
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    verify_typed_simultaneous_substitution_v1,
};
use proof::*;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

// Stock: independently check the substituted result type. Open: check
// the generic codomain and derive its specialization by one explicit
// substitution of the authenticated operand. Neither grants conversion.
#[derive(Clone, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "snake_case", deny_unknown_fields)]
enum Formation {
    Stock,
    Open { level: u16, premise: J },
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    images: Vec<Term>,
    beta: J,
    function: J,
    operand: J,
    conclusion: J,
    formation: Formation,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Proof {
    public: Value,
    request: Request,
    evidence: Value,
}

#[derive(Debug, PartialEq)]
enum Stop {
    Mismatch(&'static str),
    Unknown(String),
}

use Stop::{Mismatch, Unknown};

fn require(ok: bool, why: &'static str) -> Result<(), Stop> {
    if ok { Ok(()) } else { Err(Mismatch(why)) }
}

// The pinned UPA-1 helper aborts on exhausted resources. Propagate all
// unresolved checks. Neither Unknown nor an abort is a refutation.
fn checked<T>(r: Result<T, String>) -> Result<T, Stop> {
    r.map_err(Unknown)
}

fn proven(r: AuditDecision<Sub>) -> Result<Sub, Stop> {
    match r {
        AuditDecision::Proven(s) => Ok(s),
        other => Err(Unknown(format!("substitution: {other:?}"))),
    }
}

fn substitution(a: &Authority, src: &Ctx, dst: &Ctx, images: &[Term]) -> Result<Sub, Stop> {
    proven(verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        src,
        dst,
        images,
    ))
}

fn apply(s: &Sub, t: &Term) -> Term {
    s.apply(t).expect("well-scoped test term")
}

fn equation(a: &Authority, s: &Sub) -> J {
    let c = a.clause();
    eq(
        s.target_context(),
        apply(s, c.left()),
        apply(s, c.right()),
        apply(s, c.ty()),
    )
}

// The checker accepts arbitrary stock functions with an explicit Pi
// type. It does not assume lambda syntax, a constant codomain, or K.
// Use the original, verified syntax for all boundary comparisons. A
// returned normal form need not be literally the submitted judgment.
fn derive(a: &Authority, w: &World, r: &Request) -> Result<Value, Stop> {
    let J::HasType {
        context,
        term: k,
        ty: Term::Pi { parameter, body },
    } = &r.function
    else {
        return Err(Mismatch("expected a Pi judgment"));
    };
    let stock = checked(w.use_term(&r.function))?;
    let dst = r.beta.context();
    let s = substitution(a, a.clause().context(), dst, &r.images)?;
    require(equation(a, &s) == r.beta, "beta substitution")?;
    let i = checked(w.instance(dst, &r.images, &r.beta))?;
    require(i.transport_goal() == r.operand, "transport operand")?;
    let transport = checked(i.transport(a, &r.operand))?;
    require(
        transport["beta_instance"] == *i.receipt(),
        "instance binding",
    )?;
    let J::HasType {
        context: other,
        term: q,
        ty,
    } = &r.operand
    else {
        return Err(Mismatch("expected a typed operand"));
    };
    require(context == other, "context")?;
    require(parameter.as_ref() == ty, "domain")?;
    let result_type = subst_top(body, q);
    let formation = match &r.formation {
        Formation::Stock => {
            let j = J::TypeFormation {
                context: context.clone(),
                term: result_type.clone(),
            };
            let normal = a
                .check(&j)
                .map_err(|e| Unknown(format!("stock result formation: {e}")))?;
            json!({"rule":"stock-result","judgment":j,"normal":normal})
        }
        Formation::Open { level, premise } => {
            let expected = typed(
                &extend(context, *parameter.clone()),
                *body.clone(),
                u(*level),
            );
            require(premise == &expected, "open codomain")?;
            let normal = a
                .check(premise)
                .map_err(|e| Unknown(format!("open result formation: {e}")))?;
            let formed = typed(context, result_type.clone(), u(*level));
            json!({"rule":"experimental/open-codomain-substitution",
                "premise_normal":normal,"substituted_argument":r.operand,"judgment":formed})
        }
    };
    let expected = typed(context, app(k.clone(), q.clone()), result_type);
    require(expected == r.conclusion, "application")?;
    Ok(
        json!({"profile":"experimental/stock-UPA-Pi/1","function_normal":stock,
        "transport":transport,"result_formation":formation,"conclusion":expected}),
    )
}

// Reopen from the checked authority. No receipt field can replace a
// proof step. Compare the entire recorded evidence after reconstruction.
fn replay(a: &Authority, bytes: &[u8]) -> Result<J, Stop> {
    let proof: Proof = serde_json::from_slice(bytes).map_err(|_| Mismatch("wire format"))?;
    require(
        proof.public["packet"] == checked(a.packet())?,
        "package or origin",
    )?;
    let w = checked(World::reopen(a, &proof.public))?;
    let evidence = derive(a, &w, &proof.request)?;
    require(evidence == proof.evidence, "receipt")?;
    Ok(proof.request.conclusion)
}

fn extend(c: &Ctx, ty: Term) -> Ctx {
    let mut n = c.clone();
    n.0.push(ty);
    n
}

fn up(t: &Term, n: i64) -> Term {
    shift(t, n, 0)
}

fn parts(j: &J) -> (&Term, &Term) {
    let J::HasType { term, ty, .. } = j else {
        unreachable!()
    };
    (term, ty)
}

fn reindex(s: &Sub, j: &J) -> J {
    assert_eq!(s.source_context(), j.context());
    let (t, ty) = parts(j);
    typed(s.target_context(), apply(s, t), apply(s, ty))
}

// Pull back the actual claim, both premises and beta images. Verify
// the substitution separately, then run the checker from scratch.
fn pull(a: &Authority, r: &Request, s: &Sub) -> Result<Request, Stop> {
    let old = substitution(a, a.clause().context(), r.beta.context(), &r.images)?;
    let t = proven(compose_typed_substitutions_v1(
        a.b.kernel(),
        a.signature(),
        &old,
        s,
    ))?;
    let formation = match &r.formation {
        Formation::Stock => Formation::Stock,
        Formation::Open { level, premise } => {
            // Reindex under the binder. Recheck at the target even
            // though raw substitution on both routes agrees.
            let Term::Pi { parameter, .. } = parts(&r.function).1 else {
                unreachable!()
            };
            let family = lam(*parameter.clone(), parts(premise).0.clone());
            let Term::Lambda {
                parameter_type,
                body,
            } = apply(s, &family)
            else {
                unreachable!()
            };
            let ctx = extend(s.target_context(), *parameter_type);
            let updated = typed(&ctx, *body, apply(s, parts(premise).1));
            Formation::Open {
                level: *level,
                premise: updated,
            }
        }
    };
    Ok(Request {
        images: t.images().to_vec(),
        beta: equation(a, &t),
        function: reindex(s, &r.function),
        operand: reindex(s, &r.operand),
        conclusion: reindex(s, &r.conclusion),
        formation,
    })
}

// Only the test constructor needs the exact shape of the stock client.
// Gamma=(P:Unit->U0,b:P(*),F:P(*)->U0). Variables increase towards P.
struct Clients {
    k: J,
    direct: J,
    dependent: J,
    guarded: J,
    g: Term,
    id: Term,
    out: Term,
    source: Term,
}

fn clients(i: &Instance, a: &Authority) -> Clients {
    let operand = i.transport_goal();
    let ctx = operand.context();
    let (_, domain) = parts(&operand);
    let left = up(a.clause().left(), 1);
    let fl = app(v(0), left);
    let fr = app(v(0), i.right().clone());
    let g = lam(i.ty().clone(), pi(up(&fl, 1), app(v(2), v(1))));
    let id = lam(fl.clone(), v(0));
    let out = pi(fl.clone(), up(&fr, 1));
    let source = pi(fl.clone(), up(&fl, 1));
    let client = |body: Term, codomain: Term| {
        typed(ctx, lam(domain.clone(), body), pi(domain.clone(), codomain))
    };
    let k = client(app(app(v(0), up(&g, 1)), up(&id, 1)), up(&out, 1));
    let direct = client(app(v(0), v(1)), up(&out, 1));
    // A genuinely dependent result type. Its substitution can still
    // be checked directly because q is used on a constant predicate.
    let constant = lam(up(i.ty(), 1), Term::UnitType);
    let idx = app(app(v(0), constant), Term::Unit);
    let d = app(v(3), idx);
    let dependent = client(lam(d.clone(), v(0)), pi(d.clone(), up(&d, 1)));
    // In this variant f consumes F(R). After substitution the raw
    // operand yields only F(L) to stock typing. This deliberately
    // tests the boundary of the result-formation guard.
    let fty = pi(up(&fr, 1), u(0));
    let input = up(&fl, 2);
    let t = app(v(1), app(app(v(2), v(3)), v(0)));
    let guarded = client(
        lam(fty.clone(), lam(input.clone(), lam(t.clone(), v(0)))),
        pi(fty, pi(input, pi(t.clone(), up(&t, 1)))),
    );
    Clients {
        k,
        direct,
        dependent,
        guarded,
        g,
        id,
        out,
        source,
    }
}

fn propose(beta: &J, images: &[Term], k: &J, operand: &J) -> Request {
    let (f, ty) = parts(k);
    let Term::Pi { body, .. } = ty else {
        unreachable!()
    };
    let (q, _) = parts(operand);
    Request {
        images: images.to_vec(),
        beta: beta.clone(),
        function: k.clone(),
        operand: operand.clone(),
        conclusion: typed(k.context(), app(f.clone(), q.clone()), subst_top(body, q)),
        formation: Formation::Stock,
    }
}

fn with_open(mut r: Request, level: u16) -> Request {
    let Term::Pi { parameter, body } = parts(&r.function).1 else {
        unreachable!()
    };
    let g = extend(r.function.context(), *parameter.clone());
    r.formation = Formation::Open {
        level,
        premise: typed(&g, *body.clone(), u(level)),
    };
    r
}

fn outer(r: &Request) -> J {
    let (k, _) = parts(&r.function);
    let Term::Lambda { body, .. } = k else {
        unreachable!()
    };
    typed(
        r.function.context(),
        subst_top(body, parts(&r.operand).0),
        parts(&r.conclusion).1.clone(),
    )
}

fn issue(a: &Authority, w: &World, r: Request) -> Result<Proof, Stop> {
    let evidence = derive(a, w, &r)?;
    Ok(Proof {
        public: w.wire(),
        request: r,
        evidence,
    })
}

fn wire(p: &Proof) -> Vec<u8> {
    serde_json::to_vec(p).unwrap()
}

// Two distinct seed embeddings become the same after contraction.
// Use the actual checked maps, not a syntactic rewrite of the tests.
fn trials(a: &Authority, w: &World, r: &Request) -> Result<Value, Stop> {
    let g = r.beta.context();
    let p = g.0[0].clone();
    let b = g.0[1].clone();
    let delta = Ctx(vec![p, b.clone(), up(&b, 1), up(&g.0[2], 1)]);
    let collapse = substitution(a, &delta, g, &[v(2), v(1), v(1), v(0)])?;
    let mut forks = vec![];
    for index in [2, 1] {
        let embed = substitution(a, g, &delta, &[v(3), v(index), v(0)])?;
        let branch = pull(a, r, &embed)?;
        let back = pull(a, &branch, &collapse)?;
        let full = issue(a, w, branch)?;
        let reduced = issue(a, w, back)?;
        assert_eq!(reduced.request.conclusion, r.conclusion);
        assert_eq!(wire(&reduced), wire(&issue(a, w, r.clone())?));
        assert_eq!(replay(a, &wire(&full))?, full.request.conclusion);
        forks.push(json!({"embedding":embed.images(),"images":full.request.images,
             "claim":full.request.conclusion,"beta":full.evidence["transport"]["beta_instance"]["substitution_digest"]}));
    }
    assert_ne!(forks[0]["claim"], forks[1]["claim"]);
    let c = Ctx(vec![u(0), v(0), pi(v(1), u(0))]);
    let sigma = substitution(a, g, &c, &[lam(Term::UnitType, v(3)), v(1), v(0)])?;
    let specialized = issue(a, w, pull(a, r, &sigma)?)?;
    assert_eq!(
        replay(a, &wire(&specialized))?,
        specialized.request.conclusion
    );
    Ok(
        json!({"forks":forks,"contraction":collapse.images(),"specialize":sigma.images(),
        "specialized":specialized.request.conclusion}),
    )
}

fn baseline(a: &Authority, p: &Proof, i: &Instance, c: &Clients, d: &Proof) -> Result<Value, Stop> {
    let r = &p.request;
    let ctx = r.conclusion.context();
    let raw = outer(r);
    let direct = outer(&d.request);
    let ty = parts(&r.conclusion).1;
    assert_eq!(ty, &c.out);
    assert_eq!(ty, parts(&d.request.conclusion).1);
    for j in [
        &r.operand,
        &r.conclusion,
        &raw,
        &d.request.conclusion,
        &direct,
    ] {
        assert_eq!(a.check(j).unwrap_err(), "TypeMismatch");
    }
    for j in [&r.conclusion, &raw, &d.request.conclusion, &direct] {
        assert_eq!(
            i.transport(a, j).unwrap_err(),
            "transport is not the checked instance consequence"
        );
    }
    let at_source =
        |x: &Term, y: &Term| checked(a.check(&eq(ctx, x.clone(), y.clone(), c.source.clone())));
    let first = at_source(parts(&raw).0, &c.id)?;
    let second = at_source(parts(&direct).0, &c.id)?;
    let same = at_source(parts(&raw).0, parts(&direct).0)?;
    // Pull the admitted conversion's evidence telescope back at
    // [P,b,G,id] using its freshly reconstructed receipt.
    let w = checked(World::reopen(a, &p.public))?;
    let root = checked(w.instance(a.clause().context(), &[v(1), v(0)], &a.beta()))?;
    let tr = checked(root.transport(a, &root.transport_goal()))?;
    let e: Ctx = serde_json::from_value(tr["evidence_context"].clone()).unwrap();
    let image = |field: &str| serde_json::from_value::<Term>(tr[field].clone()).unwrap();
    let plug = substitution(a, &e, ctx, &[v(2), v(1), c.g.clone(), c.id.clone()])?;
    let input = apply(&plug, &image("evidence"));
    assert_eq!(input, c.id);
    let weakened = &p.evidence["transport"];
    let weak_ctx: Ctx = serde_json::from_value(weakened["evidence_context"].clone()).unwrap();
    let weak_plug = substitution(
        a,
        &weak_ctx,
        ctx,
        &[v(2), v(1), v(0), c.g.clone(), c.id.clone()],
    )?;
    for key in ["evidence", "source_type", "target_type"] {
        let term: Term = serde_json::from_value(weakened[key].clone()).unwrap();
        assert_eq!(apply(&weak_plug, &term), apply(&plug, &image(key)));
    }
    assert_eq!(
        parts(&raw).0,
        &app(app(parts(&r.operand).0.clone(), c.g.clone()), input)
    );
    let sides = |field: &str, side: &Term| {
        checked(a.check(&eq(ctx, apply(&plug, &image(field)), side.clone(), u(0))))
    };
    let source = sides("source_type", &c.source)?;
    let target = sides("target_type", &c.out)?;
    Ok(
        json!({"stock_application_and_reduct":"TypeMismatch","upa_claim":"exact transport only",
        "raw_outer_beta":raw,"raw_direct_beta":direct,"reflexive_checks":[first,second,same],
        "evidence_images":plug.images(),"source":source,"target":target}),
    )
}

// Deliberately submit altered wire values through the same replay API.
// Stock rejections and unsupported formation are distinct from mismatches.
fn negatives(a: &Authority, p: &Proof, open: &Proof) -> Result<Value, Stop> {
    let mut rows = vec![];
    let mut reject = |name: &str, mutated: Proof, expected: Stop| {
        let got = replay(a, &wire(&mutated)).unwrap_err();
        assert_eq!(got, expected, "{name}");
        rows.push(json!({"case":name,"result":format!("{got:?}")}));
    };
    let mut t = p.clone();
    t.public["packet"]["br1_receipt"]["request"]["origin"]["post_boundary"] = json!("other");
    reject("origin", t, Mismatch("package or origin"));
    let mut t = p.clone();
    t.public["packet"] = Value::Null;
    reject("no publication", t, Mismatch("package or origin"));
    let mut t = p.clone();
    t.evidence["transport"]["beta_instance"]["substitution_digest"] = json!("other");
    reject("instance receipt", t, Mismatch("receipt"));
    let mut t = p.clone();
    t.request.beta = a.beta();
    t.request.images = vec![v(1), v(0)];
    let w = checked(World::reopen(a, &p.public))?;
    let root = checked(w.instance(a.clause().context(), &t.request.images, &a.beta()))?;
    t.request.operand = root.transport_goal();
    reject("correct operand in wrong context", t, Mismatch("context"));
    let mut t = p.clone();
    let ctx = t.request.beta.context().clone();
    t.request.function = typed(
        &ctx,
        lam(Term::UnitType, v(0)),
        pi(Term::UnitType, Term::UnitType),
    );
    reject("stock function at wrong domain", t, Mismatch("domain"));
    let mut t = p.clone();
    let J::DefinitionallyEqual { left, right, .. } = &mut t.request.beta else {
        unreachable!()
    };
    *right = left.clone();
    reject("forged equation", t, Mismatch("beta substitution"));
    let mut t = p.clone();
    t.request.operand = typed(&ctx, Term::Unit, Term::UnitType);
    reject("replacement operand", t, Mismatch("transport operand"));
    let mut t = p.clone();
    let J::HasType { ty, .. } = &mut t.request.conclusion else {
        unreachable!()
    };
    *ty = Term::UnitType;
    reject("wrong target", t, Mismatch("application"));
    let mut t = p.clone();
    t.request.conclusion = outer(&t.request);
    reject("unbilled beta step", t, Mismatch("application"));
    let mut t = p.clone();
    let J::HasType { term, .. } = &mut t.request.function else {
        unreachable!()
    };
    *term = Term::Unit;
    reject("unchecked function", t, Unknown("TypeMismatch".into()));
    // This is a valid judgment at the same sort, but it does not
    // give the codomain of the supplied Pi type.
    let mut t = open.clone();
    let Formation::Open { premise, .. } = &mut t.request.formation else {
        unreachable!()
    };
    *premise = typed(premise.context(), u(0), u(1));
    checked(a.check(premise))?;
    reject("unrelated open codomain", t, Mismatch("open codomain"));
    let mut t = open.clone();
    let Formation::Open { premise, .. } = &mut t.request.formation else {
        unreachable!()
    };
    let J::HasType { context, .. } = premise else {
        unreachable!()
    };
    context.0.pop();
    reject("missing binder", t, Mismatch("open codomain"));
    let mut t = open.clone();
    t.request = with_open(t.request, 0);
    reject(
        "wrong universe",
        t,
        Unknown("open result formation: TypeMismatch".into()),
    );
    let mut t = open.clone();
    t.evidence["result_formation"]["judgment"] = Value::Null;
    reject("missing open step", t, Mismatch("receipt"));
    let mut t = open.clone();
    t.request.formation = Formation::Stock;
    reject(
        "silently switch to stock",
        t,
        Unknown("stock result formation: TypeMismatch".into()),
    );
    let mut t = p.clone();
    t.request.images[1] = v(2);
    let got = replay(a, &wire(&t)).unwrap_err();
    assert!(
        matches!(&got,Unknown(s) if s.starts_with("substitution: Unknown(KernelCouldNotCertify)"))
    );
    rows.push(json!({"case":"uncertified image","result":format!("{got:?}")}));
    Ok(json!(rows))
}

fn run() -> Result<Value, Stop> {
    let a = checked(Authority::load())?;
    let mut w = World::empty();
    let packet = serde_json::from_str(include_str!("../package.json")).unwrap();
    assert_eq!(checked(w.publish(&a, &packet))?, 1);
    let origin = a.clause().context();
    let g = extend(origin, pi(a.clause().ty().clone(), u(0)));
    let images = vec![v(2), v(1)];
    let beta = equation(&a, &substitution(&a, origin, &g, &images)?);
    let instance = checked(w.instance(&g, &images, &beta))?;
    let operand = instance.transport_goal();
    let c = clients(&instance, &a);
    let request = |k: &J| propose(&beta, &images, k, &operand);
    let primary = issue(&a, &w, request(&c.k))?;
    let direct = issue(&a, &w, request(&c.direct))?;
    let dep = issue(&a, &w, request(&c.dependent))?;
    let Term::Pi { body, .. } = parts(&dep.request.function).1 else {
        unreachable!()
    };
    assert_ne!(body.as_ref(), parts(&dep.request.conclusion).1);

    // Neutral functions are allowed. Use a genuine weakened context.
    let ctx = extend(&g, parts(&c.k).1.clone());
    let weak = substitution(&a, &g, &ctx, &[v(3), v(2), v(1)])?;
    let wk = pull(&a, &primary.request, &weak)?;
    let variable = typed(&ctx, v(0), parts(&wk.function).1.clone());
    let neutral = issue(
        &a,
        &w,
        propose(&wk.beta, &wk.images, &variable, &wk.operand),
    )?;

    // An informative limit, not a rejection by the combined theory.
    let guard = request(&c.guarded);
    let k = checked(a.check(&guard.function))?;
    let fail = derive(&a, &w, &guard).unwrap_err();
    assert_eq!(fail, Unknown("stock result formation: TypeMismatch".into()));

    // The codomain itself is a stock function of the neutral q. Its
    // application has a constant sort as result, so the same checker
    // can issue this type-valued application. Its raw outer reduct is
    // exactly the term whose stock formation failed. Open mode
    // derives this typing by the checked open premise and substitution.
    let Term::Pi { parameter, body } = parts(&guard.function).1 else {
        unreachable!()
    };
    let family = typed(
        &g,
        lam(*parameter.clone(), *body.clone()),
        pi(*parameter.clone(), u(1)),
    );
    let sort = issue(&a, &w, request(&family))?;
    let reduct = outer(&sort.request);
    assert_eq!(parts(&reduct).0, parts(&guard.conclusion).1);
    assert_eq!(parts(&reduct).1, &u(1));
    assert_eq!(a.check(&reduct).unwrap_err(), "TypeMismatch");
    let open = issue(&a, &w, with_open(guard.clone(), 1))?;
    assert_eq!(open.request.conclusion, guard.conclusion);
    assert_eq!(open.evidence["result_formation"]["judgment"], json!(reduct));
    let open_primary = issue(&a, &w, with_open(primary.request.clone(), 0))?;
    assert_eq!(open_primary.request.conclusion, primary.request.conclusion);

    // With a constant F the guard succeeds even on the original
    // client. This restricted instance does not prove the open case.
    let restrict = substitution(
        &a,
        &g,
        origin,
        &[v(1), v(0), lam(a.clause().ty().clone(), Term::UnitType)],
    )?;
    let fixed = issue(&a, &w, pull(&a, &guard, &restrict)?)?;
    let fixed_open = issue(&a, &w, pull(&a, &open.request, &restrict)?)?;
    assert_eq!(fixed_open.request.conclusion, fixed.request.conclusion);

    let audit = checked(Authority::load())?;
    for p in [
        &primary,
        &direct,
        &dep,
        &neutral,
        &sort,
        &fixed,
        &open,
        &open_primary,
        &fixed_open,
    ] {
        assert_eq!(replay(&audit, &wire(p))?, p.request.conclusion);
    }
    let stock = baseline(&a, &primary, &instance, &c, &direct)?;
    let mut pullbacks = vec![];
    for p in [&primary, &direct, &dep, &sort, &open, &open_primary] {
        pullbacks.push(trials(&a, &w, &p.request)?);
    }
    let mutations = negatives(&audit, &primary, &open)?;
    assert_eq!(w.wire(), primary.public);
    Ok(
        json!({"application":primary,"direct":direct,"dependent":dep,"neutral":neutral,
        "open":{"dependent":open,"operator":open_primary,"restricted":fixed_open},
        "control":{"stock_function":k,"candidate":guard,"guard":format!("{fail:?}"),
            "family":sort,"raw_outer_beta":reduct,"constant_map":restrict.images(),"restricted":fixed},
        "baseline":stock,"pullbacks":pullbacks,"mutations":mutations}),
    )
}

fn main() -> Result<(), Stop> {
    // Accept one untrusted Proof object on stdin, e.g. the
    // "open"."dependent" member of the default report. Do not accept
    // a bare claim or a status flag as a certificate.
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args == ["--replay"] {
        let bytes =
            std::io::read_to_string(std::io::stdin()).map_err(|e| Unknown(e.to_string()))?;
        let a = checked(Authority::load())?;
        let j = replay(&a, bytes.as_bytes())?;
        println!("{}", serde_json::to_string(&j).unwrap());
        return Ok(());
    }
    require(args.is_empty(), "expected no arguments or --replay")?;
    let report = run()?;
    let bytes = serde_json::to_vec_pretty(&report).unwrap();
    std::fs::write("composition.json", bytes).unwrap();
    println!(
        "Replayed six applications with a stock guard and three with the experimental open-codomain rule."
    );
    println!(
        "Checked two seed embeddings, contraction and specialization on six client/profile combinations."
    );
    println!(
        "One dependent result requires the open rule in this checker. All replay controls passed."
    );
    Ok(())
}
