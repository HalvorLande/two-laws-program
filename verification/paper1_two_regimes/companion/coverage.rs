//! A full selector call and a partial motive react differently to the
//! same syntactic replacement. All substitutions use the typed backend.
use super::*;

pub(crate) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let source = Path::new("source.json");
    match std::env::args().nth(1).as_deref() {
        Some("issue") => write(source, &archive(&a)?),
        Some("replay") => {
            let old = load(source)?;
            assert_eq!(old, archive(&a)?);
            let w = upa::World::reopen(&a, &old["UPA"])?;
            let four = World::reopen(&a, &old["CRP"])?;
            let mut extended = World::reopen(&a, &old["CRP"])?;
            let modules = load(Path::new("docs/open_s0/pen_contextual_rules/result.json"))?;
            let rule = &modules["modules"][4];
            assert_eq!(rule["rule"], json!(Rule::Functions));
            assert_eq!(extended.publish(&a, rule)?, 1);
            let five = World::reopen(&a, &extended.wire())?;
            let original: OpenJudgment = decode(&old["source"])?;
            let unary = motive(&a, &w, &four, &original, false)?;
            let binary = motive(&a, &w, &four, &original, true)?;
            let selectors = selectors(&a, &w, &four, &five)?;
            assert_eq!(w.wire(), old["UPA"]);
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(five.wire(), extended.wire());
            write(
                Path::new("coverage.json"),
                &json!({"unary":unary,"binary":binary,"selectors":selectors}),
            )
        }
        _ => Err("expected issue or replay".into()),
    }
}
fn var(i: usize) -> Expr {
    m(i, vec![])
}

// Driver check of the four-rule grammar on normalized kernel terms.
// A number is a remaining arity. Locals beneath motives have arity 0.
// CRP admission is checked independently by executing concrete schemas.
fn shape(a: &Authority, ms: &[MetaDecl], j: &OpenJudgment) -> bool {
    fn remaining(head: &Term, ms: &[MetaDecl], n: usize, t: &Term) -> Option<usize> {
        match t {
            Term::Sort { .. } | Term::UnitType | Term::Unit => Some(0),
            Term::Var { index } => {
                let k = *index as usize;
                if k < n {
                    Some(0)
                } else {
                    ms.iter().rev().nth(k - n).map(|d| d.parameters.len())
                }
            }
            Term::Apply { function, argument } if function.as_ref() == head => {
                let Term::Lambda {
                    parameter_type,
                    body,
                } = argument.as_ref()
                else {
                    return None;
                };
                (parameter_type.as_ref() == &U && remaining(head, ms, n + 1, body) == Some(0))
                    .then_some(2)
            }
            Term::Apply { function, argument } => {
                if remaining(head, ms, n, argument) != Some(0) {
                    return None;
                }
                remaining(head, ms, n, function)?.checked_sub(1)
            }
            _ => None,
        }
    }
    let OpenJudgment::HasType { context, term, ty } = j else {
        unreachable!()
    };
    assert_eq!(context.0.len(), ms.len());
    let head = a.head();
    assert_eq!(remaining(&head, ms, 0, ty), Some(0));
    remaining(&head, ms, 0, term) == Some(0)
}

fn compare(
    a: &Authority,
    left: &OpenJudgment,
    right: &OpenJudgment,
    same: bool,
) -> Result<Value, String> {
    let OpenJudgment::HasType { context, term, ty } = left else {
        unreachable!()
    };
    let OpenJudgment::HasType {
        context: c,
        term: t,
        ty: u,
    } = right
    else {
        unreachable!()
    };
    assert_eq!(context, c);
    // Raw substitution can leave beta redexes in the assigned type.
    a.check(&eq(context, ty.clone(), u.clone(), upa::u(0)))?;
    observer(a, context, ty.clone(), term, t, same)
}

// Pull the archived E(P,b,z) along P := S(t) or the identity.
// The compiler always wraps its motive in a lambda over Unit.
fn motive(
    a: &Authority,
    w: &upa::World,
    four: &World,
    original: &OpenJudgment,
    binary: bool,
) -> Result<Value, String> {
    let mut metas = vec![md(if binary { vec![UT, UT] } else { vec![UT] }, s(0))];
    if binary {
        metas.push(md(vec![], UT));
    }
    let pred = |x| m(0, if binary { vec![var(1), x] } else { vec![x] });
    let i = metas.len();
    metas.push(md(vec![], pred(C)));
    let q = equation(
        metas.clone(),
        ue(pred(local(0)), var(i), C),
        var(i),
        pred(C),
    );
    let receipt = four.transport(a, &q, &q.transport()?)?;
    metas.push(md(vec![], UT));
    let open = typed(
        metas,
        ue(pred(local(0)), var(i), var(i + 1)),
        pred(var(i + 1)),
    );
    let public = four.execute(a, &open)?;
    let wrapped = open.compile(a)?;
    let prefix = q.context(a)?;
    let family = if binary { app(v(2), v(1)) } else { v(1) };
    let eta = lam(U, app(pen_m1_open::shift(&family, 1, 0), v(0)));
    let make = |p| map(a, a.clause().context(), &prefix, &[p, v(0)]);
    let direct = make(family)?;
    let explicit = make(eta)?;
    let lift_z = |s| lift(a, s, &U);
    let raw = w.use_term(&apply(&lift_z(&direct)?, original))?;
    assert_eq!(w.use_term(&apply(&lift_z(&explicit)?, original))?, wrapped);
    assert!(!shape(a, &open.metas, &raw));
    assert!(shape(a, &open.metas, &wrapped));
    if !binary {
        assert_eq!(raw, *original);
        assert_eq!(open, registered());
    }
    let before = compare(a, &raw, &wrapped, false)?;
    let issue = |f: &Sub| -> Result<Value, String> {
        let j = apply(f, &a.beta());
        let inst = w.instance(&prefix, f.images(), &j)?;
        inst.transport(a, &inst.transport_goal())
    };
    let r1 = issue(&direct)?;
    let r2 = issue(&explicit)?;
    assert_ne!(r1, r2);
    assert_eq!(r2, receipt["proof"]["upa_transport"]);

    // Expand just the family slot, then lift through the dependent method.
    // The binary replacement uses both bound variables exactly once.
    let head = DependentContext(prefix.0[..1].to_vec());
    let replacement = if binary {
        lam(U, lam(U, app(app(v(2), v(1)), v(0))))
    } else {
        lam(U, app(v(1), v(0)))
    };
    let mut f = map(a, &head, &head, &[replacement])?;
    for ty in &prefix.0[1..] {
        f = lift(a, &f, ty)?;
    }
    assert_eq!(f.target_context(), &prefix);
    let s = compose(a, &direct, &f)?;
    let t = compose(a, &explicit, &f)?;
    assert_eq!(show(&s), show(&explicit));
    assert_eq!(show(&s), show(&t));
    assert_eq!(issue(&s)?, r2);
    let z = lift_z(&f)?;
    let transformed = apply(&z, &raw);
    let out = w.use_term(&transformed)?;
    assert_eq!(out, wrapped);
    assert!(shape(a, &open.metas, &out));
    assert_eq!(out, w.use_term(&apply(&z, &wrapped))?);
    let after = compare(a, &transformed, &wrapped, true)?;
    let mut bad = open.clone();
    let Expr::UnitElim { motive, .. } = &mut bad.left else {
        unreachable!()
    };
    **motive = m(0, if binary { vec![var(1)] } else { vec![] });
    let refusal = four.execute(a, &bad).unwrap_err();
    assert_eq!(refusal, "wrong contextual metavariable arity");
    println!(
        "Arity {i} family. At the fresh motive both evidence transfers fail. Expansion recovers the compiled form and exact wrapped transport."
    );
    Ok(
        json!({"direct":show(&direct),"explicit":show(&explicit),"slot":show(&f),
        "public":public,"short_call":refusal,"before":before,"after":after,
        "shape_before":shape(a,&open.metas,&raw),"shape_after":shape(a,&open.metas,&out),
        "direct_transport":r1,"public_transport":r2,"composed":show(&s)}),
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Body {
    Pass,
    Swap,
    Repeat,
    First,
    Second,
    Constant,
}
fn d(x: Expr, y: Expr) -> Expr {
    m(3, vec![x, y])
}
fn select(x: Expr, y: Expr) -> Expr {
    m(4, vec![x, y])
}
impl Body {
    fn at(self, x: Expr, y: Expr) -> Expr {
        match self {
            Self::Pass => d(x, y),
            Self::Swap => d(y, x),
            Self::Repeat => d(y.clone(), d(x, y)),
            Self::First => x,
            Self::Second => y,
            Self::Constant => var(1),
        }
    }
    fn covers(self) -> bool {
        matches!(self, Self::Pass | Self::Swap | Self::Repeat)
    }
}
fn nested(s: impl Fn(Expr, Expr) -> Expr, z: Expr, b: Expr) -> Expr {
    let h = ue(p(family(local(0)), family(C)), l(family(C), local(0)), z);
    s(var(1), s(ap(h, b), var(2)))
}
fn extend(mut ms: Vec<MetaDecl>) -> Vec<MetaDecl> {
    let n = ms.len();
    ms.push(md(vec![], UT));
    ms.push(md(vec![], family(var(n))));
    ms
}
fn expose(a: &Authority, f: &Sub) -> Result<Sub, String> {
    let n = f.source_context().0.len() as u32;
    lift(a, &lift(a, f, &U)?, &app(v(n), v(0)))
}
fn run(
    a: &Authority,
    four: &World,
    five: &World,
    q: &Schema,
    public: bool,
) -> Result<Value, String> {
    let mut proof = if public {
        four.execute(a, q)?
    } else {
        let error = four.execute(a, q).unwrap_err();
        assert_eq!(error, "unavailable public rules: [Functions]");
        let mut r = five.execute(a, q)?;
        r["four_error"] = json!(error);
        r
    };
    let checked = a.check(&q.compile(a)?)?;
    assert_eq!(proof["proof"]["normalized"], json!(checked));
    let visible = shape(a, &q.metas, &checked);
    assert_eq!(visible, public);
    proof["shape"] = json!(visible);
    proof["four"] = json!(public);
    Ok(proof)
}

fn selectors(a: &Authority, w: &upa::World, four: &World, five: &World) -> Result<Value, String> {
    let p = md(vec![UT], s(0));
    let k = md(vec![UT, family(local(0))], family(C));
    let call = typed(
        extend(vec![p.clone(), k]),
        m(1, vec![var(2), var(3)]),
        family(C),
    );
    let original = call.compile(a)?;
    let src = DependentContext(call.context(a)?.0[..2].to_vec());
    let val = md(vec![], family(C));
    let pair = md(vec![family(C), family(C)], family(C));
    // First choose implementations in P,v,w,D,S before introducing z,b.
    let ms = vec![p, val.clone(), val, pair.clone(), pair];
    let old = typed(ms.clone(), C, UT).context(a)?;
    let new = DependentContext(old.0[..4].to_vec());
    let make = |e| {
        let image = l(UT, l(family(local(0)), e)).compile(a, &ms, 0)?;
        map(a, &src, &old, &[v(4), image])
    };
    let plain = make(select(var(1), var(2)))?;
    let hidden = make(nested(select, local(1), local(0)))?;
    let open = |f: &Sub| w.use_term(&apply(&expose(a, f)?, &original));
    let left = open(&plain)?;
    let right = open(&hidden)?;
    let raw = |e| typed(extend(ms.clone()), e, family(C));
    let short = raw(select(var(1), var(2)));
    let long = raw(nested(select, var(5), var(6)));
    let initial = run(a, four, five, &short, true)?;
    let complex = run(a, four, five, &long, false)?;
    assert_eq!(left, short.compile(a)?);
    assert_eq!(right, long.compile(a)?);
    let difference = compare(a, &left, &right, false)?;
    let mut rows = vec![];
    for body in [
        Body::Pass,
        Body::Swap,
        Body::Repeat,
        Body::First,
        Body::Second,
        Body::Constant,
    ] {
        let choice = |x, y| body.at(x, y);
        let template = l(family(C), l(family(C), choice(local(1), local(0))));
        let sigma = map(
            a,
            &old,
            &new,
            &[v(3), v(2), v(1), v(0), template.compile(a, &ms[..4], 0)?],
        )?;
        // The third program uses D directly. Its body has the same
        // template as the image of S. Both start as public calls.
        let other = make(choice(var(1), var(2)))?;
        let generic = open(&other)?;
        let direct = raw(choice(var(1), var(2)));
        assert_eq!(generic, direct.compile(a)?);
        let third = run(a, four, five, &direct, true)?;
        let distinct = compare(a, &left, &generic, false)?;
        assert_ne!(plain.digest(), other.digest());
        let first = compose(a, &plain, &sigma)?;
        let second = compose(a, &hidden, &sigma)?;
        let third_map = compose(a, &other, &sigma)?;
        assert_eq!(show(&first), show(&third_map));
        assert_eq!(first.digest() != second.digest(), body.covers());
        if !body.covers() {
            assert_eq!(show(&first), show(&second));
        }
        let j = open(&first)?;
        let k = open(&second)?;
        let z = expose(a, &sigma)?;
        for (f, e) in [(&plain, &j), (&hidden, &k), (&other, &j)] {
            assert_eq!(w.use_term(&apply(&z, &open(f)?))?, *e);
            let early = expose(a, &compose(a, f, &sigma)?)?;
            let late = compose(a, &expose(a, f)?, &z)?;
            assert_eq!(show(&early), show(&late));
        }
        let dest = |e| typed(extend(ms[..4].to_vec()), e, family(C));
        let shown = dest(choice(var(1), var(2)));
        let full = dest(nested(choice, var(4), var(5)));
        assert_eq!(j, shown.compile(a)?);
        assert_eq!(k, full.compile(a)?);
        let yes = run(a, four, five, &shown, true)?;
        let test = run(a, four, five, &full, !body.covers())?;
        let detail = compare(a, &j, &k, !body.covers())?;
        let merged = compare(a, &j, &open(&third_map)?, true)?;
        println!(
            "{body:?} selector. Hidden call needs Functions = {}. The direct implementation and the assigned one coincide.",
            body.covers()
        );
        rows.push(json!({"body":format!("{body:?}"),"uses_both":body.covers(),
            "slot":show(&sigma),"direct":third,"before":distinct,"after":merged,
            "first":show(&first),"second":show(&second),"direct_image":show(&third_map),
            "short":yes,"long":test,"comparison":detail}));
    }
    Ok(json!({"initial":initial,"generic":complex,"difference":difference,"rows":rows}))
}
