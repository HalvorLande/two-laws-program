//! Two checked paths from a generic Unit call at a fresh argument.
//! Public execution is separate from driver-side comparison of images.
use super::*;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    lift_typed_substitution_v1, verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, app, eq, lam, pi, u, v};

const U: Term = Term::UnitType;
const PT: Term = Term::Unit;
const UT: Expr = Expr::UnitType;
const C: Expr = Expr::Unit;

fn proven(s: AuditDecision<Sub>) -> Result<Sub, String> {
    match s {
        AuditDecision::Proven(f) => Ok(f),
        other => Err(format!("Unverified map: {other:?}")),
    }
}
fn map(
    a: &Authority,
    src: &DependentContext,
    dst: &DependentContext,
    images: &[Term],
) -> Result<Sub, String> {
    proven(verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        src,
        dst,
        images,
    ))
}
fn compose(a: &Authority, f: &Sub, g: &Sub) -> Result<Sub, String> {
    proven(compose_typed_substitutions_v1(
        a.b.kernel(),
        a.signature(),
        f,
        g,
    ))
}
fn subst(s: &Sub, t: &Term) -> Term {
    s.apply(t).expect("typed scope")
}
fn show(s: &Sub) -> Value {
    json!({"digest":s.digest(),"context":s.source_context(),"target":s.target_context(),"images":s.images()})
}
fn apply(s: &Sub, j: &OpenJudgment) -> OpenJudgment {
    let dst = s.target_context();
    match j {
        OpenJudgment::HasType { context, term, ty } => {
            assert_eq!(context, s.source_context());
            upa::typed(dst, subst(s, term), subst(s, ty))
        }
        OpenJudgment::DefinitionallyEqual {
            context,
            left,
            right,
            ty,
        } => {
            assert_eq!(context, s.source_context());
            eq(dst, subst(s, left), subst(s, right), subst(s, ty))
        }
        OpenJudgment::TypeFormation { context, term } => {
            assert_eq!(context, s.source_context());
            OpenJudgment::TypeFormation {
                context: dst.clone(),
                term: subst(s, term),
            }
        }
    }
}

fn lift(a: &Authority, s: &Sub, ty: &Term) -> Result<Sub, String> {
    proven(lift_typed_substitution_v1(
        a.b.kernel(),
        a.signature(),
        s,
        ty,
    ))
}

fn decode<T: serde::de::DeserializeOwned>(x: &Value) -> Result<T, String> {
    serde_json::from_value(x.clone()).map_err(|e| e.to_string())
}
fn registered() -> Schema {
    schemas(Rule::UnitElimination)
        .into_iter()
        .find(|(k, _)| *k == "unit_dependent_use")
        .unwrap()
        .1
}
fn archive(a: &Authority) -> Result<Value, String> {
    let result = load(Path::new("docs/open_s0/pen_unit_audit/result.json"))?;
    let packet = load(Path::new("docs/open_s0/pen_unit_audit/package.json"))?;
    let state = load(Path::new("docs/open_s0/pen_unit_audit/public_state.json"))?;
    assert_eq!(packet, a.packet()?);
    let world = upa::World::reopen(a, &state)?;
    let old = &result["dependent_elimination"];
    let original: OpenJudgment = decode(&old["before"]["query"])?;
    assert_eq!(
        upa::kernel_check(&a.b, a.b.boundary(), &original).unwrap_err(),
        "UnknownGlobal"
    );
    let missing = upa::World::empty().use_term(&original).unwrap_err();
    assert_eq!(missing, "no public complete Unit package");
    let j = world.use_term(&original)?;
    assert_eq!(j, original);
    assert_eq!(json!(j), old["public_after_publication"]);
    assert_eq!(json!(j), old["with_declaration"]["normalized"]);
    assert_eq!(old["public_reopened"], true);
    let filler = a.clause().substitution().filler();
    assert_eq!(filler, &app(app(a.head(), v(1)), v(0)));
    let mut ctx = a.clause().context().clone();
    ctx.0.push(U);
    assert_eq!(
        j,
        upa::typed(
            &ctx,
            app(pen_m1_open::shift(filler, 1, 0), v(0)),
            app(v(2), v(0))
        )
    );
    let mut rows = vec![];
    for row in result["instances"].as_array().unwrap() {
        let images: Vec<Term> = decode(&row["images"])?;
        let verified = world.instance(
            &decode(&row["target_context"])?,
            &images,
            &decode(&row["equation"])?,
        )?;
        assert_eq!(verified.receipt(), &row["beta_proof"]);
        assert_eq!(
            verified.transport(a, &decode(&row["transport_goal"])?)?,
            row["transport_proof"]
        );
        rows.push(row["case"].clone());
    }
    assert_eq!(rows.len(), 8);
    assert_eq!(json!(a.beta()), result["instances"][0]["equation"]);
    let old = load(Path::new("docs/open_s0/pen_contextual_rules/result.json"))?;
    assert_eq!(old["identity"], identity());
    let mut crp = World::empty();
    let mut checked = vec![];
    for (i, module) in old["modules"].as_array().unwrap()[..4].iter().enumerate() {
        let row = &old["trajectories"][0]["stages"][i];
        assert_eq!(module["rule"], row["published"]);
        let r: Rule = decode(&row["published"])?;
        assert!(crp.next().contains(&r));
        assert_eq!(crp.publish(a, module)?, 1);
        assert_eq!(json!(crp.grants), row["public_after"]);
        for (name, s) in schemas(r) {
            let mut proof = crp.execute(a, &s)?;
            proof["name"] = json!(name);
            if s.right.is_some() {
                proof["transport"] = crp.transport(a, &s, &s.transport()?)?;
            }
            checked.push(proof.clone());
            assert!(row["executions"].as_array().unwrap().contains(&proof));
        }
    }
    assert_eq!(crp.unit(), packet);
    let wrapped = registered().compile(a)?;
    assert_eq!(
        wrapped,
        upa::typed(
            &ctx,
            a.apply(lam(U, app(v(3), v(0))), v(1), v(0)),
            app(v(2), v(0))
        )
    );
    assert_ne!(wrapped, j);
    Ok(
        json!({"UPA":state,"CRP":crp.wire(),"source":j,"filler":filler,"clause":a.clause().digest(),
        "instances":rows,"checks":checked,"before_publication":missing}),
    )
}
pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let source = Path::new("source.json");
    match std::env::args().nth(1).as_deref() {
        Some("issue") => write(source, &archive(&a)?),
        Some("replay") => {
            let old = load(source)?;
            assert_eq!(old, archive(&a)?);
            write(Path::new("generic.json"), &test(&a, &old)?)
        }
        _ => Err("expected issue or replay".into()),
    }
}

// t and s have the same constructor image R(*,*). Identity and
// constant point let the methods on both paths be literally identical.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Index {
    Left,
    Double,
    Identity,
    Point,
}
impl Index {
    fn nested(self) -> bool {
        matches!(self, Self::Left | Self::Double)
    }
    fn term(self, a: &Authority, x: Term) -> Term {
        match self {
            Self::Left => a.apply(lam(U, U), PT, x),
            Self::Double => a.apply(lam(U, U), x.clone(), x),
            Self::Identity => x,
            Self::Point => PT,
        }
    }
    fn expr(self, x: Expr) -> Expr {
        match self {
            Self::Left => ue(UT, C, x),
            Self::Double => ue(UT, x.clone(), x),
            Self::Identity => x,
            Self::Point => C,
        }
    }
    fn metas(self) -> Vec<MetaDecl> {
        let mut out = vec![md(vec![UT], s(0)), md(vec![], family(self.expr(C)))];
        if self.nested() {
            out.push(md(vec![], family(C)));
        }
        out
    }
}
fn family(x: Expr) -> Expr {
    m(0, vec![x])
}
struct ResultPath {
    ctx: DependentContext,
    generic: OpenJudgment,
    checked: OpenJudgment,
    contextual: OpenJudgment,
    beta: Value,
    images: Vec<Term>,
    x: Term,
    evidence: Value,
}
fn parts(j: &OpenJudgment) -> (&Term, &Term) {
    let OpenJudgment::HasType { term, ty, .. } = j else {
        unreachable!()
    };
    (term, ty)
}
fn requested(
    a: &Authority,
    w: &upa::World,
    schema: &OpenJudgment,
    f: &Sub,
    expected: &OpenJudgment,
) -> Result<(), String> {
    let verified = w.use_term(&apply(f, schema))?;
    if verified != *expected {
        return Err("different normalized reply".into());
    }
    assert_eq!(a.check(expected)?, verified);
    Ok(())
}
fn route(
    a: &Authority,
    w: &upa::World,
    crp: &World,
    source: &OpenJudgment,
    h: Index,
    path_a: bool,
) -> Result<ResultPath, String> {
    let mut declarations = h.metas();
    let n = declarations.len() as u32;
    let mut base = DependentContext(vec![pi(U, u(0)), app(v(0), h.term(a, PT))]);
    if h.nested() {
        base.0.push(app(v(1), PT));
    }
    // First choose the family and method, then lift over the fresh argument.
    let p = if path_a {
        lam(U, app(v(n), h.term(a, v(0))))
    } else {
        v(n - 1)
    };
    let seed = if path_a { v(n - 2) } else { v(0) };
    let prefix = map(a, a.clause().context(), &base, &[p, seed.clone()])?;
    let lifted = lift(a, &prefix, &U)?;
    let ctx = lifted.target_context().clone();
    let generic = apply(&lifted, source);
    let checked_generic = w.use_term(&generic)?;
    let arg = if path_a { v(0) } else { h.term(a, v(0)) };
    let mut update = (0..=n).rev().map(v).collect::<Vec<_>>();
    *update.last_mut().unwrap() = arg.clone();
    let restrict = map(a, &ctx, &ctx, &update)?;
    let f = compose(a, &lifted, &restrict)?;
    let raw = apply(&f, source);
    assert_eq!(raw, apply(&restrict, &generic));
    let checked = w.use_term(&raw)?;
    let linked = carried(a, source, &f)?;
    assert_eq!(checked, w.use_term(&apply(&restrict, &checked_generic))?);
    assert_eq!(parts(&checked).1, &app(v(n), h.term(a, v(0))));
    // The section from the same registered filler independently gives
    // the term at this argument, with no new eliminator declaration.
    let section = subst(&prefix, a.clause().substitution().filler());
    assert_eq!(
        parts(&raw).0,
        &app(pen_m1_open::shift(&section, 1, 0), arg.clone())
    );
    let section_type = subst(&prefix, &a.b.use_port_motive());
    a.check(&upa::typed(&base, section.clone(), section_type))?;
    requested(a, w, source, &f, &checked)?;

    // Direct contextual presentation at four grants. The compiler
    // wraps the motive even on path B, where UPA takes P literally.
    let k = if path_a { 1 } else { n as usize - 1 };
    let q = family(if path_a { h.expr(local(0)) } else { local(0) });
    let method = m(k, vec![]);
    let step = |z: Expr| {
        equation(
            declarations.clone(),
            ue(q.clone(), method.clone(), z.clone()),
            method.clone(),
            family(if path_a { h.expr(z) } else { z }),
        )
    };
    let public_beta = step(C);
    let public_step = crp.transport(a, &public_beta, &public_beta.transport()?)?;
    let point = step(if path_a { C } else { h.expr(C) });
    let z = m(n as usize, vec![]);
    declarations.push(md(vec![], UT));
    let open = typed(
        declarations,
        ue(
            q,
            method,
            if path_a { z.clone() } else { h.expr(z.clone()) },
        ),
        family(h.expr(z)),
    );
    let executed = crp.execute(a, &open)?;
    let contextual = a.check(&open.compile(a)?)?;
    assert_eq!(json!(contextual), executed["proof"]["normalized"]);
    assert_eq!(contextual, a.check(&apply(&f, &registered().compile(a)?))?);
    assert_eq!(checked == contextual, path_a);
    if !path_a {
        let attempt = eq(
            &ctx,
            parts(&checked).0.clone(),
            parts(&contextual).0.clone(),
            parts(&checked).1.clone(),
        );
        assert_eq!(a.check(&attempt).unwrap_err(), "TypeMismatch");
    }
    let reflected = open.reify_family(0)?;
    assert_eq!(reflected.compile(a)?, open.compile(a)?);
    let missing = crp.execute(a, &reflected).unwrap_err();
    assert_eq!(missing, "unavailable public rules: [Functions]");

    // The source constructor request is independent of the open
    // argument. Closing the target's u need not make the argument *.
    let claim = apply(&prefix, &a.beta());
    let issue = w.instance(&base, prefix.images(), &claim)?;
    let beta = issue.transport(a, &issue.transport_goal())?;
    assert_eq!(beta == public_step["proof"]["upa_transport"], path_a);
    let mut to_point = (0..n).rev().map(v).collect::<Vec<_>>();
    to_point.push(PT);
    let close = map(a, &ctx, &base, &to_point)?;
    let composed = compose(a, &f, &close)?;
    let restricted = apply(&composed, source);
    assert_eq!(restricted, apply(&close, &raw));
    w.use_term(&restricted)?;
    let shot = eq(
        &base,
        parts(&restricted).0.clone(),
        seed,
        parts(&restricted).1.clone(),
    );
    let fires = path_a || !h.nested();
    assert_eq!(shot == claim, fires);
    let result = if fires {
        let second = w.instance(&base, prefix.images(), &shot)?;
        assert_eq!(second.receipt(), issue.receipt());
        assert_eq!(crp.transport(a, &point, &point.transport()?)?, public_step);
        json!("constructor")
    } else {
        let refused = deny(
            "unreduced_scrutinee",
            w.instance(&base, prefix.images(), &shot),
        );
        assert_eq!(
            refused["reason"],
            "equation is not the authenticated beta instance"
        );
        let err = crp.execute(a, &point).unwrap_err();
        assert_eq!(err, "Unit beta scrutinee is not the constructor");
        json!({"UPA":refused,"CRP":err})
    };
    let evidence = json!({"family_path":path_a,"index":format!("{h:?}"),"prefix":show(&prefix),"section":section,
        "lifted":show(&lifted),"generic":checked_generic,"argument_change":show(&restrict),"complete":show(&f),
        "raw":raw,"registered_image":checked,"linked":linked,"contextual_request":open,"contextual_image":contextual,
        "reified_refusal":missing,"constructor":beta,"public_beta":public_beta,
        "close":show(&close),"restricted":restricted,"after_closing":result});
    Ok(ResultPath {
        ctx,
        generic: checked_generic,
        checked,
        contextual,
        beta,
        images: f.images().to_vec(),
        x: arg,
        evidence,
    })
}

// A fresh predicate on a type, or on a term of a type, is an
// independently supplied observation. Check both directions.
fn observer(
    a: &Authority,
    c: &DependentContext,
    ty: Term,
    x: &Term,
    y: &Term,
    same: bool,
) -> Result<Value, String> {
    for t in [x, y] {
        a.check(&upa::typed(c, t.clone(), ty.clone()))?;
    }
    let equation = eq(c, x.clone(), y.clone(), ty.clone());
    let compare = a.check(&equation);
    if same {
        compare?;
    } else {
        assert_eq!(compare.unwrap_err(), "TypeMismatch");
    }
    for (old, new) in [(x, y), (y, x)] {
        let mut ctx = c.clone();
        ctx.0.extend([
            pi(ty.clone(), u(0)),
            app(v(0), pen_m1_open::shift(old, 1, 0)),
        ]);
        let ask = |z: &Term| upa::typed(&ctx, v(0), app(v(1), pen_m1_open::shift(z, 2, 0)));
        a.check(&ask(old))?;
        if same {
            a.check(&ask(new))?;
        } else {
            assert_eq!(a.check(&ask(new)).unwrap_err(), "TypeMismatch");
        }
    }
    Ok(json!({"comparison":equation,"same":same,"both_crossed_d":same}))
}
fn compare_paths(
    a: &Authority,
    w: &upa::World,
    source: &OpenJudgment,
    left: &ResultPath,
    right: &ResultPath,
    same_index: bool,
    identity: bool,
) -> Result<Value, String> {
    assert_eq!(left.ctx, right.ctx);
    let c = &left.ctx;
    let (x, tx) = parts(&left.checked);
    let (y, ty) = parts(&right.checked);
    let types = observer(a, c, u(0), tx, ty, same_index)?;
    let (linked, other) = (&left.evidence["linked"], &right.evidence["linked"]);
    assert_eq!(linked["checked"] == other["checked"], same_index);
    assert_ne!(linked["digest"], other["digest"]);
    let mut stock = Value::Null;
    let mut public = Value::Null;
    if same_index {
        stock = observer(a, c, tx.clone(), x, y, false)?;
        public = observer(
            a,
            c,
            tx.clone(),
            parts(&left.contextual).0,
            parts(&right.contextual).0,
            identity,
        )?;
    } else {
        assert_eq!(
            a.check(&upa::typed(c, x.clone(), ty.clone())).unwrap_err(),
            "TypeMismatch"
        );
        assert_eq!(
            a.check(&upa::typed(c, y.clone(), tx.clone())).unwrap_err(),
            "TypeMismatch"
        );
    }
    let mut frozen = vec![];
    for (p, q) in [(left, right), (right, left)] {
        let OpenJudgment::HasType { context, .. } = source else {
            unreachable!()
        };
        let f = map(a, context, c, &p.images)?;
        let refusal = requested(a, w, source, &f, &q.checked).unwrap_err();
        assert_eq!(refusal, "different normalized reply");
        // Where the common type is all that is requested, both check.
        let supplied = upa::typed(c, parts(&q.checked).0.clone(), parts(&p.checked).1.clone());
        if same_index {
            w.use_term(&supplied)?;
        } else {
            assert_eq!(w.use_term(&supplied).unwrap_err(), "TypeMismatch");
        }
        frozen.push(refusal);
    }
    Ok(json!({"types":types,"UPA_terms":stock,"CRP_terms":public,"fixed_map_driver":frozen}))
}

// Lift the type-indexed observer at the source. The target can forget
// different map images even when the complete lifted substitutions differ.
fn carried(a: &Authority, source: &OpenJudgment, f: &Sub) -> Result<Value, String> {
    let pred = pi(u(0), u(0));
    let family = parts(source).1;
    let seed = app(v(0), pen_m1_open::shift(family, 1, 0));
    let mut ctx = f.source_context().clone();
    ctx.0.extend([pred.clone(), seed.clone()]);
    let query = upa::typed(&ctx, v(0), app(v(1), pen_m1_open::shift(family, 2, 0)));
    let original = a.check(&query)?;
    let h = lift(a, &lift(a, f, &pred)?, &seed)?;
    let answer = a.check(&apply(&h, &original))?;
    Ok(json!({"digest":h.digest(),"checked":answer}))
}
fn beta_cross(
    a: &Authority,
    w: &upa::World,
    p: &ResultPath,
    q: &ResultPath,
    same: bool,
) -> Result<Value, String> {
    let old = &p.beta["beta_instance"];
    let ctx: DependentContext = decode(&old["target_context"])?;
    let pair: Vec<Term> = decode(&old["images"])?;
    let stored = w.instance(&ctx, &pair, &decode(&old["conclusion"])?)?;
    let test = w.instance(
        &ctx,
        &pair,
        &decode(&q.beta["beta_instance"]["conclusion"])?,
    );
    let transport = stored.transport(a, &decode(&q.beta["conclusion"])?);
    if same {
        assert_eq!(test?.receipt(), stored.receipt());
        assert_eq!(transport?, p.beta);
    } else {
        assert_eq!(
            test.err().as_deref(),
            Some("equation is not the authenticated beta instance")
        );
        assert_eq!(
            transport.unwrap_err(),
            "transport is not the checked instance consequence"
        );
    }
    Ok(json!(same))
}

// Postcompose the original paths with independently supplied families.
// Every row has the same target telescope throughout a comparison.
fn future(
    a: &Authority,
    w: &upa::World,
    source: &OpenJudgment,
    paths: [&ResultPath; 4],
    nested: bool,
) -> Result<Value, String> {
    let OpenJudgment::HasType { context: src, .. } = source else {
        unreachable!()
    };
    let r = |x, y| a.apply(lam(U, U), x, y);
    let point = r(PT, PT);
    let mut entries = vec![pi(U, u(0))];
    if nested {
        entries.push(app(v(0), point.clone()));
        entries.push(app(v(1), r(point.clone(), PT)));
        entries.push(app(v(2), PT));
    } else {
        entries.push(app(v(0), PT));
    }
    entries.push(U);
    let target = DependentContext(entries);
    let mut rows = vec![];
    let mut histories = vec![];
    let mut outer = vec![];
    let choices = if nested { 4 } else { 2 };
    for i in 0..choices {
        let images = if nested {
            let family = match i {
                0 => v(4),
                1 => lam(U, app(v(5), v(0))),
                2 => lam(U, app(v(5), r(v(0), PT))),
                3 => lam(U, app(v(5), point.clone())),
                _ => unreachable!(),
            };
            vec![
                family,
                if i == 2 { v(2) } else { v(3) },
                if i < 2 { v(1) } else { v(3) },
                v(0),
            ]
        } else {
            vec![
                if i == 0 { v(2) } else { lam(U, app(v(3), PT)) },
                v(1),
                v(0),
            ]
        };
        let g = map(a, &paths[0].ctx, &target, &images)?;
        for prev in &outer {
            let prev: &Sub = prev;
            assert_ne!(prev.digest(), g.digest());
            let j = eq(
                &target,
                prev.images()[0].clone(),
                g.images()[0].clone(),
                pi(U, u(0)),
            );
            assert_eq!(a.check(&j).unwrap_err(), "TypeMismatch");
        }
        let mut results = vec![];
        let mut records = vec![];
        for p in paths {
            let old = map(a, src, &p.ctx, &p.images)?;
            let composite = compose(a, &old, &g)?;
            let j = w.use_term(&apply(&composite, source))?;
            assert_eq!(j, w.use_term(&apply(&g, &p.checked))?);
            let f = map(a, a.clause().context(), &target, &composite.images()[..2])?;
            let step = w.instance(&target, f.images(), &apply(&f, &a.beta()))?;
            let beta = step.transport(a, &step.transport_goal())?;
            let carried = carried(a, source, &composite)?;
            records.push(
                json!({"composite":show(&composite),"image":j,"lifted":carried,
                "beta":step.receipt()["substitution_digest"]}),
            );
            results.push((composite, j, beta, carried));
        }
        // A_t and B_t agree on the type, as do A_s and B_s.
        assert_eq!(parts(&results[0].1).1, parts(&results[1].1).1);
        assert_eq!(parts(&results[2].1).1, parts(&results[3].1).1);
        let ignores = if nested { i == 3 } else { i == 1 };
        assert_eq!(results[0].1 == results[2].1, ignores);
        assert_eq!(results[0].0.images()[1], results[2].0.images()[1]);
        assert_ne!(results[1].1, results[3].1);
        assert_eq!(results[1].2, results[3].2);
        if !nested {
            assert_eq!(results[0].0.images()[1], v(1));
        }
        rows.push(json!({"future":show(&g),"At_Bt_As_Bs":records}));
        outer.push(g);
        histories.push(results);
    }
    let mut pairs = vec![];
    for (i, x) in histories.iter().enumerate() {
        for (j, y) in histories.iter().enumerate() {
            let expected = if nested {
                i == j || i < 2 && j < 2
            } else {
                true
            };
            let later = if nested { expected } else { i == j };
            for (column, same) in [expected, i == j, later, i == j].into_iter().enumerate() {
                let (f, p, b, d) = &x[column];
                let (g, q, c, e) = &y[column];
                assert_eq!(f.images() == g.images(), same);
                assert_eq!(f.digest() == g.digest(), same);
                assert_eq!(p == q, same);
                assert_eq!(b == c, same);
                if column == 0 || column == 2 {
                    assert_eq!(parts(p).1 == parts(q).1, same);
                    assert_eq!(d == e, same);
                    assert_eq!(d["checked"] == e["checked"], same);
                    observer(a, &target, u(0), parts(p).1, parts(q).1, same)?;
                }
            }
            pairs.push(json!({"left":i,"right":j,"same_A_t":expected,"same_A_s":later}));
        }
    }
    Ok(json!({"post":rows,"pairs":pairs}))
}

fn panel(
    a: &Authority,
    w: &upa::World,
    crp: &World,
    source: &OpenJudgment,
    t: Index,
    s: Index,
) -> Result<Value, String> {
    let at = route(a, w, crp, source, t, true)?;
    let bt = route(a, w, crp, source, t, false)?;
    let as_ = route(a, w, crp, source, s, true)?;
    let bs = route(a, w, crp, source, s, false)?;
    assert_eq!(at.ctx, bs.ctx);
    assert_eq!(at.x, as_.x);
    assert_ne!(bt.x, bs.x);
    assert_eq!(bt.generic, bs.generic);
    assert_eq!(bt.beta, bs.beta);
    assert_ne!(at.beta, as_.beta);
    assert_ne!(at.beta, bt.beta);
    assert_eq!(
        at.evidence["contextual_request"] == bt.evidence["contextual_request"],
        !t.nested()
    );
    assert_ne!(
        as_.evidence["contextual_request"],
        bs.evidence["contextual_request"]
    );
    if t.nested() {
        // At opaque P the two method assumptions cannot be interchanged by stock conversion.
        let mut base = at.ctx.clone();
        base.0.pop();
        for (seed, arg) in [(v(0), t.term(a, PT)), (v(1), PT)] {
            assert_eq!(
                a.check(&upa::typed(&base, seed, app(v(2), arg)))
                    .unwrap_err(),
                "TypeMismatch"
            );
        }
    }
    assert_eq!(at.images[1..], as_.images[1..]);
    assert_ne!(at.images[0], as_.images[0]);
    assert_eq!(bt.images[..2], bs.images[..2]);
    assert_eq!(at.images[1] == bt.images[1], !t.nested());
    assert_eq!(
        parts(&bt.generic).1,
        &app(v(if t.nested() { 3 } else { 2 }), v(0))
    );
    let future = if t.nested() {
        future(a, w, source, [&at, &bt, &as_, &bs], true)?
    } else {
        future(a, w, source, [&as_, &bs, &at, &bt], false)?
    };
    let pairs = [
        compare_paths(a, w, source, &at, &bt, true, !t.nested())?,
        compare_paths(a, w, source, &as_, &bt, false, false)?,
        compare_paths(a, w, source, &as_, &bs, true, false)?,
        compare_paths(a, w, source, &at, &bs, false, false)?,
    ];
    let mut changed = vec![];
    for (from, to) in [(&at, &as_), (&bt, &bs)] {
        let OpenJudgment::HasType { context, .. } = source else {
            unreachable!()
        };
        let old = map(a, context, &from.ctx, &from.images)?;
        let new = map(a, context, &to.ctx, &to.images)?;
        assert_eq!(
            requested(a, w, source, &old, &to.checked).unwrap_err(),
            "different normalized reply"
        );
        requested(a, w, source, &new, &to.checked)?;
        changed.push(json!({"first":old.digest(),"next":new.digest(),
                "fixed_beta":beta_cross(a,w,from,to,from.beta==to.beta)?}));
    }
    Ok(
        json!({"A_t":at.evidence,"B_t":bt.evidence,"A_s":as_.evidence,"B_s":bs.evidence,
       "comparisons":pairs,"changes":changed,"future":future}),
    )
}

fn test(a: &Authority, old: &Value) -> Result<Value, String> {
    let w = upa::World::reopen(a, &old["UPA"])?;
    let crp = World::reopen(a, &old["CRP"])?;
    let source = decode(&old["source"])?;
    let point = Index::Left.term(a, PT);
    assert_eq!(point, Index::Double.term(a, PT));
    let empty = DependentContext::default();
    assert_eq!(
        a.check(&eq(&empty, point.clone(), PT, U)).unwrap_err(),
        "TypeMismatch"
    );
    let f = map(a, a.clause().context(), &empty, &[lam(U, U), PT])?;
    let reduced = w.instance(&empty, f.images(), &apply(&f, &a.beta()))?;
    assert_eq!(reduced.receipt()["conclusion"]["left"], json!(point));
    assert_eq!(reduced.right(), &PT);
    let transport = reduced.transport(a, &reduced.transport_goal())?;
    let nested = panel(a, &w, &crp, &source, Index::Left, Index::Double)?;
    let controls = panel(a, &w, &crp, &source, Index::Identity, Index::Point)?;
    write(Path::new("independent.json"), &independent(a, &w)?)?;
    assert_eq!(w.wire(), old["UPA"]);
    assert_eq!(crp.wire(), old["CRP"]);
    println!("Replayed UPA and CRP archives, eight typed routes and all crossed observations.");
    Ok(json!({"point_step":transport,"nested":nested,"point_preserving":controls}))
}

// Both the external family and the fresh argument may now change.
// Retain only normalized types when counting collisions.
fn independent(a: &Authority, w: &upa::World) -> Result<Value, String> {
    use std::collections::BTreeMap;
    let r = |x, y| a.apply(lam(U, U), x, y);
    let t = |x| r(PT, x);
    let s = |x: Term| r(x.clone(), x);
    let pt = t(PT);
    let src = DependentContext(vec![pi(U, u(0)), app(v(0), pt.clone()), U]);
    let dst = DependentContext(vec![
        pi(U, u(0)),
        U,
        app(v(1), pt.clone()),
        app(v(2), t(pt.clone())),
        app(v(3), r(pt.clone(), PT)),
    ]);
    let choices = [
        (v(4), v(2)),
        (lam(U, app(v(5), t(pt.clone()))), v(1)),
        (lam(U, app(v(5), v(0))), v(2)),
        (lam(U, app(v(5), pt.clone())), v(2)),
        (lam(U, app(v(5), r(v(0), PT))), v(0)),
        (lam(U, app(v(5), t(v(0)))), v(1)),
    ];
    let args = [
        PT,
        pt.clone(),
        v(3),
        t(v(3)),
        s(v(3)),
        r(v(3), PT),
        app(lam(U, v(0)), pt.clone()),
    ];
    let query = |x| app(v(2), x);
    let mut rows = vec![];
    let mut queries: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut with_type: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (i, (g, meth)) in choices.iter().enumerate() {
        for (j, x) in args.iter().enumerate() {
            a.check(&upa::typed(&dst, x.clone(), U))?;
            let f = map(a, &src, &dst, &[g.clone(), meth.clone(), x.clone()])?;
            assert_eq!(f.images()[2] != *x, j == 6);
            let norm = |arg| -> Result<Term, String> {
                let q = subst(&f, &query(arg));
                let OpenJudgment::HasType { term, .. } = a.check(&upa::typed(&dst, q, u(0)))?
                else {
                    unreachable!()
                };
                Ok(term)
            };
            let method = norm(pt.clone())?;
            a.check(&upa::typed(&dst, meth.clone(), method.clone()))?;
            let input = norm(t(v(0)))?;
            let output = norm(s(v(0)))?;
            for (tree, goal) in [(t(v(0)), &input), (s(v(0)), &output)] {
                let base = map(
                    a,
                    &a.clause().context(),
                    &src,
                    &[lam(U, app(v(3), tree)), v(1)],
                )?;
                let chosen = compose(a, &base, &f)?;
                let term = a.apply(
                    chosen.images()[0].clone(),
                    meth.clone(),
                    f.images()[2].clone(),
                );
                w.use_term(&upa::typed(&dst, term, goal.clone()))?;
                w.instance(&dst, chosen.images(), &apply(&chosen, &a.beta()))?;
            }
            let key = |x: &Value| serde_json::to_string(x).unwrap();
            queries
                .entry(key(&json!(input)))
                .or_default()
                .insert(key(&json!(output)));
            with_type
                .entry(key(&json!([method, input])))
                .or_default()
                .insert(key(&json!(output)));
            rows.push(json!({"family":i,"argument":j,"digest":f.digest(),"method":method,"input":input,"output":output}));
        }
    }
    let x = &rows[1];
    let y = &rows[args.len() + 1];
    assert_eq!(x["input"], y["input"]);
    assert_eq!(x["input"], json!(app(v(4), t(pt.clone()))));
    assert_eq!(x["output"], json!(app(v(4), s(pt.clone()))));
    assert_eq!(y["output"], y["input"]);
    let l = &rows[3];
    let r = &rows[5 * args.len() + 2];
    assert_eq!(l["input"], r["input"]);
    assert_eq!(l["input"], json!(app(v(4), t(t(v(3))))));
    assert_eq!(l["output"], json!(app(v(4), s(t(v(3))))));
    assert_eq!(r["output"], json!(app(v(4), t(s(v(3))))));
    for (first, second) in [(x, y), (l, r)] {
        observer(
            a,
            &dst,
            u(0),
            &decode(&first["input"])?,
            &decode(&second["input"])?,
            true,
        )?;
    }
    for k in ["method", "output"] {
        observer(a, &dst, u(0), &decode(&x[k])?, &decode(&y[k])?, false)?;
        observer(a, &dst, u(0), &decode(&l[k])?, &decode(&r[k])?, false)?;
    }
    for chunk in rows.chunks(args.len()) {
        assert_eq!(chunk[1]["digest"], chunk[6]["digest"]);
    }
    let bad = queries.values().filter(|vals| vals.len() > 1).count();
    assert_eq!(
        (rows.len(), queries.len(), bad, with_type.len()),
        (42, 16, 2, 18)
    );
    assert!(with_type.values().all(|vals| vals.len() == 1));
    println!(
        "{} cases, {} inputs, {bad} ambiguous, {} method/input pairs all unambiguous",
        rows.len(),
        queries.len(),
        with_type.len()
    );
    Ok(
        json!({"context":dst,"families_and_methods":choices,"arguments":args,"cases":rows,
        "inputs":queries.len(),"ambiguous":bad,"with_method":with_type.len(),"ambiguous_with_method":0}),
    )
}
