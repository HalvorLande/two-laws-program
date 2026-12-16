//! A registered eliminator, two derived calls, and an externally
//! supplied choice between them. Stages run in separate processes.
use super::*;
use pen_demand::gsc::{
    GscOutcome, current_gsc_verifier_manifest_v1, verify_gsc_reference_agreement_v1,
    verify_gsc_verifier_manifest_v1,
};
use pen_gf2::run_registered_one_nullary_inductive_slice;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    lift_typed_substitution_v1, verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, app, eq, kernel_check, lam, pi, u, v};

const U: Term = Term::UnitType;
const PT: Term = Term::Unit;
const UT: Expr = Expr::UnitType;
const C: Expr = Expr::Unit;

fn gsc<T>(r: GscOutcome<T>) -> Result<T, String> {
    match r {
        GscOutcome::Proven(x) => Ok(x),
        GscOutcome::Unknown(e) => Err(format!("Unverified GF2: {e:?}")),
    }
}

fn registration(a: &Authority) -> Result<Value, String> {
    let b = &a.b;
    let (k, s) = (b.kernel(), b.semantic());
    let agreement = gsc(verify_gsc_reference_agreement_v1(k, s))?;
    let manifest = gsc(current_gsc_verifier_manifest_v1(s, k, &agreement))?;
    let verified = gsc(verify_gsc_verifier_manifest_v1(s, k, &agreement, &manifest))?;
    let slice = gsc(run_registered_one_nullary_inductive_slice(
        k,
        s,
        &verified,
        b.inventory(),
        b.history().origin_cutoff_q3_registry(),
    ))?;
    assert_eq!(slice.equations().clause().digest(), a.clause().digest());

    let carrier = slice.candidate_carrier();
    let quotient = slice.quotient();
    assert!(carrier.is_exhaustive() && quotient.is_complete());
    assert_eq!(carrier.candidate_count(), 1);
    assert_eq!(quotient.response_count(), 1);
    assert_eq!(quotient.classes_len(), 1);
    let section = slice.response().use_derivation().term();
    assert_eq!(section, &app(app(a.head(), v(1)), v(0)));
    assert_eq!(section, a.clause().substitution().filler());
    Ok(
        json!({"B3":b.boundary().digest(),"slice":slice.digest(),"carrier":carrier.digest(),
       "exhaustive":true,"classes":1,"candidates":1,"use":section,"beta":a.beta()}),
    )
}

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
fn mismatch(
    a: &Authority,
    c: &DependentContext,
    left: Term,
    right: Term,
    ty: Term,
) -> Result<Value, String> {
    for t in [&left, &right] {
        a.check(&upa::typed(c, t.clone(), ty.clone()))?;
    }
    let j = eq(c, left, right, ty);
    let err = a.check(&j).expect_err("extra equality accepted");
    assert_eq!(err, "TypeMismatch");
    Ok(json!({"query":j,"error":err}))
}
fn specialize(s: &Sub, j: &OpenJudgment) -> OpenJudgment {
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
        _ => panic!("unexpected judgment kind"),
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

fn pick_ty() -> Term {
    pi(u(0), pi(v(0), pi(v(1), v(2))))
}
fn sample_selector(i: u32) -> Term {
    lam(u(0), lam(v(0), lam(v(1), v(i))))
}
fn unary_ty() -> Term {
    pi(U, U)
}
fn trigger(i: u32) -> Term {
    lam(U, if i == 0 { PT } else { v(0) })
}

// Choose before loading any eliminator protocol or any P, m or z.
// The B3 kernel already has function syntax. This routine supplies
// these terms and does not generate a historical choice obligation.
fn selection() -> Result<Value, String> {
    let b = pen_m1_open::load_b3().map_err(|e| format!("{e:?}"))?;
    let sig = b.boundary();
    let pair = DependentContext(vec![pick_ty(), unary_ty()]);
    let empty = DependentContext::default();
    let ctx = DependentContext(vec![u(0), v(0), v(1)]);
    let mut rows = vec![];
    for index in [0, 1] {
        let selector = sample_selector(1 - index);
        let unary = trigger(index);
        let pair_map = proven(verify_typed_simultaneous_substitution_v1(
            b.kernel(),
            sig,
            &pair,
            &empty,
            &[selector.clone(), unary.clone()],
        ))?;
        let result = app(app(app(selector, v(2)), v(1)), v(0));
        let projection = kernel_check(&b, sig, &eq(&ctx, result, v(1 - index), v(2)))?;
        let point = kernel_check(&b, sig, &eq(&empty, app(unary, PT), PT, U))?;
        rows.push(json!({"choice":show(&pair_map),"projection":projection,"at_point":point}));
    }
    Ok(json!({"B3":sig.digest(),"rows":rows}))
}

fn worlds(a: &Authority) -> Result<[World; 3], String> {
    let mut w = World::empty();
    let mut seen = vec![];
    for r in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
        Rule::Functions,
    ] {
        assert!(w.next().contains(&r));
        let packet = certify(a, r, &a.packet()?)?;
        w.publish(a, &packet)?;
        if w.grants.len() >= 3 {
            seen.push(World::reopen(a, &w.wire())?);
        }
    }
    seen.try_into().map_err(|_| "expected three worlds".into())
}

pub(super) fn dispatch() -> Result<(), String> {
    match std::env::args().nth(1).as_deref() {
        Some("select") => write(Path::new("selection.json"), &selection()?),
        Some("check") => check(),
        _ => Err("expected select or check".into()),
    }
}

// The unwrapped UPA expression uses P itself. The contextual compiler
// always inserts a lambda around the motive.
fn terms(a: &Authority, wrapped: bool) -> [Term; 2] {
    let p = if wrapped {
        lam(U, app(v(3), v(0)))
    } else {
        v(2)
    };
    let first = a.apply(p, v(1), v(0));
    let second = a.apply(lam(U, app(v(3), v(1))), first.clone(), v(0));
    [first, second]
}
fn family_at(t: Expr) -> Expr {
    m(0, vec![t])
}
fn calls(x: Expr) -> [Expr; 2] {
    let first = ue(family_at(local(0)), m(1, vec![]), x.clone());
    let second = ue(family_at(x.clone()), first.clone(), x);
    [first, second]
}
fn named(rule: Rule, name: &str) -> Schema {
    schemas(rule)
        .into_iter()
        .find(|(key, _)| *key == name)
        .unwrap()
        .1
}
fn telescope() -> Vec<MetaDecl> {
    named(Rule::UnitElimination, "unit_dependent_use").metas
}
fn gamma_z(a: &Authority) -> DependentContext {
    let mut c = a.clause().context().clone();
    c.0.push(U);
    c
}

fn chain(a: &Authority, w: &World, wrapped: bool) -> Result<Value, String> {
    let g = a.clause().context();
    let c = gamma_z(a);
    let close = map(a, &c, g, &[v(1), v(0), PT])?;
    let [x, y] = terms(a, wrapped);
    let goal = app(v(2), v(0));
    let fresh = mismatch(a, &c, x.clone(), y.clone(), goal)?;
    let mut sections = vec![];
    for t in [&x, &y] {
        let j = upa::typed(g, lam(U, t.clone()), a.b.use_port_motive());
        a.check(&j)?;
        sections.push(j);
    }
    let left = subst(&close, &x);
    let right = subst(&close, &y);
    let p = if wrapped {
        lam(U, app(v(2), v(0)))
    } else {
        v(1)
    };
    let constant = lam(U, app(v(2), PT));
    let first = eq(g, left.clone(), v(0), app(p.clone(), PT));
    let second = eq(g, right.clone(), left.clone(), app(constant.clone(), PT));
    let full = eq(g, right.clone(), v(0), app(constant.clone(), PT));
    if !wrapped {
        assert_eq!(first, a.beta());
    }
    // Ask for the exact UPA claims, including the unreduced type.
    let package = upa::Package::reconstruct(a, &w.unit())?;
    let one = package.instantiate(g, &[p, v(0)], &first)?;
    let outer_args = [constant, left.clone()];
    let two = package.instantiate(g, &outer_args, &second)?;
    let wrong = deny(
        "one_step_b_to_method",
        package.instantiate(g, &outer_args, &full),
    );
    assert_eq!(
        wrong["reason"],
        "equation is not the authenticated beta instance"
    );
    let one_transport = one.transport(a, &one.transport_goal())?;
    let two_transport = two.transport(a, &two.transport_goal())?;
    let exact = upa::typed(
        g,
        lam(
            pi(two.ty().clone(), u(0)),
            lam(app(v(0), pen_m1_open::shift(&right, 1, 0)), v(0)),
        ),
        two.transported_type(&v(0)),
    );
    let refused = deny("outer_transport_to_method", two.transport(a, &exact));
    assert_eq!(
        refused["reason"],
        "transport is not the checked instance consequence"
    );
    let mid_type = a.check(&eq(g, two.ty().clone(), one.ty().clone(), u(0)))?;
    assert_eq!(two.right(), &left);
    // Compare the two interfaces of the evidence handoff. This
    // verifies adjacency only. It issues no transitive proof token.
    let middle = |proof: &Value, key: &str| -> Result<OpenJudgment, String> {
        let context = serde_json::from_value(proof["predicate_context"].clone())
            .map_err(|e| e.to_string())?;
        let term = serde_json::from_value(proof[key].clone()).map_err(|e| e.to_string())?;
        a.check(&OpenJudgment::TypeFormation { context, term })
    };
    let handoff = middle(&two_transport, "predicate_right")?;
    assert_eq!(handoff, middle(&one_transport, "predicate_left")?);
    for j in [&first, &second, &full] {
        assert_eq!(a.check(j).unwrap_err(), "TypeMismatch");
    }

    let mut public = Value::Null;
    if wrapped {
        for (src, t) in calls(m(2, vec![])).into_iter().zip([x, y]) {
            let request = typed(telescope(), src, family_at(m(2, vec![])));
            w.execute(a, &request)?;
            assert_eq!(request.compile(a)?, upa::typed(&c, t, app(v(2), v(0))));
        }
        let [a0, b0] = calls(C);
        let inner = unit_beta();
        assert_eq!(inner.left, a0);
        let outer = equation(inner.metas.clone(), b0, a0, family_at(C));
        let mut combined = outer.clone();
        combined.right = Some(m(1, vec![]));
        for (query, transport) in [(&inner, &one_transport), (&outer, &two_transport)] {
            let replay = w.transport(a, query, &query.transport()?)?;
            assert_eq!(replay["proof"]["upa_transport"], *transport);
        }
        let err = w.execute(a, &combined).unwrap_err();
        assert_eq!(err, "TypeMismatch");
        assert_eq!(
            w.transport(a, &combined, &combined.transport()?)
                .unwrap_err(),
            err
        );
        public = json!({"outer":outer,"inner":inner,"combined":combined,"try_combined":err});
    }
    Ok(
        json!({"wrapped":wrapped,"fresh":fresh,"sections":sections,"at_constructor":show(&close),
        "outer":two.receipt(),"inner":one.receipt(),"endpoint":full,"stock":"TypeMismatch",
        "single_step":wrong,"single_transport":refused,"attempted_transport":exact,
        "outer_transport":two_transport,"inner_transport":one_transport,
        "middle_type":mid_type,"middle_predicate":handoff,"CRP":public}),
    )
}

// The abstract control has no Unit syntax. A, c and H are independent
// parameters, and H has no supplied computation rule. Both proposed
// bodies are available as ordinary expressions in this context.
fn abstract_call(second: bool, under_binder: bool, point: bool) -> Expr {
    let x = if point {
        m(1, vec![])
    } else if under_binder {
        local(0)
    } else {
        m(5, vec![])
    };
    let lifted = if under_binder { local(1) } else { x.clone() };
    let p = m(3, vec![]);
    let head = |q, t| ap(ap(ap(m(2, vec![]), q), t), x.clone());
    let inner = head(p.clone(), m(4, vec![]));
    if second {
        head(l(m(0, vec![]), ap(p, lifted)), inner)
    } else {
        inner
    }
}
fn functions(a: &Authority, five: &World) -> Result<Value, String> {
    let mut pre = World::empty();
    for r in [Rule::Universe, Rule::Functions] {
        pre.publish(a, &certify(a, r, &Value::Null)?)?;
    }
    let generic = named(Rule::Functions, "function_beta");
    let proof = pre.execute(a, &generic)?;
    assert_eq!(proof["proof"]["kind"], "native_kernel");
    let generic_t = pre.transport(a, &generic, &generic.transport()?)?;
    assert_eq!(generic_t["proof"]["kind"], "native_kernel");
    let ax = m(0, vec![]);
    let c = m(1, vec![]);
    let pred = p(ax.clone(), s(0));
    let motive = ap(local(2), local(0));
    let h = p(
        pred.clone(),
        p(ap(local(0), c.clone()), p(ax.clone(), motive)),
    );
    let metas = vec![
        md(vec![], s(0)),
        md(vec![], ax.clone()),
        md(vec![], h),
        md(vec![], pred),
        md(vec![], ap(m(3, vec![]), c.clone())),
        md(vec![], ax.clone()),
    ];
    let z = m(5, vec![]);
    let ctx = gamma_z(a);
    let mut rows = vec![];
    for j in 0..2 {
        let inside = abstract_call(j == 1, true, false);
        let outside = abstract_call(j == 1, false, false);
        let lambda = l(ax.clone(), inside);
        let request = equation(
            metas.clone(),
            ap(lambda.clone(), z.clone()),
            outside,
            ap(m(3, vec![]), z.clone()),
        );
        let generic_instance = pre.execute(a, &request)?;
        let pre_transport = pre.transport(a, &request, &request.transport()?)?;
        kernel_check(&a.b, a.b.boundary(), &request.compile(a)?)?;
        let origin = request.context(a)?;
        let first_images = [v(5), v(2), lambda.compile(a, &metas, 0)?, v(0)];
        let first = proven(verify_typed_simultaneous_substitution_v1(
            a.b.kernel(),
            a.b.boundary(),
            &generic.context(a)?,
            &origin,
            &first_images,
        ))?;
        let generic_image = specialize(&first, &generic.compile(a)?);
        assert_eq!(
            kernel_check(&a.b, a.b.boundary(), &generic_image)?,
            a.check(&request.compile(a)?)?
        );
        let missing = equation(
            metas.clone(),
            abstract_call(j == 1, false, true),
            m(4, vec![]),
            ap(m(3, vec![]), c.clone()),
        );
        assert_eq!(pre.execute(a, &missing).unwrap_err(), "TypeMismatch");
        let mut images = vec![];
        for wrapped in [false, true] {
            let motive = if wrapped {
                lam(U, app(v(3), v(0)))
            } else {
                v(2)
            };
            let cut = map(
                a,
                &origin,
                &ctx,
                &[U, PT, a.head(), motive.clone(), v(1), v(0)],
            )?;
            // Recheck the old substitution against the extended signature
            // before composing. No old token is treated as new authority.
            let old = map(a, &generic.context(a)?, &origin, &first_images)?;
            let composite = compose(a, &old, &cut)?;
            let term = terms(a, wrapped)[j].clone();
            let k = pen_m1_open::shift(&lam(U, term.clone()), 1, 0);
            let direct = map(a, &generic.context(a)?, &ctx, &[U, motive, k, v(0)])?;
            assert_eq!(composite.images(), direct.images());
            let applied = specialize(&direct, &generic.compile(a)?);
            let normalized = a.check(&applied)?;
            assert_eq!(
                normalized,
                a.check(&specialize(&cut, &request.compile(a)?))?
            );
            let OpenJudgment::DefinitionallyEqual { right, .. } = &applied else {
                unreachable!()
            };
            a.check(&eq(&ctx, right.clone(), term, app(v(2), v(0))))?;
            images.push(
                json!({"wrapped":wrapped,"assignment":show(&cut),"function_map":show(&direct),
                "typed_image":applied,"normalized":normalized}),
            );
        }
        let base = ue(family_at(local(0)), m(1, vec![]), local(0));
        let body = if j == 0 {
            base
        } else {
            ue(family_at(local(1)), base, local(0))
        };
        let x = m(2, vec![]);
        let fresh = equation(
            telescope(),
            ap(l(UT, body), x.clone()),
            calls(x.clone())[j].clone(),
            family_at(x),
        );
        let stock = a.check(&fresh.compile(a)?)?;
        assert_eq!(json!(stock), images[1]["normalized"]);
        let refused = five.execute(a, &fresh).unwrap_err();
        assert_eq!(refused, "outside registered Unit equation profile");
        assert_eq!(
            five.transport(a, &fresh, &fresh.transport()?).unwrap_err(),
            refused
        );
        rows.push(
            json!({"before":request,"original":generic_instance["backend"],"pre_map":show(&first),
            "abstract_transport":pre_transport["proof"]["kind"],"constructor_without_law":missing,
            "pre_constructor":"TypeMismatch","images":images,"independent":fresh,
            "stock":stock,"after_public":refused}),
        );
    }
    Ok(json!({"generic":proof,"grants":pre.grants,"cases":rows}))
}

// An early parameter can be a polymorphic binary projection or a unary
// Unit map. Both controls are supplied before P,m,z. The second body
// uses only a(z) and the trigger K(z) in its syntax.
fn chosen(unary: bool, t: Expr) -> Schema {
    let field = if unary {
        md(vec![UT], UT)
    } else {
        md(vec![s(0), local(0), local(1)], local(2))
    };
    let p = |x| m(1, vec![x]);
    let args = vec![field, md(vec![UT], s(0)), md(vec![], p(C)), md(vec![], UT)];
    let inner = ue(p(local(0)), m(2, vec![]), t.clone());
    let second = ue(p(t.clone()), inner.clone(), t.clone());
    let returned = if unary {
        ue(p(t.clone()), inner, m(0, vec![t.clone()]))
    } else {
        m(0, vec![p(t.clone()), inner, second])
    };
    typed(args, returned, p(t))
}
fn observers(a: &Authority, src: &OpenJudgment, maps: &[Sub]) -> Result<Value, String> {
    let OpenJudgment::HasType { context, term, ty } = src else {
        unreachable!()
    };
    let pred = pi(ty.clone(), u(0));
    let carried = app(v(0), pen_m1_open::shift(term, 1, 0));
    let mut ext = context.clone();
    ext.0.extend([pred.clone(), carried.clone()]);
    let goal = upa::typed(&ext, v(0), app(v(1), pen_m1_open::shift(term, 2, 0)));
    a.check(&goal)?;
    let mut results = vec![];
    for f in maps {
        let g = lift(a, &lift(a, f, &pred)?, &carried)?;
        let claim = specialize(&g, &goal);
        let checked = a.check(&claim)?;
        results.push(checked);
    }
    for (i, j) in [(0, 1), (1, 0)] {
        let OpenJudgment::HasType { context, .. } = &results[i] else {
            unreachable!()
        };
        let OpenJudgment::HasType { term, ty, .. } = &results[j] else {
            unreachable!()
        };
        a.check(&OpenJudgment::TypeFormation {
            context: context.clone(),
            term: ty.clone(),
        })?;
        let err = a
            .check(&upa::typed(context, term.clone(), ty.clone()))
            .unwrap_err();
        assert_eq!(err, "TypeMismatch");
    }
    Ok(json!({"generic_evidence":goal,"both_linked":results,"both_crossed":"TypeMismatch"}))
}
fn choices(
    a: &Authority,
    three: &World,
    four: &World,
    selection: &Value,
    unary: bool,
) -> Result<Value, String> {
    let request = chosen(unary, m(3, vec![]));
    let header = DependentContext(vec![if unary { unary_ty() } else { pick_ty() }]);
    let out = gamma_z(a);
    let src = request.context(a)?;
    assert_eq!(src.0[0], header.0[0]);
    let use_ = four.execute(a, &request)?;
    assert_eq!(
        three.execute(a, &request).unwrap_err(),
        "unavailable public rules: [UnitElimination]"
    );
    let reified = request.reify_family(0)?;
    assert_eq!(
        four.execute(a, &reified).unwrap_err(),
        "unavailable public rules: [Functions]"
    );
    let close = map(a, &out, a.clause().context(), &[v(1), v(0), PT])?;
    let mut rows = vec![];
    let mut maps = vec![];
    let mut calls_at_point = vec![];
    let mut answers = vec![];
    for j in 0..2 {
        let images = &selection["rows"][j]["choice"]["images"];
        let answer: Term = serde_json::from_value(images[usize::from(unary)].clone())
            .map_err(|e| e.to_string())?;
        let mut f = map(a, &header, &DependentContext::default(), &[answer.clone()])?;
        for p in &src.0[1..] {
            f = lift(a, &f, p)?;
        }
        let direct = map(a, &src, &out, &[answer, v(2), v(1), v(0)])?;
        assert_eq!(f.digest(), direct.digest());
        let image = specialize(&f, &request.compile(a)?);
        let OpenJudgment::HasType { term, ty, .. } = a.check(&image)? else {
            unreachable!()
        };
        let z = m(2, vec![]);
        let [inner, outer] = calls(z.clone());
        let mut authenticated = Value::Null;
        let expression = if unary && j == 0 {
            let redex = ue(family_at(z.clone()), inner.clone(), C);
            let step = equation(telescope(), redex.clone(), inner, family_at(z.clone()));
            let proof = four.transport(a, &step, &step.transport()?)?;
            assert_eq!(proof["proof"]["kind"], "authenticated_unit_transport");
            authenticated =
                json!({"beta":step,"instance":proof["equation_proof"]["proof"]["instance"]});
            redex
        } else if j == 0 {
            inner
        } else {
            outer
        };
        let independent = typed(telescope(), expression, family_at(z));
        four.execute(a, &independent)?;
        assert_eq!(independent.compile(a)?, upa::typed(&out, term.clone(), ty));
        answers.push(term);
        let at = compose(a, &f, &close)?;
        let point = a.check(&specialize(&at, &request.compile(a)?))?;
        let expected = if unary { 1 } else { j };
        let program = typed(unit_beta().metas, calls(C)[expected].clone(), family_at(C));
        assert_eq!(point, a.check(&program.compile(a)?)?);
        calls_at_point.push(point);
        rows.push(
            json!({"map":show(&f),"fresh":image,"independent":independent,
                         "at_constructor":show(&at),"fresh_beta":authenticated}),
        );
        maps.push(f);
    }
    assert_eq!(calls_at_point[0] == calls_at_point[1], unary);
    let cross = mismatch(
        a,
        &out,
        answers[0].clone(),
        answers[1].clone(),
        app(v(2), v(0)),
    )?;
    let observer = observers(a, &request.compile(a)?, &maps)?;
    Ok(
        json!({"unary":unary,"header":header,"generic":request,"public":use_["public_support"],
        "stages":rows,"at_point":calls_at_point,"fresh_comparison":cross,"observer":observer}),
    )
}

fn earlier(a: &Authority, three: &World) -> Result<Value, String> {
    let mut bodies = vec![];
    for result in [m(1, vec![]), m(2, vec![])] {
        let premise = typed(
            vec![
                md(vec![], s(0)),
                md(vec![], m(0, vec![])),
                md(vec![], m(0, vec![])),
            ],
            result,
            m(0, vec![]),
        );
        kernel_check(&a.b, a.b.boundary(), &premise.compile(a)?)?;
        three.execute(a, &premise)?;
        bodies.push(premise);
    }
    for result in [C, m(0, vec![])] {
        let premise = typed(vec![md(vec![], UT)], result, UT);
        kernel_check(&a.b, a.b.boundary(), &premise.compile(a)?)?;
        three.execute(a, &premise)?;
        bodies.push(premise);
    }
    let open = equation(vec![md(vec![UT], UT)], m(0, vec![C]), C, UT);
    assert_eq!(three.execute(a, &open).unwrap_err(), "TypeMismatch");
    Ok(json!({"typed_bodies":bodies,"generic_K_at_point":open,"before_supply":"TypeMismatch"}))
}

// An extra verification policy of the driver. Keep CRP's existing
// grants, original certificate and stock kernel. Require the submitted
// schema to compile to the literal image under the supplied typed map.
fn guarded(
    a: &Authority,
    issuer: &World,
    old: &Value,
    consumer: &World,
    images: &[Term],
    target: &Schema,
) -> Result<Value, String> {
    let generic = named(Rule::Functions, "function_beta");
    if &issuer.execute(a, &generic)? != old {
        return Err("certificate mismatch".into());
    }
    consumer.guard(target)?;
    let f = map(a, &generic.context(a)?, &target.context(a)?, images)?;
    let j = specialize(&f, &generic.compile(a)?);
    if target.compile(a)? != j {
        return Err("not the submitted typed image".into());
    }
    let stock = a.check(&j)?;
    // Transport has two further binders. Lift through both and
    // compare normalized contexts as well as the target type.
    let gt = generic.transport()?;
    issuer.transport(a, &generic, &gt)?;
    let target_t = target.transport()?;
    consumer.guard(&target_t)?;
    let mut lifted = f;
    for ty in &gt.context(a)?.0[4..] {
        lifted = lift(a, &lifted, ty)?;
    }
    // The substitution API stores normalized contexts, including d's
    // type, so use the certified normalized source for this comparison.
    let original = a.check(&gt.compile(a)?)?;
    let transported = a.check(&specialize(&lifted, &original))?;
    assert_eq!(transported, a.check(&target_t.compile(a)?)?);
    Ok(
        json!({"support":target.support(),"stock":stock,"transport":transported,
         "evidence_map":show(&lifted)}),
    )
}
fn raw_beta(j: usize) -> Schema {
    let base = ue(family_at(local(0)), m(1, vec![]), local(0));
    let body = if j == 0 {
        base
    } else {
        ue(family_at(local(1)), base, local(0))
    };
    let k = l(UT, body);
    let x = m(2, vec![]);
    equation(
        telescope(),
        ap(l(UT, ap(k.clone(), local(0))), x.clone()),
        ap(k, x.clone()),
        ap(l(UT, family_at(local(0))), x),
    )
}

fn aliases(a: &Authority, five: &World, cert: &Value) -> Result<Value, String> {
    let mut issuer = World::empty();
    for r in [Rule::Universe, Rule::Functions] {
        issuer.publish(a, &certify(a, r, &Value::Null)?)?;
    }
    let mut omitted = World::reopen(a, &issuer.wire())?;
    for r in [Rule::UnitFormation, Rule::UnitIntroduction] {
        omitted.publish(a, &certify(a, r, &Value::Null)?)?;
    }
    let mut metas = unit_beta().metas;
    metas.push(md(vec![UT], family_at(local(0))));
    metas.push(md(vec![], UT));
    let x = m(3, vec![]);
    let opaque = equation(
        metas,
        ap(l(UT, m(2, vec![local(0)])), x.clone()),
        m(2, vec![x.clone()]),
        ap(l(UT, family_at(local(0))), x),
    );
    let old_alias = omitted.transport(a, &opaque, &opaque.transport()?)?;
    assert_eq!(old_alias, five.transport(a, &opaque, &opaque.transport()?)?);
    assert_eq!(old_alias["proof"]["kind"], "native_kernel");
    let gamma = gamma_z(a);
    let mut rows = vec![];
    for j in 0..2 {
        let raw = raw_beta(j);
        let k = pen_m1_open::shift(&lam(U, terms(a, true)[j].clone()), 1, 0);
        let images = [U, lam(U, app(v(3), v(0))), k.clone(), v(0)];
        let verified = guarded(a, &issuer, cert, five, &images, &raw)?;
        let f = map(a, &opaque.context(a)?, &gamma, &[v(2), v(1), k, v(0)])?;
        assert_eq!(specialize(&f, &opaque.compile(a)?), raw.compile(a)?);
        let public = five.execute(a, &raw).unwrap_err();
        assert_eq!(public, "outside registered Unit equation profile");
        let mut crossed = raw.clone();
        crossed.right = raw_beta(1 - j).right;
        let wrong = guarded(a, &issuer, cert, five, &images, &crossed).unwrap_err();
        assert_eq!(wrong, "not the submitted typed image");
        assert_eq!(a.check(&crossed.compile(a)?).unwrap_err(), "TypeMismatch");
        let missing = guarded(a, &issuer, cert, &omitted, &images, &raw).unwrap_err();
        assert_eq!(missing, "unavailable public rules: [UnitElimination]");
        let mut fake = cert.clone();
        fake["schema"] = json!(raw);
        let stale = guarded(a, &issuer, &fake, five, &images, &raw).unwrap_err();
        assert_eq!(stale, "certificate mismatch");
        rows.push(json!({"candidate":raw,"public":public,"alias_map":show(&f),
            "driver":verified,"crossed_rhs":wrong,"missing_grant":missing,"stale":stale}));
    }
    Ok(
        json!({"abstract_alias":opaque,"alias_proof":old_alias["proof"]["kind"],
        "alias_grants":omitted.grants,"cases":rows}),
    )
}

// A four-grant variant of the actual contextual Unit use. In addition
// to P,m,z, supply J:[U,U]U and D:[u:U]P(J(u,*)).
fn contextual(a: &Authority, w: &World) -> Result<Value, String> {
    let generic = named(Rule::UnitElimination, "unit_dependent_use");
    let registered = w.execute(a, &generic)?;
    let mut args = unit_beta().metas;
    let j = |z, t| m(2, vec![z, t]);
    args.push(md(vec![UT, UT], UT));
    args.push(md(vec![UT], family_at(j(local(0), C))));
    args.push(md(vec![], UT));
    let z = m(4, vec![]);
    let d = m(3, vec![z.clone()]);
    let call = |x| ue(family_at(j(z.clone(), local(0))), d.clone(), x);
    let use_ = typed(
        args.clone(),
        call(z.clone()),
        family_at(j(z.clone(), z.clone())),
    );
    let beta = equation(args, call(C), d.clone(), family_at(j(z.clone(), C)));
    w.execute(a, &use_)?;
    w.transport(a, &beta, &beta.transport()?)?;
    let shared = use_.context(a)?;
    let image = map(
        a,
        &generic.context(a)?,
        &shared,
        &[
            lam(U, app(v(5), app(app(v(3), v(1)), v(0)))),
            app(v(1), v(0)),
            v(0),
        ],
    )?;
    assert_eq!(
        a.check(&specialize(&image, &generic.compile(a)?))?,
        a.check(&use_.compile(a)?)?
    );
    let dst = gamma_z(a);
    let mut rows = vec![];
    for i in 0..2 {
        let op = lam(U, lam(U, v(i)));
        let payload = if i == 0 {
            lam(U, v(2))
        } else {
            pen_m1_open::shift(&lam(U, terms(a, true)[0].clone()), 1, 0)
        };
        let select = map(a, &shared, &dst, &[v(2), v(1), op, payload, v(0)])?;
        let composed = compose(a, &image, &select)?;
        let mapped = specialize(&composed, &generic.compile(a)?);
        let expected = upa::typed(&dst, terms(a, true)[i as usize].clone(), app(v(2), v(0)));
        assert_eq!(a.check(&mapped)?, expected);
        assert_eq!(a.check(&specialize(&select, &use_.compile(a)?))?, expected);
        let x = m(2, vec![]);
        let independent = typed(
            telescope(),
            calls(x.clone())[i as usize].clone(),
            family_at(x),
        );
        assert_eq!(w.execute(a, &independent)?["backend"], json!(expected));
        rows.push(
            json!({"select":show(&select),"composite":show(&composed),"normalized":expected}),
        );
    }
    Ok(
        json!({"registered":registered["schema"],"use":use_,"conditional_beta":beta,
        "use_map":show(&image),"cases":rows}),
    )
}

// Stronger stock control. The two original projection terms also
// select whole sections. This uses the backend Pi type directly.
fn section_choice(a: &Authority, selection: &Value) -> Result<Value, String> {
    let c = a.clause().context();
    let ty = a.b.use_port_motive();
    let sections = [
        a.clause().substitution().filler().clone(),
        lam(U, terms(a, false)[1].clone()),
    ];
    let mut rows = vec![];
    for i in 0..2 {
        let selector: Term =
            serde_json::from_value(selection["rows"][i]["choice"]["images"][0].clone())
                .map_err(|e| e.to_string())?;
        let result = app(
            app(app(selector, ty.clone()), sections[0].clone()),
            sections[1].clone(),
        );
        let yes = a.check(&eq(c, result.clone(), sections[i].clone(), ty.clone()))?;
        let no = mismatch(a, c, result.clone(), sections[1 - i].clone(), ty.clone())?;
        let z = gamma_z(a);
        let applied = app(pen_m1_open::shift(&result, 1, 0), v(0));
        a.check(&eq(
            &z,
            applied.clone(),
            terms(a, false)[i].clone(),
            app(v(2), v(0)),
        ))?;
        rows.push(json!({"selected":yes,"other":no,"at_z":applied}));
    }
    Ok(json!(rows))
}

// Swap the order of dependent elimination and the additional constant
// elimination. A fresh observation is made in the exact same P,m,z.
// Keep the two presentations separate even though they agree at constant P.
fn order(a: &Authority, w: &World, prior: &Value, wrapped: bool) -> Result<Value, String> {
    let g = a.clause().context();
    let ctx = gamma_z(a);
    let t = app(v(2), v(0));
    let motive = |i| {
        if wrapped {
            lam(U, app(v(i + 1), v(0)))
        } else {
            v(i)
        }
    };
    let [_, b] = terms(a, wrapped);
    let before = a.apply(lam(U, app(v(3), PT)), v(1), v(0));
    let c = a.apply(motive(2), before.clone(), v(0));
    let fresh = mismatch(a, &ctx, b.clone(), c.clone(), t.clone())?;
    let sections = mismatch(
        a,
        g,
        lam(U, b.clone()),
        lam(U, c.clone()),
        a.b.use_port_motive(),
    )?;

    // A free reply slot, supplied solely for observing the two terms.
    let mut slot = ctx.clone();
    slot.0.push(t.clone());
    let read = upa::typed(&slot, v(0), app(v(3), v(1)));
    let mut cases = vec![];
    for r in [&b, &c] {
        let f = map(a, &slot, &ctx, &[v(2), v(1), v(0), r.clone()])?;
        assert_eq!(
            specialize(&f, &read),
            upa::typed(&ctx, r.clone(), t.clone())
        );
        cases.push(f);
    }
    let observed = observers(a, &read, &cases)?;
    let close = map(a, &ctx, g, &[v(1), v(0), PT])?;
    let mid = subst(&close, &before);
    let start = subst(&close, &c);
    let base = lam(U, app(v(2), PT));
    let target = app(motive(1), PT);
    let outer = eq(g, start.clone(), mid.clone(), target.clone());
    let inner = eq(g, mid.clone(), v(0), app(base.clone(), PT));
    let full = eq(g, start.clone(), v(0), target);
    let package = upa::Package::reconstruct(a, &w.unit())?;
    let args = [motive(1), mid.clone()];
    let top = package.instantiate(g, &args, &outer)?;
    let bottom = package.instantiate(g, &[base, v(0)], &inner)?;
    let top_tr = top.transport(a, &top.transport_goal())?;
    let bottom_tr = bottom.transport(a, &bottom.transport_goal())?;
    let denied = deny("one_step_c_to_method", package.instantiate(g, &args, &full));
    assert_eq!(
        denied["reason"],
        "equation is not the authenticated beta instance"
    );
    for j in [&inner, &outer, &full] {
        assert_eq!(a.check(j).unwrap_err(), "TypeMismatch");
    }
    let bridge = a.check(&eq(g, top.ty().clone(), bottom.ty().clone(), u(0)))?;
    let side = |tr: &Value, key: &str| -> Result<OpenJudgment, String> {
        a.check(&OpenJudgment::TypeFormation {
            context: serde_json::from_value(tr["predicate_context"].clone())
                .map_err(|e| e.to_string())?,
            term: serde_json::from_value(tr[key].clone()).map_err(|e| e.to_string())?,
        })
    };
    let handoff = side(&top_tr, "predicate_right")?;
    assert_eq!(handoff, side(&bottom_tr, "predicate_left")?);
    // Same endpoint, different initial and intermediate expressions.
    let old_mid = subst(&close, &terms(a, wrapped)[0]);
    let old_start = subst(&close, &b);
    assert_eq!(prior["outer"]["conclusion"]["left"], json!(old_start));
    assert_eq!(prior["inner"]["conclusion"]["left"], json!(old_mid));
    assert_eq!(prior["inner"]["conclusion"]["right"], json!(v(0)));
    let at_start = mismatch(a, g, old_start.clone(), start.clone(), app(v(1), PT))?;
    let at_mid = mismatch(a, g, old_mid.clone(), mid.clone(), app(v(1), PT))?;

    let mut public = Value::Null;
    if wrapped {
        let before_expr = |x| ue(family_at(C), m(1, vec![]), x);
        let c_expr = |x: Expr| ue(family_at(local(0)), before_expr(x.clone()), x);
        let z = m(2, vec![]);
        let request = typed(telescope(), c_expr(z.clone()), family_at(z));
        w.execute(a, &request)?;
        assert_eq!(request.compile(a)?, upa::typed(&ctx, c.clone(), t));
        let out = equation(unit_beta().metas, c_expr(C), before_expr(C), family_at(C));
        let inn = equation(
            unit_beta().metas,
            before_expr(C),
            m(1, vec![]),
            family_at(C),
        );
        for (q, tr) in [(&out, &top_tr), (&inn, &bottom_tr)] {
            let replay = w.transport(a, q, &q.transport()?)?;
            assert_eq!(replay["proof"]["upa_transport"], *tr);
        }
        let mut direct = out.clone();
        direct.right = inn.right.clone();
        assert_eq!(w.execute(a, &direct).unwrap_err(), "TypeMismatch");
        assert_eq!(
            w.transport(a, &direct, &direct.transport()?).unwrap_err(),
            "TypeMismatch"
        );
        public = json!({"typed":request,"outer":out,"inner":inn,"one_step":"TypeMismatch"});
    }

    let mut constant = vec![];
    for (dst, ty) in [
        (DependentContext(vec![U, U]), U),
        (DependentContext(vec![u(0), v(0), U]), v(2)),
    ] {
        let p = lam(U, pen_m1_open::shift(&ty, 1, 0));
        let f = map(a, &ctx, &dst, &[p.clone(), v(1), v(0)])?;
        let left = subst(&f, &b);
        let right = subst(&f, &c);
        assert_ne!(left, right);
        let common = a.apply(p.clone(), a.apply(p, v(1), v(0)), v(0));
        let reduced = a.check(&eq(&dst, left, right, ty.clone()))?;
        assert_eq!(reduced, eq(&dst, common.clone(), common, ty.clone()));
        // Reindex each linked observation including the two final binders.
        // Compare the cross-claims again, retaining the same evidence variable.
        let mut linked = vec![];
        for item in observed["both_linked"].as_array().unwrap() {
            let j: OpenJudgment =
                serde_json::from_value(item.clone()).map_err(|e| e.to_string())?;
            let OpenJudgment::HasType { context, .. } = &j else {
                unreachable!()
            };
            let h = lift(a, &lift(a, &f, &context.0[3])?, &context.0[4])?;
            linked.push(specialize(&h, &j));
        }
        let target = a.check(&linked[0])?;
        assert_eq!(target, a.check(&linked[1])?);
        for (i, j) in [(0, 1), (1, 0)] {
            let OpenJudgment::HasType { context, .. } = &linked[i] else {
                unreachable!()
            };
            let OpenJudgment::HasType { term, ty, .. } = &linked[j] else {
                unreachable!()
            };
            assert_eq!(
                a.check(&upa::typed(context, term.clone(), ty.clone()))?,
                target
            );
        }
        let mut prefix = dst.clone();
        assert_eq!(prefix.0.pop(), Some(U));
        // Removing z and binding the motive argument cancel at this depth.
        let fp = map(a, g, &prefix, &[lam(U, ty), v(0)])?;
        assert_eq!(lift(a, &fp, &U)?.digest(), f.digest());
        let reouter = reissue(a, &package, &fp, [&prior["outer"], top.receipt()])?;
        let reinner = reissue(a, &package, &fp, [&prior["inner"], bottom.receipt()])?;
        assert_eq!(
            reouter["common_reissue"]["right"],
            reinner["common_reissue"]["left"]
        );
        constant.push(json!({"map":show(&f),"same_normal_form":reduced,
            "raw_terms_differ":true,"both_crossed":target,"prefix":show(&fp),
            "outer":reouter,"inner":reinner}));
    }
    Ok(
        json!({"wrapped":wrapped,"fresh":fresh,"sections":sections,"observer":observed,
        "at_constructor":{"starts":at_start,"intermediates":at_mid,"outer":top_tr,
        "inner":bottom_tr,"bridge":bridge,"handoff":handoff,"direct":denied},
        "CRP":public,"constant":constant}),
    )
}

// Applying f to the old conclusion can introduce beta redexes. The
// checked composite normalizes its images before instantiating the clause.
fn reissue(
    a: &Authority,
    package: &upa::Package,
    f: &Sub,
    pair: [&Value; 2],
) -> Result<Value, String> {
    let dst = f.target_context();
    let mut rows = vec![];
    let mut clean = vec![];
    for receipt in pair {
        let images: [Term; 2] =
            serde_json::from_value(receipt["images"].clone()).map_err(|e| e.to_string())?;
        let conclusion: OpenJudgment =
            serde_json::from_value(receipt["conclusion"].clone()).map_err(|e| e.to_string())?;
        let old = map(a, a.clause().context(), f.source_context(), &images)?;
        assert_eq!(specialize(&old, &a.beta()), conclusion);
        let raw = images.map(|term| subst(f, &term));
        let claim = specialize(f, &conclusion);
        let step = compose(a, &old, f)?;
        assert_eq!(
            step.digest(),
            map(a, a.clause().context(), dst, &raw)?.digest()
        );
        let exact = specialize(&step, &a.beta());
        let attempt = package.instantiate(dst, &raw, &claim);
        if claim == exact {
            assert_eq!(raw, step.images());
            attempt?;
        } else {
            assert_ne!(raw, step.images());
            assert_eq!(
                attempt.err().as_deref(),
                Some("equation is not the authenticated beta instance")
            );
        }
        let issued = package.instantiate(dst, &raw, &exact)?;
        let normalized = package.instantiate(dst, step.images(), &exact)?;
        let mut rebuilt = issued.receipt().clone();
        assert_eq!(rebuilt["images"], json!(raw));
        rebuilt["images"] = json!(step.images());
        assert_eq!(rebuilt, *normalized.receipt());
        rows.push(json!({"direct_claim_accepted":claim==exact,"supplied_images":raw}));
        clean.push(normalized);
    }
    assert_ne!(rows[0]["supplied_images"], rows[1]["supplied_images"]);
    assert_eq!(clean[0].receipt(), clean[1].receipt());
    let common = clean[0].receipt();
    Ok(
        json!({"unreduced":rows,"same_digest":common["substitution_digest"],
        "common_reissue":common["conclusion"]}),
    )
}

fn check() -> Result<(), String> {
    let selected = load(Path::new("selection.json"))?;
    let a = Authority::load()?;
    let registration = registration(&a)?;
    assert_eq!(registration["B3"], selected["B3"]);
    let [three, four, five] = worlds(&a)?;
    let bare = chain(&a, &four, false)?;
    let wrapped = chain(&a, &four, true)?;
    let function = functions(&a, &five)?;
    let linkage = aliases(&a, &five, &function["generic"])?;
    let inputs = earlier(&a, &three)?;
    let binary = choices(&a, &three, &four, &selected, false)?;
    let unary = choices(&a, &three, &four, &selected, true)?;
    let four_alias = contextual(&a, &four)?;
    let whole = section_choice(&a, &selected)?;
    let order = [
        order(&a, &four, &bare, false)?,
        order(&a, &four, &wrapped, true)?,
    ];
    println!(
        "One GF2 candidate. Both computation orders checked. Constant families give identical replies."
    );
    write(
        Path::new("branches.json"),
        &json!({"registration":registration,"bare":bare,"wrapped":wrapped,"function":function,
            "inputs":inputs,"binary":binary,"unary":unary,"linkage":linkage,
            "four_alias":four_alias,"whole":whole,"order":order}),
    )
}
