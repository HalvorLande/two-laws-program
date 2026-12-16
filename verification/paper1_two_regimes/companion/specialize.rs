//! Specialization controls in the pinned contextual checker.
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

// The last two entries are D : T -> Type and d : D(left).
// For authenticated Unit beta, compare *types* here. Its term-level
// consequence must come from the actual UPA/CRP transport.
fn evidence(a: &Authority, j: &OpenJudgment) -> Result<OpenJudgment, String> {
    let OpenJudgment::DefinitionallyEqual {
        context,
        left,
        right,
        ty,
    } = j
    else {
        unreachable!()
    };
    let mut ctx = context.clone();
    ctx.0.extend([
        pi(ty.clone(), u(0)),
        app(v(0), pen_m1_open::shift(left, 1, 0)),
    ]);
    let result = app(v(1), pen_m1_open::shift(right, 2, 0));
    a.check(&OpenJudgment::TypeFormation {
        context: ctx,
        term: result,
    })
}
fn lift_two(a: &Authority, f: &Sub, ext: &DependentContext) -> Result<Sub, String> {
    let k = f.source_context().0.len();
    assert_eq!(ext.0.len(), k + 2);
    assert_eq!(&ext.0[..k], f.source_context().0.as_slice());
    lift(a, &lift(a, f, &ext.0[k])?, &ext.0[k + 1])
}
fn observation(
    a: &Authority,
    j: &OpenJudgment,
    f: &Sub,
    g: &Sub,
    stock: bool,
) -> Result<Value, String> {
    let fg = compose(a, f, g)?;
    let source = evidence(a, j)?;
    let OpenJudgment::TypeFormation { context, .. } = &source else {
        unreachable!()
    };
    let first = lift_two(a, f, context)?;
    let second = lift_two(a, g, first.target_context())?;
    let both = compose(a, &first, &second)?;
    let straight = lift_two(a, &fg, context)?;
    assert_eq!(straight.digest(), both.digest());
    assert_eq!(straight.images(), both.images());
    let old = apply(&first, &source);
    let stage = a.check(&old)?;
    assert_eq!(stage, evidence(a, &apply(f, j))?);
    let seq = apply(&second, &stage);
    let direct = apply(&straight, &source);
    let target = a.check(&direct)?;
    assert_eq!(target, a.check(&seq)?);
    assert_eq!(target, evidence(a, &apply(&fg, j))?);
    assert_eq!(target, evidence(a, &apply(g, &apply(f, j)))?);
    for ty in [&source, &stage, &target] {
        let OpenJudgment::TypeFormation { context, term } = ty else {
            unreachable!()
        };
        let use_d = upa::typed(context, v(0), term.clone());
        if stock {
            a.check(&use_d)?;
        } else {
            assert_eq!(a.check(&use_d).unwrap_err(), "TypeMismatch");
        }
    }
    Ok(
        json!({"lifted_digest":straight.digest(),"target_type":target,
       "raw_targets_equal":seq==direct,"stock_uses_d":stock}),
    )
}

fn publish(a: &Authority, w: &mut World, rule: Rule) -> Result<(), String> {
    assert!(w.next().contains(&rule));
    let p = certify(a, rule, &a.packet()?)?;
    assert_eq!(w.publish(a, &p)?, 1);
    Ok(())
}
fn world(a: &Authority, rules: &[Rule]) -> Result<World, String> {
    let mut w = World::empty();
    for &r in rules {
        publish(a, &mut w, r)?;
    }
    Ok(w)
}
fn packet(a: &Authority, w: &World, s: &Schema) -> Result<Value, String> {
    let e = w.execute(a, s)?;
    let tr = w.transport(a, s, &s.transport()?)?;
    assert_eq!(tr["equation_proof"], e);
    Ok(tr)
}
fn denial(a: &Authority, w: &World, s: &Schema, error: &str) -> Result<(), String> {
    assert_eq!(w.execute(a, s).unwrap_err(), error);
    assert_eq!(w.transport(a, s, &s.transport()?).unwrap_err(), error);
    Ok(())
}
fn registered(r: Rule, key: &str) -> Schema {
    schemas(r)
        .into_iter()
        .find(|(name, _)| *name == key)
        .unwrap()
        .1
}

// b applies the extra constant step last. c applies it first.
// Both requests use the CRP wrapper around the dependent family.
fn steps(reverse: bool) -> [Schema; 2] {
    let dep = m(0, vec![local(0)]);
    let constant = m(0, vec![C]);
    let (p, q) = if reverse {
        (constant, dep)
    } else {
        (dep, constant)
    };
    let method = m(1, vec![]);
    let inner = ue(p, method.clone(), C);
    let outer = ue(q, inner.clone(), C);
    let step = |x, y| equation(unit_beta().metas, x, y, m(0, vec![C]));
    [step(outer, inner.clone()), step(inner, method)]
}
fn issue(a: &Authority) -> Result<(), String> {
    use Rule::*;
    let u = world(
        a,
        &[Universe, UnitFormation, UnitIntroduction, UnitElimination],
    )?;
    let f = world(a, &[Universe, Functions])?;
    let unit = registered(UnitElimination, "unit_beta");
    let fun = registered(Functions, "function_beta");
    assert_eq!(unit, unit_beta());
    assert_eq!(fun, function_beta());
    let mut chains = vec![];
    for flip in [false, true] {
        let [top, bottom] = steps(flip);
        chains.push(json!([packet(a, &u, &top)?, packet(a, &u, &bottom)?]));
    }
    write(
        Path::new("issue.json"),
        &json!({"unit":u.wire(),"functions":f.wire(),
        "unit_beta":packet(a,&u,&unit)?,"function_beta":packet(a,&f,&fun)?,
        "chains":chains}),
    )
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    match std::env::args().nth(1).as_deref() {
        Some("issue") => issue(&a),
        Some("replay") => replay(&a),
        _ => Err("expected issue or replay".into()),
    }
}

fn same_backend(a: &Authority, u: &World, five: &World, q: &Schema) -> Result<Value, String> {
    let reflected = q.reify_family(0)?;
    assert_ne!(q.support(), reflected.support());
    assert_eq!(q.compile(a)?, reflected.compile(a)?);
    assert_eq!(
        q.transport()?.compile(a)?,
        reflected.transport()?.compile(a)?
    );
    let good = packet(a, u, q)?;
    let missing = "unavailable public rules: [Functions]";
    denial(a, u, &reflected, missing)?;
    let later = packet(a, five, &reflected)?;
    assert_eq!(later["proof"], good["proof"]);
    assert_eq!(
        later["equation_proof"]["proof"],
        good["equation_proof"]["proof"]
    );
    Ok(
        json!({"allowed":q.support(),"reflected":reflected.support(),
        "same_equation_and_transport":true,"four":missing,"five_same_proofs":true}),
    )
}
fn chain(a: &Authority, u: &World, five: &World, old: &Value, flip: bool) -> Result<Value, String> {
    let pkg = upa::Package::reconstruct(a, &u.unit())?;
    let src = a.clause().context();
    let dst = DependentContext(vec![U]);
    let last = map(a, src, &dst, &[lam(U, U), v(0)])?;
    let m0 = m(0, vec![]);
    let mid = ue(UT, m0.clone(), C);
    let top = ue(UT, mid.clone(), C);
    let step = |x, y| equation(vec![md(vec![], UT)], x, y, UT);
    let targets = [step(top.clone(), mid.clone()), step(mid, m0.clone())];
    let forged = step(top, m0);
    denial(a, u, &forged, "TypeMismatch")?;
    let mut rows = vec![];
    let mut links = vec![];
    for (i, q) in steps(flip).iter().enumerate() {
        let original_packet = packet(a, u, q)?;
        assert_eq!(original_packet, old[i]);
        let guard = same_backend(a, u, five, q)?;
        let receipt = &original_packet["equation_proof"]["proof"]["instance"];
        let images: [Term; 2] =
            serde_json::from_value(receipt["images"].clone()).map_err(|e| e.to_string())?;
        let first = map(a, src, src, &images)?;
        let old_claim = apply(&first, &a.beta());
        assert_eq!(json!(old_claim), receipt["conclusion"]);
        let upa = pkg.instantiate(src, &images, &old_claim)?;
        assert_eq!(
            upa.transport(a, &upa.transport_goal())?,
            original_packet["proof"]["upa_transport"]
        );
        let both = compose(a, &first, &last)?;
        let raw = images.map(|t| subst(&last, &t));
        assert_eq!(both.digest(), map(a, src, &dst, &raw)?.digest());
        let sequential = apply(&last, &old_claim);
        let direct = apply(&both, &a.beta());
        assert_ne!(direct, sequential);
        let rejected = deny("raw_reindex", pkg.instantiate(&dst, &raw, &sequential));
        assert_eq!(
            rejected["reason"],
            "equation is not the authenticated beta instance"
        );
        let fresh = pkg.instantiate(&dst, both.images(), &direct)?;
        let supplied = pkg.instantiate(&dst, &raw, &direct)?;
        let mut amended = supplied.receipt().clone();
        assert_ne!(amended, *fresh.receipt());
        amended["images"] = json!(both.images());
        assert_eq!(amended, *fresh.receipt());
        let t = fresh.transport(a, &fresh.transport_goal())?;
        let contextual = packet(a, u, &targets[i])?;
        assert_eq!(contextual["proof"]["upa_transport"], t);
        let obs = observation(a, &a.beta(), &first, &last, false)?;
        assert_eq!(
            obs["target_type"],
            contextual["proof"]["normalized_public_target"]
        );
        // A substituted old transport is a well-formed type. The exact
        // authenticated instance requires the newly computed goal.
        let carried = apply(&last, &upa.transport_goal());
        assert_ne!(carried, fresh.transport_goal());
        let error = fresh.transport(a, &carried).unwrap_err();
        assert_eq!(error, "transport is not the checked instance consequence");
        let OpenJudgment::HasType { context, ty, .. } = carried else {
            unreachable!()
        };
        let formed = a.check(&OpenJudgment::TypeFormation { context, term: ty })?;
        assert_eq!(
            formed,
            a.check(&OpenJudgment::TypeFormation {
                context: dst.clone(),
                term: fresh.transported_type(fresh.right())
            })?
        );
        for j in [&sequential, &direct] {
            assert_eq!(a.check(j).unwrap_err(), "TypeMismatch");
        }
        rows.push(
            json!({"source":show(&first),"support_test":guard,"sequential":sequential,
           "raw_claim":rejected,"raw_transport":error,"images":raw,"lifted":obs}),
        );
        links.push(json!({"composite":show(&both),"equation":direct,"transport":t}));
    }
    let mut bridges = vec![];
    for (first, second) in [
        (
            &old[0]["proof"]["upa_transport"],
            &old[1]["proof"]["upa_transport"],
        ),
        (&links[0]["transport"], &links[1]["transport"]),
    ] {
        let form = |s: &Value, k: &str| -> Result<OpenJudgment, String> {
            a.check(&OpenJudgment::TypeFormation {
                context: serde_json::from_value(s["predicate_context"].clone())
                    .map_err(|e| e.to_string())?,
                term: serde_json::from_value(s[k].clone()).map_err(|e| e.to_string())?,
            })
        };
        let bridge = form(first, "predicate_right")?;
        assert_eq!(bridge, form(second, "predicate_left")?);
        bridges.push(bridge);
    }
    assert_eq!(links[0]["equation"]["right"], links[1]["equation"]["left"]);
    assert_eq!(links[1]["equation"]["right"], json!(v(0)));
    Ok(
        json!({"flip":flip,"last":show(&last),"stages":rows,"handoffs":bridges,
        "final":links,"direct_to_m":"TypeMismatch"}),
    )
}

// All four candidates are legal expressions at the backend. The last
// two use operations eliminated during normalization of the first map.
fn input(kind: usize, x: Expr) -> Expr {
    match kind {
        0 => x,
        1 => ue(UT, C, x),
        2 => ap(l(UT, local(1)), ue(UT, C, x)),
        3 => Expr::First {
            pair: Box::new(Expr::Pair {
                sigma: Box::new(sig(UT, UT)),
                first: Box::new(x),
                second: Box::new(C),
            }),
        },
        _ => unreachable!(),
    }
}
fn beta_at(metas: Vec<MetaDecl>, k: Expr, x: Expr) -> Schema {
    equation(
        metas,
        ap(l(UT, ap(k.clone(), local(0))), x.clone()),
        ap(k, x.clone()),
        ap(l(UT, UT), x),
    )
}
fn functions(a: &Authority, f: &World, all: &World) -> Result<Value, String> {
    let generic = function_beta();
    let source = generic.compile(a)?;
    let metas = vec![md(vec![UT], UT), md(vec![], UT)];
    let dst = DependentContext(vec![U]);
    let final_q = beta_at(vec![md(vec![], UT)], l(UT, C), m(0, vec![]));
    let issued = packet(a, f, &final_q)?;
    let final_stock = a.check(&final_q.compile(a)?)?;
    let final_d = a.check(&final_q.transport()?.compile(a)?)?;
    let mut rows = vec![];
    let mut initial = vec![];
    let mut kept = vec![];
    let mut collapsed = vec![];
    let mut with_sums = World::reopen(a, &f.wire())?;
    publish(a, &mut with_sums, Rule::Sums)?;
    for i in 0..4 {
        let k = l(UT, m(0, vec![input(i, local(0))]));
        let s = beta_at(metas.clone(), k.clone(), m(1, vec![]));
        let ctx = s.context(a)?;
        let raw = [U, lam(U, U), k.compile(a, &metas, 0)?, v(0)];
        let first = map(a, &generic.context(a)?, &ctx, &raw)?;
        let q = s.compile(a)?;
        let normalized = a.check(&q)?;
        let checked_d = a.check(&s.transport()?.compile(a)?)?;
        let actual = apply(&first, &source);
        assert_eq!(normalized, a.check(&actual)?);
        assert_eq!(q == actual, i < 2);
        let (early, later) = match i {
            0 => {
                let receipt = packet(a, f, &s)?;
                assert_eq!(receipt, packet(a, all, &s)?);
                ("accepted", "accepted")
            }
            1 | 2 => {
                let msg = "unavailable public rules: [UnitElimination]";
                denial(a, f, &s, msg)?;
                let gate = "outside registered Unit equation profile";
                all.guard(&s)?;
                denial(a, all, &s, gate)?;
                (msg, gate)
            }
            3 => {
                let msg = "unavailable public rules: [Sums]";
                denial(a, f, &s, msg)?;
                packet(a, &with_sums, &s)?;
                packet(a, all, &s)?;
                (msg, "accepted")
            }
            _ => unreachable!(),
        };
        let mut tests = vec![];
        for discard in [false, true] {
            let last = map(
                a,
                &ctx,
                &dst,
                &[lam(U, if discard { PT } else { v(0) }), v(0)],
            )?;
            let both = compose(a, &first, &last)?;
            let sequential = apply(&last, &actual);
            let direct = apply(&both, &source);
            // Public syntax after substituting for L literally, before
            // contracting the resulting redex in the function body.
            let lambda = l(UT, if discard { C } else { local(0) });
            let literal_k = l(UT, ap(lambda, input(i, local(0))));
            let literal = beta_at(vec![md(vec![], UT)], literal_k, m(0, vec![]));
            assert_eq!(literal.compile(a)?, apply(&last, &q));
            if i == 0 {
                packet(a, f, &literal)?;
            } else {
                denial(a, f, &literal, early)?;
            }
            if i == 1 || i == 2 {
                denial(a, all, &literal, later)?;
            } else {
                packet(a, all, &literal)?;
            }
            let stock = a.check(&direct)?;
            assert_eq!(a.check(&sequential)?, stock);
            assert_eq!(stock, a.check(&apply(&last, &q))?);
            assert_ne!(direct, sequential);
            let lifted = observation(a, &source, &first, &last, true)?;
            let OpenJudgment::HasType { context, .. } = &checked_d else {
                unreachable!()
            };
            let final_link = lift_two(a, &last, context)?;
            let lifted_term = a.check(&apply(&final_link, &checked_d))?;
            let OpenJudgment::HasType { context, ty, .. } = &lifted_term else {
                unreachable!()
            };
            assert_eq!(
                lifted["target_type"],
                json!(OpenJudgment::TypeFormation {
                    context: context.clone(),
                    term: ty.clone()
                })
            );
            if discard {
                assert_eq!(direct, final_q.compile(a)?);
                assert_ne!(literal.compile(a)?, direct);
                assert_eq!(a.check(&literal.transport()?.compile(a)?)?, final_d);
                assert_eq!(stock, final_stock);
                assert_eq!(lifted_term, final_d);
                let replay = packet(a, f, &final_q)?;
                assert_eq!(replay, issued);
                collapsed.push((
                    both.digest().clone(),
                    lifted["lifted_digest"].clone(),
                    lifted_term.clone(),
                    direct.clone(),
                ));
            } else {
                kept.push((both.digest().clone(), stock.clone(), lifted_term.clone()));
            }
            tests.push(
                json!({"discard":discard,"last":show(&last),"both":show(&both),
                "lifted":lifted,"sequential":sequential,"direct":direct,"stock":stock,
                "literal":literal,"literal_public":early,"literal_all":later}),
            );
        }
        initial.push((first.digest().clone(), normalized, checked_d));
        rows.push(json!({"input":s,"support":s.support(),"first":show(&first),
            "raw_image_exact":q==actual,"public":early,"complete_public":later,"cases":tests}));
    }
    for i in 1..4 {
        assert_eq!(initial[0].0 == initial[i].0, i != 1);
        assert_eq!(initial[0].1 == initial[i].1, i != 1);
        assert_eq!(initial[0].2 == initial[i].2, i != 1);
        assert_eq!(kept[0].0 == kept[i].0, i != 1);
        assert_eq!(kept[0].1 == kept[i].1, i != 1);
        assert_eq!(kept[0].2 == kept[i].2, i != 1);
        assert_eq!(collapsed[0], collapsed[i]);
    }
    let OpenJudgment::DefinitionallyEqual {
        context, left, ty, ..
    } = kept[0].1.clone()
    else {
        unreachable!()
    };
    let OpenJudgment::DefinitionallyEqual { right, .. } = kept[1].1.clone() else {
        unreachable!()
    };
    assert_eq!(
        a.check(&eq(&context, left, right, ty)).unwrap_err(),
        "TypeMismatch"
    );
    let OpenJudgment::HasType { context, .. } = kept[0].2.clone() else {
        unreachable!()
    };
    let OpenJudgment::HasType { term, ty, .. } = kept[1].2.clone() else {
        unreachable!()
    };
    assert_eq!(
        a.check(&upa::typed(&context, term, ty)).unwrap_err(),
        "TypeMismatch"
    );
    Ok(json!({"rows":rows,"identity_cross":"TypeMismatch","same_endpoint_packet":issued}))
}

// CRP inserts a lambda in a Unit eliminator. Direct UPA also admits
// the neutral P. Keep the old wrapped cases first in their prior order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Motive {
    Wrapped,
    Constant,
    Bare,
}
impl Motive {
    fn term(self) -> Term {
        match self {
            Self::Wrapped => lam(U, app(v(2), v(0))),
            Self::Constant => lam(U, app(v(2), PT)),
            Self::Bare => v(1),
        }
    }
    fn contextual(self) -> Expr {
        m(0, vec![if self == Self::Constant { C } else { local(0) }])
    }
}
fn outer(a: &Authority, w: &World) -> Result<(Value, Value), String> {
    use Motive::*;
    let pkg = upa::Package::reconstruct(a, &w.unit())?;
    let src = a.clause().context();
    let dst = DependentContext(vec![u(0), v(0)]);
    let constant = lam(U, v(2));
    let redex = a.apply(constant.clone(), v(0), PT);
    let finish = |f: &Sub| -> Result<Value, String> {
        let claim = apply(f, &a.beta());
        let step = pkg.instantiate(f.target_context(), f.images(), &claim)?;
        let tr = step.transport(a, &step.transport_goal())?;
        assert_eq!(tr["beta_instance"], *step.receipt());
        Ok(tr)
    };
    let tail = finish(&map(a, src, &dst, &[constant.clone(), v(0)])?)?;
    assert_eq!(tail["beta_instance"]["conclusion"]["left"], json!(redex));
    assert_eq!(tail["beta_instance"]["conclusion"]["right"], json!(v(0)));
    let mut starts = vec![];
    let mut old = vec![];
    let mut common = vec![];
    let mut comparisons = 0;
    let mut wrapped_comparisons = 0;
    let mut results = vec![];
    let mut literal_counts = [0, 0];
    for (outer_q, inner_q) in [
        (Wrapped, Wrapped),
        (Wrapped, Constant),
        (Constant, Wrapped),
        (Constant, Constant),
        (Bare, Wrapped),
        (Bare, Constant),
        (Wrapped, Bare),
        (Constant, Bare),
        (Bare, Bare),
    ] {
        let inner = map(a, src, src, &[inner_q.term(), v(0)])?;
        let outer = map(
            a,
            src,
            src,
            &[outer_q.term(), subst(&inner, a.clause().left())],
        )?;
        assert_eq!(inner.images()[0], inner_q.term());
        assert_eq!(outer.images()[0], outer_q.term());
        let method = m(1, vec![]);
        let x = ue(inner_q.contextual(), method.clone(), C);
        let y = ue(outer_q.contextual(), x.clone(), C);
        let step = |left, right| equation(unit_beta().metas, left, right, m(0, vec![C]));
        let public = [step(y, x.clone()), step(x, method)];
        let exact = [inner_q != Bare && outer_q != Bare, inner_q != Bare];
        let literal = [inner_q == Bare && outer_q == Bare, inner_q == Bare];
        let start = subst(&outer, a.clause().left());
        let opaque = upa::typed(src, start.clone(), app(v(1), PT));
        assert_eq!(a.check(&opaque)?, opaque);
        for prev in &starts {
            let cmp = eq(src, start.clone(), Term::clone(prev), app(v(1), PT));
            assert_eq!(a.check(&cmp).unwrap_err(), "TypeMismatch");
            comparisons += 1;
        }
        starts.push(start);
        if exact[0] {
            wrapped_comparisons = comparisons;
        }
        let mut row = vec![];
        for (which, method) in [v(0), redex.clone()].into_iter().enumerate() {
            let assign = map(a, src, &dst, &[constant.clone(), method.clone()])?;
            let first = compose(a, &outer, &assign)?;
            let second = compose(a, &inner, &assign)?;
            assert_eq!(subst(&second, a.clause().right()), method);
            assert_eq!(
                subst(&first, a.clause().right()),
                subst(&second, a.clause().left())
            );
            let pair = [finish(&first)?, finish(&second)?];
            for (i, f) in [&outer, &inner].into_iter().enumerate() {
                let raw = apply(&assign, &apply(f, &a.beta()));
                let images = f
                    .images()
                    .iter()
                    .map(|t| subst(&assign, t))
                    .collect::<Vec<_>>();
                let tried = pkg.instantiate(&dst, &images, &raw);
                if literal[i] {
                    let issued = tried?;
                    assert_eq!(issued.transport(a, &issued.transport_goal())?, pair[i]);
                    if which == 0 {
                        literal_counts[i] += 1;
                    }
                } else {
                    assert_eq!(
                        tried.err().as_deref(),
                        Some("equation is not the authenticated beta instance")
                    );
                }
                if which == 0 {
                    let orig = finish(f)?;
                    let crp = packet(a, w, &public[i])?;
                    assert_eq!(orig == crp["proof"]["upa_transport"], exact[i]);
                    row.push(orig["beta_instance"]["conclusion"].clone());
                }
                assert_eq!(pair[i]["beta_instance"]["target_context"], json!(dst));
            }
            if old.is_empty() {
                common.push(pair);
            } else {
                assert_eq!(common[which], pair);
            }
        }
        assert_eq!(row[0]["right"], row[1]["left"]);
        assert_eq!(row[1]["right"], json!(v(0)));
        results.push(
            json!({"outer":format!("{outer_q:?}"),"inner":format!("{inner_q:?}"),
           "steps":row,"contextual_transport_exact":exact,"literal_reindex_accepted":literal}),
        );
        old.push(row);
    }
    assert_eq!(wrapped_comparisons, 6);
    assert_eq!(comparisons, 36);
    assert_eq!(literal_counts, [1, 3]);
    assert_eq!(common[0][1], tail);
    assert_eq!(common[1][1], common[0][0]);
    assert_eq!(
        common[1][1]["beta_instance"]["conclusion"]["right"],
        json!(redex)
    );
    assert_eq!(
        a.check(&eq(&dst, redex, v(0), v(1))).unwrap_err(),
        "TypeMismatch"
    );
    Ok((
        json!({"opaque":&old[..4],"unequal_pairs":wrapped_comparisons,"normal":common[0],
        "with_pending_method":common[1],"extra_step":tail}),
        json!({"cases":results,"unequal_pairs":comparisons,"literal_counts":literal_counts,
          "normal":common[0],"with_pending_method":common[1],"extra_step":tail}),
    ))
}

fn replay(a: &Authority) -> Result<(), String> {
    use Rule::*;
    let old = load(Path::new("issue.json"))?;
    let u = World::reopen(a, &old["unit"])?;
    let mut f = World::reopen(a, &old["functions"])?;
    assert_eq!(packet(a, &f, &function_beta())?, old["function_beta"]);
    assert_eq!(packet(a, &u, &unit_beta())?, old["unit_beta"]);
    let mut fake = old["unit"].clone();
    fake["publications"][3][0]["checks"][0]["profile"] = json!("altered");
    let denied = deny("stale_publication", World::reopen(a, &fake));
    assert_eq!(
        denied["reason"],
        "module differs from reconstructed certificate or compiler identity"
    );
    let missing = deny(
        "endpoint_as_authority",
        upa::Package::reconstruct(a, &old["unit_beta"]),
    );
    let mut incomplete = u.unit();
    incomplete["profile"] = json!("altered");
    let forged = deny(
        "forged_authority",
        upa::Package::reconstruct(a, &incomplete),
    );
    assert_eq!(
        forged["reason"],
        "packet differs from reconstructed complete Unit authority"
    );
    let mut five = World::reopen(a, &old["unit"])?;
    publish(a, &mut five, Functions)?;
    let reified = same_backend(a, &u, &five, &unit_beta())?;
    let (four_starts, nine_starts) = outer(a, &u)?;
    let first = chain(a, &u, &five, &old["chains"][0], false)?;
    let second = chain(a, &u, &five, &old["chains"][1], true)?;
    assert_eq!(first["final"], second["final"]);
    assert_ne!(first["stages"], second["stages"]);
    for r in [UnitFormation, UnitIntroduction] {
        publish(a, &mut f, r)?;
    }
    publish(a, &mut five, Sums)?;
    let fun = functions(a, &f, &five)?;
    assert_eq!(u.wire(), old["unit"]);
    write(Path::new("nine.json"), &nine_starts)?;
    println!("Nine UPA starts, 36 unequal pairs and one common normalized chain verified.");
    println!("Verified two Unit chains and four Functions assignments across both substitutions.");
    write(
        Path::new("specialize.json"),
        &json!({"reflected":reified,"bad_module":denied,
        "bad_authority":forged,"endpoint_as_authority":missing,"unit":[first,second],
        "outer":four_starts,"functions":fun}),
    )
}
