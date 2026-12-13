//! CRP-1: preserve an open suffix, restrict to the point, or extend a point
//! client back to the suffix. Only World executes public judgments. Separately
//! audit exact typed images and the endpoints of an applied carrier proof.
use super::*;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub,
    verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, v};

fn var(i: usize) -> Expr {
    m(i, vec![])
}
fn fiber(x: Expr) -> Expr {
    m(0, vec![x])
}
fn received(x: Expr, d: Expr) -> Expr {
    m(2, vec![x, d])
}
fn section(b: Expr, x: Expr) -> Expr {
    ue(fiber(local(0)), b, x)
}

fn subst(a: &Authority, from: &Schema, to: &Schema, images: &[Term]) -> Result<Sub, String> {
    match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &from.context(a)?,
        &to.context(a)?,
        images,
    ) {
        AuditDecision::Proven(s) => Ok(s),
        other => Err(format!("Unknown substitution: {other:?}")),
    }
}

fn image(a: &Authority, from: &Schema, to: &Schema, images: &[Term]) -> Result<Value, String> {
    let sub = subst(a, from, to, images)?;
    let apply = |t| sub.apply(t).ok_or("image undefined");
    let ctx = sub.target_context();
    let result = match &from.compile(a)? {
        OpenJudgment::HasType { term, ty, .. } => upa::typed(ctx, apply(term)?, apply(ty)?),
        OpenJudgment::DefinitionallyEqual {
            left, right, ty, ..
        } => upa::eq(ctx, apply(left)?, apply(right)?, apply(ty)?),
        _ => return Err("expected typing or equation".into()),
    };
    assert_eq!(result, to.compile(a)?);
    Ok(json!({"images":images,"digest":sub.digest()}))
}

fn lift(images: &[Term]) -> Vec<Term> {
    let mut out: Vec<_> = images.iter().map(|t| pen_m1_open::shift(t, 2, 0)).collect();
    out.extend([v(1), v(0)]);
    out
}

fn proof(w: &World, a: &Authority, eq: &Schema) -> Result<Value, String> {
    let p = w.execute(a, eq)?;
    let t = w.transport(a, eq, &eq.transport()?)?;
    assert_eq!(p, t["equation_proof"]);
    assert_eq!(
        p["proof"]["instance"],
        t["proof"]["upa_transport"]["beta_instance"]
    );
    Ok(t)
}

fn denial(w: &World, a: &Authority, s: &Schema, why: &str) -> Value {
    let result = deny("control", w.execute(a, s));
    assert_eq!(result["reason"], why);
    json!({"schema":s,"reason":why})
}

fn restrict(
    w: &World,
    a: &Authority,
    from: &Schema,
    to: &Schema,
    images: &[Term],
) -> Result<Value, String> {
    let before = w.execute(a, from)?;
    let after = w.execute(a, to)?;
    let map = image(a, from, to, images)?;
    Ok(json!({"open":before,"point":after,"restriction":map}))
}

// The fixed beta and its predicate transport are weakened under x,d,
// then restricted at x=*, d=d0. The new seed d0 is independent of b.
fn suffix(w: &World, a: &Authority) -> Result<Value, String> {
    let named = schemas(Rule::UnitElimination);
    let use0 = &named[0].1;
    let beta = &named[1].1;
    let mut open = use0.metas.clone();
    open.push(md(vec![], fiber(var(2))));
    let mut point = beta.metas.clone();
    point.push(md(vec![], fiber(Expr::Unit)));
    let rho = [v(2), v(1), Term::Unit, v(0)];
    let keep = |ctx: &[MetaDecl], d: Expr, x: Expr| typed(ctx.to_vec(), d, fiber(x));
    let id = keep(&open, var(3), var(2));
    let id0 = keep(&point, var(2), Expr::Unit);
    let live = restrict(w, a, &id, &id0, &rho)?;
    let b = keep(&open, var(1), Expr::Unit);
    let b0 = keep(&point, var(1), Expr::Unit);
    let constant = restrict(w, a, &b, &b0, &rho)?;
    let use1 = keep(&open, section(var(1), var(2)), var(2));
    let use2 = keep(&point, section(var(1), Expr::Unit), Expr::Unit);
    let use_map = image(a, use0, &use1, &[v(3), v(2), v(1)])?;
    let original_use = restrict(w, a, &use1, &use2, &rho)?;
    let mut beta1 = beta.clone();
    beta1.metas = open.clone();
    let mut beta2 = beta.clone();
    beta2.metas = point.clone();
    let old_beta = proof(w, a, &beta1)?;
    let point_beta = proof(w, a, &beta2)?;
    let linked = |s: &Schema, t: &Schema, images: &[Term]| -> Result<Value, String> {
        Ok(json!({"beta":image(a,s,t,images)?,
                  "transport":image(a,&s.transport()?,&t.transport()?,&lift(images))?}))
    };
    let weaken = linked(beta, &beta1, &[v(3), v(2)])?;
    let specialize = linked(&beta1, &beta2, &rho)?;
    // When restricted first, one may seed a distinct invocation with d0.
    let seed_d = equation(
        point.clone(),
        section(var(2), Expr::Unit),
        var(2),
        fiber(Expr::Unit),
    );
    let independent = proof(w, a, &seed_d)?;
    let reseed = linked(beta, &seed_d, &[v(2), v(0)])?;
    assert_ne!(
        independent["proof"]["upa_transport"]["beta_instance"],
        point_beta["proof"]["upa_transport"]["beta_instance"]
    );
    let mut altered = beta2.clone();
    altered.right = Some(var(2));
    let mut seed_mismatch = beta2.clone();
    seed_mismatch.left = var(1);
    seed_mismatch.right = Some(var(2));
    let controls = [
        denial(w, a, &seed_mismatch, "TypeMismatch"),
        denial(w, a, &altered, "TypeMismatch"),
        denial(w, a, &keep(&open, var(3), Expr::Unit), "TypeMismatch"),
        denial(
            w,
            a,
            &keep(&open, section(var(3), var(2)), var(2)),
            "TypeMismatch",
        ),
    ];
    // Even a fresh invocation that carries d through elimination at
    // its current type D(x) needs no extra public grant.
    let carry = |x: Expr, d: Expr| ue(fiber(x.clone()), d, x);
    let scoped = keep(&open, carry(var(2), var(3)), var(2));
    let scoped0 = keep(&point, carry(Expr::Unit, var(2)), Expr::Unit);
    let retained = restrict(w, a, &scoped, &scoped0, &rho)?;
    let own_beta = equation(point.clone(), scoped0.left, var(2), fiber(Expr::Unit));
    let own_proof = proof(w, a, &own_beta)?;
    let wrong_type = denial(w, a, &keep(&open, scoped.left, Expr::Unit), "TypeMismatch");

    // Add arbitrary C(x,d) and a further independent e:C(x,d).
    let c = md(vec![Expr::UnitType, fiber(local(0))], s(0));
    open.extend([c.clone(), md(vec![], m(4, vec![var(2), var(3)]))]);
    point.extend([c, md(vec![], m(3, vec![Expr::Unit, var(2)]))]);
    let live_e = typed(open, var(5), m(4, vec![var(2), var(3)]));
    let point_e = typed(point, var(4), m(3, vec![Expr::Unit, var(2)]));
    let later = restrict(
        w,
        a,
        &live_e,
        &point_e,
        &[v(4), v(3), Term::Unit, v(2), v(1), v(0)],
    )?;
    let mut switched = point_e;
    switched.ty = m(3, vec![Expr::Unit, var(1)]);
    let replace_d = denial(w, a, &switched, "TypeMismatch");
    Ok(
        json!({"identity":live,"constant":constant,"use_map":use_map,"use":original_use,
        "open_beta":old_beta,"point_beta":point_beta,"weakening":weaken,"specialization":specialize,
        "independent":independent,"reseed":reseed,"controls":controls,
        "scope":retained,"scope_beta":own_proof,"wrong_type":wrong_type,
        "further_suffix":later,"replace_d":replace_d}),
    )
}

// Claim: given e:K(q(*) d), return the very same e at K(body(d)).
// The public checker supplies carrier transport, not a rule for mixed
// application congruence. Check its specialized body outside World via
// an actual typed map and stock conversions on each endpoint.
fn applied(
    a: &Authority,
    strong: &World,
    carrier: &Schema,
    applied: &Schema,
) -> Result<Value, String> {
    let tr = carrier.transport()?;
    let mut ctx = applied.metas.clone();
    let n = ctx.len();
    ctx.push(md(vec![applied.ty.clone()], s(0)));
    ctx.push(md(vec![], m(n, vec![applied.left.clone()])));
    let source = typed(ctx.clone(), var(n + 1), m(n, vec![applied.left.clone()]));
    let target = typed(
        ctx.clone(),
        var(n + 1),
        m(n, vec![applied.right.clone().unwrap()]),
    );
    let start = strong.execute(a, &source)?;
    let stock = denial(strong, a, &target, "TypeMismatch");
    // At the target, the last binders are d0,K,e. Abstract f in K(f d0).
    let q = l(carrier.ty.clone(), m(n, vec![ap(local(0), var(n - 1))]));
    let mut images = (2..(n + 2) as u32).rev().map(v).collect::<Vec<_>>();
    images.extend([q.compile(a, &ctx, 0)?, v(0)]);
    let sub = subst(a, &tr, &target, &images)?;
    let out = sub.target_context();
    let OpenJudgment::HasType { term, ty, .. } = tr.compile(a)? else {
        unreachable!()
    };
    assert_eq!(sub.apply(&term), Some(v(0)));
    let source_ty = m(n, vec![carrier.left.clone()]).compile(a, &tr.metas, 0)?;
    let convert = |raw: &Term, expr: &Expr| -> Result<Value, String> {
        let actual = sub.apply(raw).ok_or("missing endpoint")?;
        let expected = expr.compile(a, &ctx, 0)?;
        let bridge = upa::eq(out, actual, expected, upa::u(0));
        Ok(json!({"bridge":bridge,"normalized":a.check(&bridge)?}))
    };
    let before = convert(&source_ty, &source.ty)?;
    let after = convert(&ty, &target.ty)?;
    Ok(
        json!({"input":start,"stock_target":stock,"images":images,"digest":sub.digest(),
              "source_conversion":before,"target_conversion":after}),
    )
}

// Test both the return and a fully dependent extension. The supplied
// point program k(d0):C(*,d0) in the second case is a contextual premise.
fn extend(a: &Authority, weak: &World, strong: &World, dependent: bool) -> Result<Value, String> {
    let mut ctx = unit_beta().metas;
    let d0 = fiber(Expr::Unit);
    if dependent {
        ctx.extend([
            md(vec![Expr::UnitType, fiber(local(0))], s(0)),
            md(vec![d0.clone()], received(Expr::Unit, local(0))),
        ]);
    }
    let n = ctx.len();
    let codomain = |x, d| {
        if dependent {
            received(x, d)
        } else {
            d0.clone()
        }
    };
    let body = |d| if dependent { m(3, vec![d]) } else { d };
    let base = l(d0.clone(), body(local(0)));
    let family = p(fiber(local(0)), codomain(local(1), local(0)));
    let q = |x| ue(family.clone(), base.clone(), x);
    let mut open = ctx.clone();
    open.extend([md(vec![], Expr::UnitType), md(vec![], fiber(var(n)))]);
    let request = typed(
        open,
        ap(q(var(n)), var(n + 1)),
        codomain(var(n), var(n + 1)),
    );
    let mut point = ctx;
    point.push(md(vec![], d0.clone()));
    let ty = codomain(Expr::Unit, var(n));
    let want = typed(point.clone(), body(var(n)), ty.clone());
    let old = weak.execute(a, &want)?;
    assert_eq!(old, strong.execute(a, &want)?);
    if dependent {
        // k is already a legal contextual premise. Reifying it as an
        // object function keeps its backend judgment but changes permission.
        let object = want.reify_family(3)?;
        assert_eq!(object.compile(a)?, want.compile(a)?);
        denial(weak, a, &object, "unavailable public rules: [Functions]");
        strong.execute(a, &object)?;
    }
    let at = typed(point.clone(), ap(q(Expr::Unit), var(n)), ty.clone());
    let mut rho = (1..=n as u32).rev().map(v).collect::<Vec<_>>();
    rho.extend([Term::Unit, v(0)]);
    let replay = restrict(strong, a, &request, &at, &rho)?;
    let carrier = equation(
        point.clone(),
        q(Expr::Unit),
        base.clone(),
        p(d0.clone(), codomain(Expr::Unit, local(0))),
    );
    let transported = proof(strong, a, &carrier)?;
    let lowered = equation(
        point.clone(),
        ap(base, var(n)),
        want.left.clone(),
        ty.clone(),
    );
    let endpoint = strong.execute(a, &lowered)?;
    let missing = "unavailable public rules: [Functions]";
    let controls = [&request, &at, &carrier, &lowered].map(|s| denial(weak, a, s, missing));
    let eq = equation(point, at.left, want.left, ty);
    let raw = a.check(&eq.compile(a)?).unwrap_err();
    assert_eq!(raw, "TypeMismatch");
    let direct = denial(strong, a, &eq, "outside registered Unit equation profile");
    let tr = applied(a, strong, &carrier, &eq)?;
    Ok(
        json!({"point_program":old,"weak_controls":controls,"extension":replay,
              "carrier":transported,"native_beta":endpoint,"applied_stock":raw,
              "applied_crp":direct,"specialized_transport":tr}),
    )
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let packet = a.packet()?;
    let mut issuer = World::empty();
    for r in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert_eq!(issuer.publish(&a, &certify(&a, r, &packet)?)?, 1);
    }
    let path = Path::new("suffix-boundary.json");
    write(path, &issuer.wire())?;
    let weak = World::reopen(&a, &load(path)?)?;
    assert_eq!(weak.wire(), issuer.wire());
    assert_eq!(weak.next(), vec![Rule::Functions, Rule::Sums]);
    let prior = suffix(&weak, &a)?;
    assert_eq!(
        issuer.publish(&a, &certify(&a, Rule::Functions, &packet)?)?,
        1
    );
    let strong = World::reopen(&a, &issuer.wire())?;
    assert_eq!(strong.next(), vec![Rule::Sums]);
    assert_eq!(prior, suffix(&strong, &a)?);
    let back = extend(&a, &weak, &strong, false)?;
    let dependent = extend(&a, &weak, &strong, true)?;
    write(
        Path::new("suffix.json"),
        &json!({
            "profile":"CRP-1/dependent-input","identity":identity(),
            "weak":weak.grants,"strong":strong.grants,
            "preservation":prior,"return":back,"dependent":dependent,
        }),
    )?;
    println!(
        "Open inputs, restrictions and linked Unit computations agree before and after Functions."
    );
    println!(
        "Both arrow extensions type-check with Functions. Applied equations lack direct CRP certificates."
    );
    println!("Checked carrier transports, typed predicate substitutions and endpoint conversions.");
    Ok(())
}
