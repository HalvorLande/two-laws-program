//! Read the registered B3 equation before assigning a section.  Then
//! replay the actual GF2 substitution and compare its UPA and CRP uses.
//! The driver specializes judgments. It cannot register other fillers.
use super::*;
use pen_demand::gsc::{ContextMapCode, PortRef};
use pen_kernel::VerifiedSignature;
use pen_m1_open::{B3Context, Equation, load_b3, shift};
use pen_semantic_audit::{
    AuditDecision, AuditUnknownReason, TypedSimultaneousSubstitutionV1 as Sub,
    compose_typed_substitutions_v1, verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, app, eq, kernel_check, lam, pi, u, v};

const U: Term = Term::UnitType;
const PT: Term = Term::Unit;

fn predicate() -> Term {
    lam(U, U)
}
fn constant(m: &Term) -> Term {
    lam(U, shift(m, 1, 0))
}
fn target() -> DependentContext {
    DependentContext(vec![U, U]) // w, z
}
fn proven(d: AuditDecision<Sub>) -> Result<Sub, String> {
    match d {
        AuditDecision::Proven(s) => Ok(s),
        other => Err(format!("Unverified substitution: {other:?}")),
    }
}
fn map(
    b: &B3Context,
    sig: &VerifiedSignature,
    src: &DependentContext,
    dst: &DependentContext,
    terms: &[Term],
) -> Result<Sub, String> {
    proven(verify_typed_simultaneous_substitution_v1(
        b.kernel(),
        sig,
        src,
        dst,
        terms,
    ))
}

fn registered(b: &B3Context) -> Result<(Equation, Value), String> {
    assert_eq!(b.inventory().tuples().len(), 1);
    let families = b.compute_families();
    assert_eq!(families.len(), 1);
    let use_port = b.use_family();
    let compute = families[0];
    assert_eq!((use_port.rank(), compute.rank()), (1, 2));
    assert_eq!((use_port.ports().len(), compute.ports().len()), (1, 1));
    assert!(use_port.premise_refs().is_empty());
    assert_eq!(compute.premise_refs().len(), 1);
    let key = use_port.ports()[0].key();
    let pre = &compute.premise_refs()[0];
    assert_eq!(pre.source, PortRef::Generated { port: key.clone() });
    assert_eq!(pre.context_map, ContextMapCode::IdentityV1);
    assert_eq!(&pre.expected_role, use_port.ports()[0].role());
    assert_eq!(
        compute.ports()[0]
            .clause()
            .equation_code()
            .unwrap()
            .use_port(),
        key
    );
    assert_eq!(compute.parameter_context(), use_port.parameter_context());
    // The port carries equation code. Recover its terms from the two
    // attached HasType judgments, checking both in the exact B3 signature.
    let e = b.compute_equation().ok_or("No registered Compute")?;
    let mut ctx = b.use_port_context();
    assert_eq!(ctx.0, [pi(U, u(0)), app(v(0), PT)]);
    ctx.0.push(b.use_port_motive());
    assert_eq!(ctx.0[2], pi(U, app(v(2), v(0))));
    assert_eq!(e.context, ctx);
    assert_eq!(e.lhs, app(v(0), PT)); // only r on the left
    assert_eq!(e.rhs, v(1)); // only m on the right
    assert_eq!(e.ty, app(v(2), PT));
    for j in compute.verification_judgments() {
        kernel_check(b, b.boundary(), j)?;
    }
    let snapshot = json!({"boundary":b.boundary().digest(),"term_key":key,
        "use":use_port.canonical_wire(),"compute":compute.canonical_wire(),"equation":e});
    Ok((e, snapshot))
}

// A typed map establishes typing. Always check the two sides
// independently before asking the stock kernel to compare them.
fn image(
    b: &B3Context,
    sig: &VerifiedSignature,
    e: &Equation,
    s: &Sub,
) -> Result<OpenJudgment, String> {
    assert_eq!(s.source_context(), &e.context);
    let c = s.target_context();
    let (l, r, ty) = (
        s.apply(&e.lhs).unwrap(),
        s.apply(&e.rhs).unwrap(),
        s.apply(&e.ty).unwrap(),
    );
    for t in [&l, &r] {
        kernel_check(b, sig, &upa::typed(c, t.clone(), ty.clone()))?;
    }
    Ok(eq(c, l, r, ty))
}

fn stock(
    b: &B3Context,
    sig: &VerifiedSignature,
    j: &OpenJudgment,
    pass: bool,
) -> Result<Value, String> {
    let result = kernel_check(b, sig, j);
    if pass {
        Ok(json!(result?))
    } else {
        let reason = result.expect_err("unexpected stock equality");
        assert_eq!(reason, "TypeMismatch");
        Ok(json!(reason))
    }
}

fn sample(
    b: &B3Context,
    sig: &VerifiedSignature,
    e: &Equation,
    method: Term,
    section: Term,
    constructor: bool,
    at_z: bool,
) -> Result<Value, String> {
    let images = [predicate(), method.clone(), section.clone()];
    let s = map(b, sig, &e.context, &target(), &images)?;
    let j = image(b, sig, e, &s)?;
    let check = stock(b, sig, &j, constructor)?;
    let at = app(section, v(0));
    kernel_check(b, sig, &upa::typed(&target(), at.clone(), U))?;
    let extra = eq(&target(), at, method, U);
    let outside = stock(b, sig, &extra, at_z)?;
    Ok(
        json!({"images":s.images(),"map":s.digest(),"constructor":j,"stock":check,
        "extra_neutral_comparison":extra,"neutral_stock":outside}),
    )
}

fn basis() -> Result<(), String> {
    // This process never loads a GF2 authority or publishes CRP modules.
    let b = load_b3().map_err(|e| format!("{e:?}"))?;
    let (e, source) = registered(&b)?;
    let sig = b.boundary();
    let mut rows = Vec::new();
    for method in [v(1), PT] {
        for (section, constructor, at_z) in [
            (constant(&method), true, true),
            (constant(&PT), method == PT, method == PT),
            (lam(U, v(0)), method == PT, false),
        ] {
            rows.push(sample(
                &b,
                sig,
                &e,
                method.clone(),
                section,
                constructor,
                at_z,
            )?);
        }
    }
    // Before specialization m : P(*) need not be a section at P(x).
    let bad = upa::typed(&b.use_port_context(), constant(&v(0)), b.use_port_motive());
    let rejection = stock(&b, sig, &bad, false)?;
    let basis = json!({"source":source,"rows":rows,"dependent_constant":bad,"stock":rejection});
    write(Path::new("basis.json"), &basis)?;
    println!(
        "B3: one Compute consumes one Use. Constant point fails for m=w. Both identity and constant point pass for m=*."
    );
    Ok(())
}

// Compare the registered equation after the *actual* generated substitution
// with the admitted beta. Its section references m explicitly.
fn generated_map(a: &Authority, e: &Equation) -> Result<Sub, String> {
    let clause = a.clause();
    let s = clause.substitution();
    assert_eq!(s.source_port(), a.b.use_family().ports()[0].key());
    assert_eq!(s.source_context(), &e.context);
    assert_eq!(s.target_context(), &a.b.use_port_context());
    assert_eq!(s.filler(), &app(app(a.head(), v(1)), v(0)));
    let subst = map(
        &a.b,
        a.signature(),
        s.source_context(),
        s.target_context(),
        &[v(1), v(0), s.filler().clone()],
    )?;
    assert_eq!(image(&a.b, a.signature(), e, &subst)?, a.beta());
    Ok(subst)
}

fn consumed(
    a: &Authority,
    e: &Equation,
    g: &Sub,
    w: &World,
    name: &str,
    expression: Expr,
    method: Term,
) -> Result<Value, String> {
    let b = &a.b;
    let sig = a.signature();
    let c = target();
    // The Use/Compute premise map presents both P and m.
    let args = [predicate(), method.clone()];
    let f = map(b, sig, g.target_context(), &c, &args)?;
    assert_eq!(f.apply(&v(0)), Some(method.clone()));
    // A receiver may retain the same recipe in every case and
    // specialize it with this map. No historical lookup is needed.
    let start = map(b, sig, g.target_context(), &c, &[predicate(), v(1)])?;
    let late = map(b, sig, &c, &c, &[method.clone(), v(0)])?;
    let staged = proven(compose_typed_substitutions_v1(
        b.kernel(),
        sig,
        &start,
        &late,
    ))?;
    assert_eq!(staged.images(), f.images());
    assert_eq!(staged.digest(), f.digest());
    assert_eq!(late.apply(&constant(&v(1))), Some(constant(&method)));
    let full = proven(compose_typed_substitutions_v1(b.kernel(), sig, g, &f))?;
    let section = app(app(a.head(), predicate()), method.clone());
    let direct = map(
        b,
        sig,
        &e.context,
        &c,
        &[predicate(), method.clone(), section.clone()],
    )?;
    assert_eq!(full.images(), direct.images());
    assert_eq!(full.digest(), direct.digest());
    let j = image(b, sig, e, &full)?;
    let expected = eq(
        &c,
        app(section.clone(), PT),
        method.clone(),
        app(predicate(), PT),
    );
    assert_eq!(j, expected);
    let opaque = stock(b, sig, &j, false)?;

    let package = upa::Package::reconstruct(a, &w.unit())?;
    let i = package.instantiate(&c, &args, &j)?;
    assert_eq!(i.right(), &method);
    assert_eq!(i.receipt()["images"], json!(&args));
    let transport = i.transport(a, &i.transport_goal())?;
    assert_eq!(transport["beta_instance"], *i.receipt());
    let at = app(section, v(0));
    a.check(&upa::typed(&c, at.clone(), U))?;
    let neutral = eq(&c, at, method.clone(), app(predicate(), PT));
    let compare = stock(b, sig, &neutral, false)?;
    let unauthenticated = deny(
        "change_constructor_to_neutral",
        package.instantiate(&c, &args, &neutral),
    );
    assert_eq!(
        unauthenticated["reason"],
        "equation is not the authenticated beta instance"
    );
    let alternative = sample(b, sig, e, method.clone(), constant(&method), true, true)?;
    let point = sample(
        b,
        sig,
        e,
        method.clone(),
        constant(&PT),
        method == PT,
        method == PT,
    )?;

    // Public calls at four grants. The section itself is not public
    // function syntax. Its applications are public Unit eliminations.
    let ut = Expr::UnitType;
    let ctx = vec![md(vec![], ut.clone()), md(vec![], ut.clone())];
    assert_eq!(expression.compile(a, &ctx, 0)?, method);
    let request = |x: Expr, rhs: Expr| {
        equation(
            ctx.clone(),
            ue(ut.clone(), expression.clone(), x),
            rhs,
            ut.clone(),
        )
    };
    let constructor = request(Expr::Unit, expression.clone());
    let run = w.execute(a, &constructor)?;
    assert_eq!(run["proof"]["instance"], *i.receipt());
    let receipt = w.transport(a, &constructor, &constructor.transport()?)?;
    assert_eq!(receipt["proof"]["upa_transport"], transport);
    let mut wrong = constructor.clone();
    wrong.left = ue(ut.clone(), Expr::Unit, Expr::Unit);
    let replacement = if method == PT {
        assert_eq!(w.execute(a, &wrong)?, run);
        json!("same equation")
    } else {
        let refusal = w.execute(a, &wrong).unwrap_err();
        assert_eq!(refusal, "TypeMismatch");
        json!(refusal)
    };
    let both = equation(
        ctx.clone(),
        ue(ut.clone(), Expr::Unit, Expr::Unit),
        Expr::Unit,
        ut.clone(),
    );
    let both_proof = w.execute(a, &both)?;
    assert_eq!(both_proof["executed_result"], json!(PT));
    let later = request(m(1, vec![]), expression.clone());
    w.execute(a, &typed(ctx.clone(), later.left.clone(), ut.clone()))?;
    w.execute(a, &typed(ctx.clone(), expression.clone(), ut.clone()))?;
    let refusal = w.execute(a, &later).unwrap_err();
    assert_eq!(refusal, "Unit beta scrutinee is not the constructor");
    let arrow = typed(ctx, l(ut.clone(), expression), p(ut.clone(), ut));
    let public_lambda = w.execute(a, &arrow).unwrap_err();
    assert_eq!(public_lambda, "unavailable public rules: [Functions]");

    Ok(
        json!({"method":name,"parameter_images":f.images(),"parameter_map":f.digest(),
        "start_map":start.digest(),"late_images":late.images(),"late_map":late.digest(),
        "composite_images":full.images(),"composite_and_direct":full.digest(),
        "constructor":j,"stock":opaque,"authenticated":i.receipt(),"transport":transport,
        "neutral":neutral,"neutral_stock":compare,"neutral_upa":unauthenticated,
        "constant_section":alternative,"point_section":point,
        "public_computation":constructor,"public_point_base_fixed_rhs":replacement,
        "public_joint_point":both_proof["executed_result"],"public_neutral":refusal,
        "public_lambda":public_lambda}),
    )
}

fn generated() -> Result<(), String> {
    let a = Authority::load()?;
    let (e, source) = registered(&a.b)?;
    assert_eq!(load(Path::new("basis.json"))?["source"], source);
    let g = generated_map(&a, &e)?;
    let h = a.apply(predicate(), PT, v(1));
    a.check(&upa::typed(&target(), h.clone(), U))?;
    let before =
        kernel_check(&a.b, a.b.boundary(), &upa::typed(&target(), h.clone(), U)).unwrap_err();
    assert_eq!(before, "UnknownGlobal");
    let partial = verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        g.target_context(),
        &target(),
        &[predicate()],
    );
    assert!(matches!(
        partial,
        AuditDecision::Unknown(AuditUnknownReason::MalformedInput)
    ));
    let mut stage = World::empty();
    let packet = a.packet()?;
    for r in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert!(stage.next().contains(&r));
        stage.publish(&a, &certify(&a, r, &packet)?)?;
    }
    let wire = stage.wire();
    let w = World::reopen(&a, &wire)?;
    assert_eq!(w.grants.len(), 4);
    let reified = unit_beta().reify_family(0)?;
    assert_eq!(
        w.execute(&a, &reified).unwrap_err(),
        "unavailable public rules: [Functions]"
    );
    let mut rows = vec![];
    for (name, expression, method) in [
        ("w", m(0, vec![]), v(1)),
        ("point", Expr::Unit, PT),
        ("H(w)", ue(Expr::UnitType, Expr::Unit, m(0, vec![])), h),
    ] {
        rows.push(consumed(&a, &e, &g, &w, name, expression, method)?);
    }
    assert_eq!(wire, w.wire());
    let result = json!({"boundary":source["boundary"],"generated":a.clause().substitution().digest(),
        "fresh_head":a.head(),"actual_images":g.images(),"generated_beta":a.beta(),
        "admission":a.clause().digest(),"extended_signature":a.signature().digest(),
        "H_before_admission":before,"grants":w.grants,"missing_method":"Unknown(MalformedInput)","rows":rows});
    write(Path::new("generated.json"), &result)?;
    println!(
        "GF2: actual filler reaches authenticated beta. m=w, *, H(w) all checked. Constructor and neutral outcomes separated."
    );
    Ok(())
}

pub(super) fn dispatch() -> Result<(), String> {
    match std::env::args().nth(1).as_deref() {
        Some("basis") => basis(),
        Some("generated") => generated(),
        _ => Err("expected basis or generated".into()),
    }
}
