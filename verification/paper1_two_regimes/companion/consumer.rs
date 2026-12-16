//! Compare the registered GF2 section, UPA's neutral application and
//! CRP's certified contextual application. Additional drivers below
//! test the registered goals without admitting any replacement filler.
use super::*;
use pen_demand::gsc::{
    GscOutcome, current_gsc_verifier_manifest_v1, verify_gsc_reference_agreement_v1,
    verify_gsc_verifier_manifest_v1,
};
use pen_gf2::{OperationalRule, run_registered_one_nullary_inductive_slice};
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    lift_typed_substitution_v1, verify_typed_simultaneous_substitution_v1,
    weakening_typed_substitution_v1,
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
    let before = slice.pre_response();
    assert!(before.is_complete_relative_to_grammar());
    assert_eq!(before.structural_goal_count(), 2);
    let response = slice.response();
    let use_ = response.use_derivation();
    let g = a.clause().substitution();
    assert_eq!(use_.port(), g.source_port());
    assert_eq!(use_.term(), g.filler());
    assert_eq!(use_.context(), &b.use_port_context());
    assert_eq!(use_.target(), &b.use_port_motive());
    assert_eq!(use_.term(), &app(app(a.head(), v(1)), v(0)));
    let discharges = response.discharges();
    assert_eq!(discharges.len(), 2);
    assert_eq!(discharges[0].port(), use_.port());
    assert_eq!(
        discharges[1].port(),
        b.compute_families()[0].ports()[0].key()
    );
    assert_eq!(discharges[1].premises(), &[use_.port().clone()]);
    assert_eq!(discharges[1].rule(), OperationalRule::EquationReplay);
    assert!(response.all_outputs_filled() && response.all_positive_clauses_connected());
    let mut dag = vec![];
    let expected = [
        a.head(),
        v(0),
        v(1),
        app(a.head(), v(1)),
        use_.term().clone(),
    ];
    assert_eq!(use_.derivation().nodes().len(), 5);
    for n in use_.derivation().nodes() {
        assert_eq!(n.context(), use_.context());
        assert_eq!(n.term(), &expected[n.ordinal() as usize]);
        let j = upa::typed(n.context(), n.term().clone(), n.ty().clone());
        a.check(&j)?;
        dag.push(
            json!({"ordinal":n.ordinal(),"premises":n.premises(),"rule":n.rule(),"judgment":j}),
        );
    }
    println!(
        "Use DAG {:?}",
        use_.derivation()
            .nodes()
            .iter()
            .map(|n| (n.context().0.len(), n.rule(), n.premises()))
            .collect::<Vec<_>>()
    );
    Ok(
        json!({"B3":b.boundary().digest(),"frame":slice.registered_frame_binding_digest(),
        "pre_structural_goals":before.structural_goal_count(),"use_key":use_.port(),
        "connected":response.digest(),"use":use_.digest(),"compute_key":discharges[1].port(),
        "head":a.declaration(),"dag":dag,"generated":g.digest(),"beta":a.beta()}),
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
fn weaken(a: &Authority, c: &DependentContext, t: &Term) -> Result<Sub, String> {
    proven(weakening_typed_substitution_v1(
        a.b.kernel(),
        a.signature(),
        c,
        t,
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

fn authorities(a: &Authority) -> Result<(upa::World<'_>, World, Schema), String> {
    let u = upa::World::reopen(a, &load(Path::new("upatest/public_state.json"))?)?;
    let published = load(Path::new("contextual/result.json"))?;
    let modules = published["modules"].as_array().unwrap();
    let mut w = World::empty();
    for rule in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert!(w.next().contains(&rule));
        let packet = modules.iter().find(|p| p["rule"] == json!(rule)).unwrap();
        assert_eq!(*packet, certify(a, rule, &a.packet()?)?);
        assert_eq!(w.publish(a, packet)?, 1);
    }
    assert_eq!(w.grants.len(), 4);
    let w = World::reopen(a, &w.wire())?;
    let registered = schemas(Rule::UnitElimination);
    let [(name, use_), (_, beta)] = registered.as_slice() else {
        return Err("changed Unit module".into());
    };
    assert_eq!(*name, "unit_dependent_use");
    assert_eq!(beta, &unit_beta());
    let mut receipt = w.execute(a, use_)?;
    receipt["name"] = json!(name);
    let packet = modules
        .iter()
        .find(|p| p["rule"] == json!(Rule::UnitElimination))
        .unwrap();
    assert_eq!(receipt, packet["checks"][0]);
    Ok((u, w, use_.clone()))
}

// The UPA client is read back from an independently run main.rs.
// The section is the actual verified GF2 term. At the generic x
// the image is obtained by weakening and applying it once.
fn compare(a: &Authority, u1: &upa::World<'_>, w: &World, s: &Schema) -> Result<Value, String> {
    let gamma = a.clause().context();
    let wk = weaken(a, gamma, &U)?;
    let c = wk.target_context();
    assert_eq!(wk.images(), [v(2), v(1)]);
    let filler = a.clause().substitution().filler();
    let ty = a.b.use_port_motive();
    let section = upa::typed(gamma, filler.clone(), ty.clone());
    let extended = specialize(&wk, &section);
    a.check(&extended)?;
    let body = app(subst(&wk, filler), v(0));
    let goal = app(v(2), v(0));
    let direct = upa::typed(c, body.clone(), goal.clone());
    let upa_report = load(Path::new("upatest/result.json"))?;
    let witness = &upa_report["dependent_elimination"];
    assert_eq!(witness["with_declaration"]["query"], json!(direct));
    assert_eq!(
        witness["public_after_publication"],
        json!(u1.use_term(&direct)?)
    );
    let pre = kernel_check(&a.b, a.b.boundary(), &direct).unwrap_err();
    assert_eq!(pre, "UnknownGlobal");
    assert_eq!(witness["before"]["error"], pre);
    let no_publication = upa::World::empty().use_term(&direct).unwrap_err();
    assert_eq!(no_publication, "no public complete Unit package");

    let public = s.compile(a)?;
    let eta = lam(U, app(v(2), v(0))); // Γ ⊢ λu.P(u)
    let change = map(a, gamma, gamma, &[eta.clone(), v(0)])?;
    let lift = proven(lift_typed_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &change,
        &U,
    ))?;
    assert_eq!(
        compose(a, &wk, &lift)?.digest(),
        compose(a, &change, &wk)?.digest()
    );
    let changed = specialize(&lift, &direct);
    let OpenJudgment::HasType {
        context,
        term,
        ty: target,
    } = &public
    else {
        unreachable!()
    };
    assert_eq!(context, c);
    assert_eq!(target, &goal);
    assert_eq!(term, &a.apply(lam(U, app(v(3), v(0))), v(1), v(0)));
    assert_eq!(a.check(&changed)?, a.check(&public)?);
    assert_ne!(public, direct);
    let motive = mismatch(a, gamma, v(1), eta.clone(), pi(U, u(0)))?;
    let outputs = mismatch(a, c, body.clone(), term.clone(), goal.clone())?;

    // An actually dependent observer supplied by this driver. Only
    // the local value is varied. Then reindex the entire demand as a control.
    let pred = pi(goal.clone(), u(0));
    let extend = weaken(a, c, &pred)?;
    let expected = app(v(0), subst(&extend, &body));
    let held = weaken(a, extend.target_context(), &expected)?;
    let observer = compose(a, &extend, &held)?;
    let fixed = upa::typed(
        observer.target_context(),
        v(0),
        app(v(1), subst(&observer, &body)),
    );
    let crossed = upa::typed(
        observer.target_context(),
        v(0),
        app(v(1), subst(&observer, term)),
    );
    a.check(&fixed)?;
    let failure = a.check(&crossed).unwrap_err();
    assert_eq!(failure, "TypeMismatch");
    let raised = proven(lift_typed_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &lift,
        &pred,
    ))?;
    let again = proven(lift_typed_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &raised,
        &expected,
    ))?;
    let linked = specialize(&again, &fixed);
    let linked_result = a.check(&linked)?;

    // Both constructor steps have exact proofs, at their own images.
    let close = map(a, c, gamma, &[v(1), v(0), PT])?;
    let at_pt = specialize(&close, &direct);
    let beta = a.beta();
    let OpenJudgment::HasType { term: pt_body, .. } = &at_pt else {
        unreachable!()
    };
    assert_eq!(pt_body, a.clause().left());
    let source = u1.instance(gamma, &[v(1), v(0)], &beta)?;
    let other = specialize(&change, &beta);
    let wrapped = u1.instance(gamma, change.images(), &other)?;
    let seal = w.execute(a, &unit_beta())?;
    assert_eq!(seal["proof"]["instance"], *wrapped.receipt());
    let crossed_claim = deny(
        "keep_generated_beta_change_motive",
        u1.instance(gamma, change.images(), &beta),
    );
    assert_eq!(
        crossed_claim["reason"],
        "equation is not the authenticated beta instance"
    );
    let original = source.transport_goal();
    source.transport(a, &original)?;
    let changed_goal = specialize(&change, &original);
    assert_eq!(changed_goal, wrapped.transport_goal());
    let carried = wrapped.transport(a, &changed_goal)?;
    assert_eq!(
        w.transport(a, &unit_beta(), &unit_beta().transport()?)?["proof"]["upa_transport"],
        carried
    );
    let bad = deny("fixed_transport", wrapped.transport(a, &original));
    assert_eq!(
        bad["reason"],
        "transport is not the checked instance consequence"
    );
    // Choose constant Unit so both sides have exactly the same type.
    let unit = lam(U, U);
    let at = a.apply(unit.clone(), PT, v(0));
    let check = eq(c, at.clone(), PT, app(unit.clone(), v(0)));
    a.check(&upa::typed(c, at, U))?;
    a.check(&upa::typed(c, PT, U))?;
    let neutral = deny("neutral_beta", u1.instance(c, &[unit, PT], &check));
    assert_eq!(
        neutral["reason"],
        "equation is not the authenticated beta instance"
    );

    // A lambda made from the open body is well-typed, but has a
    // different literal filler. The binding test reads that field.
    let lambda = lam(U, body.clone());
    let rebuilt = upa::typed(gamma, lambda.clone(), ty.clone());
    a.check(&rebuilt)?;
    let expansion = mismatch(a, gamma, filler.clone(), lambda.clone(), ty.clone())?;
    let app_beta = eq(c, app(subst(&wk, &lambda), v(0)), body, goal);
    a.check(&app_beta)?;

    Ok(
        json!({"section":section,"weakening":show(&wk),"upa":direct,"before":pre,
        "before_publication":no_publication,"contextual":public,"contextual_schema":s,
        "contextual_support":s.support(),"backend_support":upa::support(&public),
        "family_map":show(&change),"lifted":show(&lift),"changed":changed,"motive":motive,
        "outputs":outputs,"held":fixed,"crossed":crossed,"failure":failure,
        "observer_map":show(&again),"linked":linked_result,
        "at_point":at_pt,"original_beta":beta,"changed_beta":other,
        "wrong_beta":crossed_claim,"wrong_transport":bad,"neutral_query":check,"neutral":neutral,
        "rebuilt":rebuilt,"section_eta":expansion,"application_beta":app_beta}),
    )
}

// These are driver-supplied requests. Compare two neutral calls in
// Γ,x,d:P(x),y. A local value is usable at x. An open body can be
// invoked by substituting y, without producing a lambda for the user.
fn clients(a: &Authority, w: &World, s: &Schema) -> Result<Value, String> {
    let gamma = a.clause().context();
    let wk = weaken(a, gamma, &U)?;
    let c = wk.target_context();
    let mut ext = s.metas.clone();
    ext.push(md(vec![], s.ty.clone()));
    ext.push(md(vec![], UT));
    let x = m(2, vec![]);
    let d = m(3, vec![]);
    let y = m(4, vec![]);
    let at = |arg: Expr| m(0, vec![arg]);
    let local_at = |arg: Expr| typed(ext.clone(), d.clone(), at(arg));
    let given = local_at(x.clone());
    let target = given.context(a)?;
    let given_result = w.execute(a, &given)?;
    kernel_check(&a.b, a.b.boundary(), &given.compile(a)?)?;
    let bad = w.execute(a, &local_at(y.clone())).unwrap_err();
    assert_eq!(bad, "TypeMismatch");
    let mut method = s.clone();
    method.left = m(1, vec![]);
    let fail = w.execute(a, &method).unwrap_err();
    assert_eq!(fail, "TypeMismatch");
    let same = typed(unit_beta().metas, method.left.clone(), at(C));
    w.execute(a, &same)?;
    let as_section = upa::typed(gamma, v(0), a.b.use_port_motive());
    assert_eq!(a.check(&as_section).unwrap_err(), "TypeMismatch");

    let supplied = weaken(a, c, &app(v(2), v(0)))?;
    let last = weaken(a, supplied.target_context(), &U)?;
    let carried = compose(a, &supplied, &last)?;
    assert_eq!(carried.target_context(), &target);
    assert_eq!(carried.images(), [v(4), v(3), v(2)]);
    let other = map(a, c, &target, &[v(4), v(3), v(0)])?;
    let base = compose(a, &wk, &carried)?;
    assert_eq!(base.digest(), compose(a, &wk, &other)?.digest());
    let filler = a.clause().substitution().filler();
    let section = subst(&base, filler);
    // Invoke the open UPA expression, read directly from that run.
    // No section construction or lookup is needed in this branch.
    let upa_report = load(Path::new("upatest/result.json"))?;
    let direct: OpenJudgment = serde_json::from_value(
        upa_report["dependent_elimination"]["with_declaration"]["query"].clone(),
    )
    .map_err(|e| e.to_string())?;
    let OpenJudgment::HasType {
        term: direct_body, ..
    } = direct
    else {
        unreachable!()
    };
    let mut calls = vec![];
    for (f, arg) in [(&carried, x), (&other, y)] {
        let z = subst(f, &v(0));
        let desired = app(v(4), z.clone());
        let by_section = app(section.clone(), z.clone());
        let by_body = subst(f, &direct_body);
        assert_eq!(by_body, by_section);
        a.check(&upa::typed(&target, by_section.clone(), desired.clone()))?;
        let call = typed(
            ext.clone(),
            ue(at(local(0)), m(1, vec![]), arg.clone()),
            at(arg),
        );
        let expanded = specialize(f, &s.compile(a)?);
        assert_eq!(call.compile(a)?, expanded);
        let checked = w.execute(a, &call)?;
        let OpenJudgment::HasType { term, ty, .. } = &expanded else {
            unreachable!()
        };
        assert_eq!(ty, &desired);
        assert_ne!(term, &by_section);
        calls.push(
            json!({"argument_map":show(f),"section_or_direct_open_body":by_body,
            "goal":desired,"public_schema":call,"public":checked["backend"]}),
        );
    }

    // A separate contextual premise K:[u:U]P(u). User syntax may
    // instantiate K but cannot mention it without its argument.
    let mut metas = unit_beta().metas;
    metas.push(md(vec![UT], at(local(0))));
    let mut call_metas = metas.clone();
    call_metas.push(md(vec![], UT));
    let app_k = typed(call_metas, m(2, vec![m(3, vec![])]), at(m(3, vec![])));
    let public_k = w.execute(a, &app_k)?;
    kernel_check(&a.b, a.b.boundary(), &app_k.compile(a)?)?;
    let mut missing = app_k.clone();
    missing.left = m(2, vec![]);
    let arity = w.execute(a, &missing).unwrap_err();
    assert_eq!(arity, "wrong contextual metavariable arity");
    let bare = equation(metas, m(2, vec![C]), m(1, vec![]), at(C));
    let bare_err = w.execute(a, &bare).unwrap_err();
    assert_eq!(bare_err, "TypeMismatch");
    let reified = app_k.reify_family(2)?;
    let reified_err = w.execute(a, &reified).unwrap_err();
    assert_eq!(reified_err, "unavailable public rules: [Functions]");
    let mut five = World::reopen(a, &w.wire())?;
    five.publish(a, &certify(a, Rule::Functions, &a.packet()?)?)?;
    assert_eq!(five.execute(a, &reified)?["backend"], public_k["backend"]);
    let kc = app_k.context(a)?;
    assert_eq!(kc.0[2], a.b.use_port_motive());
    let scrutinee = map(a, &kc, c, &[v(2), v(1), subst(&wk, filler), v(0)])?;
    let supplied_k = specialize(&scrutinee, &app_k.compile(a)?);
    assert_eq!(supplied_k, upa::typed(c, direct_body, app(v(2), v(0))));
    let pm = map(a, &bare.context(a)?, gamma, &[v(1), v(0), filler.clone()])?;
    assert_eq!(specialize(&pm, &bare.compile(a)?), a.beta());
    assert_eq!(
        &bare.context(a)?,
        a.clause().substitution().source_context()
    );
    // Reabstracting CRP's open body uses Functions at the public level.
    let packaged = typed(
        unit_beta().metas,
        l(UT, ue(at(local(0)), m(1, vec![]), local(0))),
        p(UT, at(local(0))),
    );
    let package_err = w.execute(a, &packaged).unwrap_err();
    assert_eq!(package_err, reified_err);
    let package = five.execute(a, &packaged)?;
    let OpenJudgment::HasType { term: pack, ty, .. } = packaged.compile(a)? else {
        unreachable!()
    };
    assert_eq!(ty, a.b.use_port_motive());
    let OpenJudgment::HasType { term: body, .. } = s.compile(a)? else {
        unreachable!()
    };
    assert_eq!(pack, lam(U, body.clone()));
    a.check(&eq(c, app(subst(&wk, &pack), v(0)), body, app(v(2), v(0))))?;
    assert_ne!(&pack, filler);
    Ok(
        json!({"given":given_result["backend"],"fixed_value_at_y":bad,"method_at_x":fail,
       "method_at_point":same,"method_as_section":"TypeMismatch","calls":calls,"shared_map":show(&base),
       "K":app_k,"K_public_support":app_k.support(),"K_backend":public_k["backend"],
       "K_backend_support":public_k["backend_support"],"K_bare":arity,
       "K_constructor_before_supply":bare_err,"K_with_filler":show(&scrutinee),
       "K_reified_four":reified_err,"K_reified_five":reified,
       "packaged_four":package_err,"packaged_five":package["backend"]}),
    )
}

// A nonconstant lambda motive. The contextual body Q[g(u)] is left
// generic in both Q and g, which are independent contextual premises.
fn explicit(a: &Authority, w: &World, use_: &Schema) -> Result<Value, String> {
    let qg = |x| m(0, vec![m(1, vec![x])]);
    let metas = vec![
        md(vec![UT], s(0)),
        md(vec![UT], UT),
        md(vec![], qg(C)),
        md(vec![], UT),
    ];
    let public = typed(
        metas,
        ue(qg(local(0)), m(2, vec![]), m(3, vec![])),
        qg(m(3, vec![])),
    );
    let checked = w.execute(a, &public)?;
    let src = use_.context(a)?;
    let dst = public.context(a)?;
    let motive = lam(U, app(v(4), app(v(3), v(0))));
    let assignment = map(a, &src, &dst, &[motive, v(1), v(0)])?;
    let upa_query = upa::typed(&src, a.apply(v(2), v(1), v(0)), app(v(2), v(0)));
    let direct = specialize(&assignment, &upa_query);
    let wrapped = specialize(&assignment, &use_.compile(a)?);
    let OpenJudgment::HasType { term: l, ty, .. } = &direct else {
        unreachable!()
    };
    let OpenJudgment::HasType { term: r, .. } = &wrapped else {
        unreachable!()
    };
    let OpenJudgment::HasType { term, .. } = public.compile(a)? else {
        unreachable!()
    };
    assert_ne!(l, r);
    assert_eq!(&term, l);
    let equal = a.check(&eq(&dst, l.clone(), r.clone(), ty.clone()))?;
    assert_eq!(a.check(&direct)?, a.check(&wrapped)?);
    assert_eq!(a.check(&direct)?, a.check(&public.compile(a)?)?);
    Ok(
        json!({"map":show(&assignment),"UPA":direct,"CRP_image":wrapped,
        "direct_body":checked["backend"],"stock_comparison":equal}),
    )
}

// Counterfactual only. Supply whole-section observers K and D. Hold
// K,D and d:D(s) fixed first, then move d's declaration as well.
fn whole(a: &Authority, w: &World) -> Result<Value, String> {
    let section = p(UT, m(0, vec![local(0)]));
    let original = m(2, vec![]);
    let expanded = l(UT, ap(original.clone(), local(0)));
    let mut metas = unit_beta().metas;
    metas.push(md(vec![], section.clone())); // s
    metas.push(md(vec![section.clone()], UT)); // K
    metas.push(md(vec![section], s(0))); // D
    metas.push(md(vec![], m(4, vec![original.clone()]))); // d
    let ask = |t| typed(metas.clone(), m(3, vec![t]), UT);
    let held = |t| typed(metas.clone(), m(5, vec![]), m(4, vec![t]));
    let left = ask(original.clone());
    let right = ask(expanded.clone());
    let old = held(original);
    let change = held(expanded);
    let blocked = w.execute(a, &left).unwrap_err();
    assert_eq!(blocked, "unavailable public rules: [Functions]");
    let mut five = World::reopen(a, &w.wire())?;
    five.publish(a, &certify(a, Rule::Functions, &a.packet()?)?)?;
    for q in [&left, &right, &old] {
        five.execute(a, q)?;
    }
    assert_eq!(five.execute(a, &change).unwrap_err(), "TypeMismatch");
    let full = left.context(a)?;
    let src = DependentContext(full.0[..3].to_vec());
    assert_eq!(&src, a.clause().substitution().source_context());
    let assign = |t: Term| -> Result<Sub, String> {
        let mut f = map(a, &src, a.clause().context(), &[v(1), v(0), t])?;
        for ty in &full.0[3..] {
            f = proven(lift_typed_substitution_v1(
                a.b.kernel(),
                a.signature(),
                &f,
                ty,
            ))?;
        }
        Ok(f)
    };
    let filler = a.clause().substitution().filler();
    let eta = lam(U, app(pen_m1_open::shift(filler, 1, 0), v(0)));
    let f = assign(filler.clone())?;
    let g = assign(eta)?;
    let OpenJudgment::HasType { term: l, .. } = specialize(&f, &left.compile(a)?) else {
        unreachable!()
    };
    let OpenJudgment::HasType { term: r, .. } = specialize(&f, &right.compile(a)?) else {
        unreachable!()
    };
    let observer = mismatch(a, f.target_context(), l, r, U)?;
    let claim = old.compile(a)?;
    let fixed = specialize(&f, &claim);
    let linked = specialize(&g, &claim);
    let crossed = specialize(&f, &change.compile(a)?);
    a.check(&fixed)?;
    let refusal = a.check(&crossed).unwrap_err();
    assert_eq!(refusal, "TypeMismatch");
    let OpenJudgment::HasType { term, ty, .. } = &crossed else {
        unreachable!()
    };
    assert_eq!(
        upa::typed(g.target_context(), term.clone(), ty.clone()),
        linked
    );
    assert_ne!(g.target_context(), f.target_context());
    a.check(&linked)?;
    Ok(
        json!({"four":blocked,"five_control":left,"actual_section":show(&f),
        "expanded_section":show(&g),"K":observer,"held":fixed,
        "crossed":crossed,"failure":refusal,"linked":linked}),
    )
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let dag = registration(&a)?;
    let (u1, w, s) = authorities(&a)?;
    let comparison = compare(&a, &u1, &w, &s)?;
    let world = w.wire();
    let controls = clients(&a, &w, &s)?;
    let beta = explicit(&a, &w, &s)?;
    let observer = whole(&a, &w)?;
    assert_eq!(world, w.wire());
    write(
        Path::new("consumer.json"),
        &json!({"GF2":dag,"comparison":comparison,"controls":controls,"lambda_motive":beta,"whole_observer":observer}),
    )
}
