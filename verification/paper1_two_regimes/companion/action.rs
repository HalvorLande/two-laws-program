//! The authorized Unit comparison and a hypothetical operand of its
//! predicate-transport type. TypeMismatch is a stock conversion test.
//! A neutral variable in an extended telescope is not a public witness.
mod proof;
use pen_kernel::{DependentContext as Ctx, OpenJudgment as Judgment, Term};
use pen_m1_open::{shift, subst_top};
use pen_semantic_audit::{
    AuditDecision, AuditUnknownReason, TypedSimultaneousSubstitutionV1 as Sub,
    compose_typed_substitutions_v1, verify_typed_simultaneous_substitution_v1,
};
use proof::*;
use serde_json::{Value, json};

fn mismatch(result: Result<Judgment, String>) -> String {
    let err = result.unwrap_err();
    assert_eq!(err, "TypeMismatch");
    err
}

fn proven(d: AuditDecision<Sub>) -> Sub {
    let AuditDecision::Proven(s) = d else {
        panic!("uncertified substitution {d:?}")
    };
    s
}

fn try_sub(a: &Authority, src: &Ctx, dst: &Ctx, images: &[Term]) -> AuditDecision<Sub> {
    verify_typed_simultaneous_substitution_v1(a.b.kernel(), a.signature(), src, dst, images)
}

fn then(a: &Authority, s: &Sub, t: &Sub) -> Sub {
    proven(compose_typed_substitutions_v1(
        a.b.kernel(),
        a.signature(),
        s,
        t,
    ))
}

fn extend(c: &Ctx, ty: Term) -> Ctx {
    let mut next = c.clone();
    next.0.push(ty);
    next
}
fn up(t: &Term, n: i64) -> Term {
    shift(t, n, 0)
}
fn act(q: Term, pred: Term, value: Term) -> Term {
    app(app(q, pred), value)
}

// Hypothesis q : Π F. F L → F R, tested separately with R=L and R=b.
// All clients are open stock judgments against the extended signature.
// UPA-1 grants neither the hypothetical witnesses nor their replacements.
fn inputs(
    a: &Authority,
    i: &Instance,
    right: &Term,
    raw: &Term,
    same: bool,
) -> Result<Value, String> {
    let gamma = a.clause().context();
    let left = a.clause().left();
    assert_eq!(left == right, same);
    let ty = i.ty();
    let qty = i.transported_type(right);
    let level = a.check(&typed(gamma, qty.clone(), u(1)))?;
    mismatch(a.check(&typed(gamma, qty.clone(), u(0))));

    // E=(P,b,F:P(*)→U₀,t:F L). Indices run newest first.
    let pred = pi(ty.clone(), u(0));
    let premise = app(v(0), up(left, 1));
    let e = extend(&extend(gamma, pred), premise);
    let source = app(v(1), up(left, 2));
    let target = app(v(1), up(right, 2));
    let ordinary = act(up(raw, 2), v(1), v(0));
    let returns = a.check(&eq(&e, ordinary.clone(), v(0), source.clone()))?;
    let target_check = a.check(&typed(&e, ordinary.clone(), target.clone()));
    let converted = if same {
        json!(target_check?)
    } else {
        json!(mismatch(target_check))
    };
    let formed = a.check(&typed(&e, target.clone(), u(0)))?;
    let c = extend(&e, up(&qty, 2));
    let hole = try_sub(a, &c, &e, &[v(3), v(2), v(1), v(0), up(raw, 2)]);
    let client = act(v(0), v(2), v(1));
    let client_check = a.check(&typed(&c, client.clone(), up(&target, 1)))?;
    let stock_fill = if same {
        let s = proven(hole);
        assert_eq!(s.apply(&client), Some(ordinary));
        json!({"verified":s.images()})
    } else {
        // The direct typecheck above supplies the explicit conversion
        // failure. AuditDecision::Unknown is never negative evidence.
        let AuditDecision::Unknown(AuditUnknownReason::KernelCouldNotCertify) = hole else {
            panic!("unexpected result {hole:?}")
        };
        json!({"unknown":AuditUnknownReason::KernelCouldNotCertify})
    };

    // Compare C=E,q and D=E,q₀,q₁ by two substitutions on C. Compose
    // the whole inclusion of E, including the dependent evidence t.
    let d = extend(&c, up(&qty, 3));
    let keep = proven(try_sub(a, &e, &c, &[v(4), v(3), v(2), v(1)]));
    let common = proven(try_sub(a, &e, &d, &[v(5), v(4), v(3), v(2)]));
    let collapse = proven(try_sub(a, &d, &c, &[v(4), v(3), v(2), v(1), v(0), v(0)]));
    let mut trials = vec![];
    let mut results = vec![];
    for q in [1, 0] {
        let s = proven(try_sub(a, &c, &d, &[v(5), v(4), v(3), v(2), v(q)]));
        assert_eq!(then(a, &keep, &s), common);
        let answer = s.apply(&client).unwrap();
        assert_eq!(answer, act(v(q), v(3), v(2)));
        let result = a.check(&typed(&d, answer.clone(), up(&target, 2)))?;
        assert_eq!(collapse.apply(&answer), Some(client.clone()));
        trials.push(json!({"images":s.images(),"view":then(a,&keep,&s).images(),"result":result}));
        results.push(answer);
    }
    let pair = eq(&d, results[0].clone(), results[1].clone(), up(&target, 2));
    let separation = mismatch(a.check(&pair));

    // Even a single neutral q can be reused at a constant predicate.
    // q' = λG t. q (λ_. G R) (q G t) : ΠG. G L → G R.
    // This is a checked substitution C⇒C over E. It fixes the old data.
    let constant = |n, f| lam(up(ty, n), app(up(&f, 1), up(right, n + 1)));
    let wrapped = lam(
        pi(up(ty, 3), u(0)),
        lam(
            app(v(0), up(left, 4)),
            act(v(2), constant(5, v(1)), act(v(2), v(1), v(0))),
        ),
    );
    let change = proven(try_sub(a, &c, &c, &[v(4), v(3), v(2), v(1), wrapped]));
    assert_eq!(then(a, &keep, &change), keep);
    let changed = change.apply(&client).unwrap();
    let repeat = act(v(0), constant(3, v(2)), client.clone());
    let agreement = a.check(&eq(&c, changed, repeat.clone(), up(&target, 1)))?;
    let reuse = mismatch(a.check(&eq(&c, client.clone(), repeat, up(&target, 1))));

    // The extra application disappears when its action on this constant
    // family is identity. Stock checks that property of the admitted
    // *body* applied here, without assuming the general conversion rule.
    let identity = act(up(raw, 3), constant(3, v(2)), client.clone());
    let disappears = a.check(&eq(&c, identity, client, up(&target, 1)))?;
    Ok(
        json!({"same_endpoint":same,"level":level,"source_evaluation":returns,
        "target_formation":formed,"target_evaluation":converted,"stock_substitution":stock_fill,
        "client":client_check,"free_trials":trials,"crossed":pair,"conversion":separation,
        "collapsed_images":collapse.images(),"reuse_images":change.images(),
        "reuse":agreement,"reuse_conversion":reuse,"constant_identity":disappears}),
    )
}

// External calculation only. Both premises must already have been
// checked separately. Match them literally and form the raw candidates
// for one application and one outer beta step. No judgment is admitted.
fn apply_once(k: &Judgment, q: &Judgment) -> Result<(Judgment, Judgment), String> {
    let Judgment::HasType {
        context,
        term: function @ Term::Lambda {
            parameter_type,
            body,
        },
        ty: Term::Pi {
            parameter,
            body: codomain,
        },
    } = k
    else {
        return Err("expected a lambda at a Pi type".into());
    };
    let Judgment::HasType {
        context: other,
        term,
        ty,
    } = q
    else {
        return Err("expected a typed operand".into());
    };
    if context != other {
        return Err("contexts differ".into());
    }
    if parameter != parameter_type || parameter.as_ref() != ty {
        return Err("operand domain differs".into());
    }
    let result_type = subst_top(codomain, term);
    Ok((
        typed(
            context,
            app(function.clone(), term.clone()),
            result_type.clone(),
        ),
        typed(context, subst_top(body, term), result_type),
    ))
}

// A client with no supplied element of Q L. The bare B3 telescope is
// B=(T:U₀,L R:T,Q:T→U₀). G(z)=Q L→Q z and id:G(L) need no comparison.
// Under an extra hypothesis q, both q G id and q Q have type Q L→Q R.
fn operator(
    a: &Authority,
    public: &World,
    i: &Instance,
    raw: &Term,
    authorized: &Value,
) -> Result<Value, String> {
    let old = |j: &Judgment| kernel_check(&a.b, a.b.boundary(), j);
    let b = Ctx(vec![u(0), v(0), v(1), pi(v(2), u(0))]);
    let ql = app(v(0), v(2));
    let qr = app(v(0), v(1));
    let g = lam(v(3), pi(up(&ql, 1), app(v(2), v(1))));
    let id = lam(ql.clone(), v(0));
    let out = pi(ql.clone(), up(&qr, 1));
    let qty = pi(pi(v(3), u(0)), pi(app(v(0), v(3)), app(v(1), v(3))));
    let b3 = [
        old(&typed(&b, g.clone(), pi(v(3), u(0))))?,
        old(&typed(&b, id.clone(), app(g.clone(), v(2))))?,
        old(&typed(&b, out.clone(), u(0)))?,
        old(&typed(&b, qty.clone(), u(1)))?,
    ];
    let c = extend(&b, qty.clone());
    let op = act(v(0), up(&g, 1), up(&id, 1));
    let k = lam(qty.clone(), op.clone());
    let kty = pi(qty.clone(), up(&out, 1));
    let b3_k = old(&typed(&b, k.clone(), kty.clone()))?;
    let direct = app(v(0), v(1));
    let ops = [op.clone(), direct.clone()];
    let general = ops
        .clone()
        .map(|f| old(&typed(&c, f, up(&out, 1))).unwrap());
    let diff = mismatch(old(&eq(&c, op.clone(), direct.clone(), up(&out, 1))));
    // Adding a test input now precludes an explanation by missing eta.
    let tested = extend(&c, up(&ql, 1));
    let values = ops.clone().map(|f| app(up(&f, 1), v(0)));
    let applications = values
        .clone()
        .map(|t| old(&typed(&tested, t, up(&qr, 2))).unwrap());
    let applied_diff = mismatch(old(&eq(
        &tested,
        values[0].clone(),
        values[1].clone(),
        up(&qr, 2),
    )));

    // A variation of *only* the q argument. No element of Q L is needed
    // to form the output program, even when Q L has no known points.
    let d = extend(&c, up(&qty, 1));
    let sub = |s, t, imgs: &[Term]| {
        proven(verify_typed_simultaneous_substitution_v1(
            a.b.kernel(),
            a.b.boundary(),
            s,
            t,
            imgs,
        ))
    };
    let keep = sub(&b, &c, &[v(4), v(3), v(2), v(1)]);
    let common = sub(&b, &d, &[v(5), v(4), v(3), v(2)]);
    let mut trial = vec![];
    let mut outputs = vec![];
    for q in [1, 0] {
        let s = sub(&c, &d, &[v(5), v(4), v(3), v(2), v(q)]);
        let view = proven(compose_typed_substitutions_v1(
            a.b.kernel(),
            a.b.boundary(),
            &keep,
            &s,
        ));
        assert_eq!(view, common);
        let t = s.apply(&op).unwrap();
        let check = old(&typed(&d, t.clone(), up(&out, 2)))?;
        outputs.push(t);
        trial.push(json!({"images":s.images(),"view":view.images(),"operator":check}));
    }
    let crossed = mismatch(old(&eq(
        &d,
        outputs[0].clone(),
        outputs[1].clone(),
        up(&out, 2),
    )));

    // Specialize T,L,R to the authenticated beta endpoints, first as
    // open types and then with a neutral witness. F=(P,b,Q).
    let left = a.clause().left();
    let right = i.right();
    let ty = i.ty();
    let f = extend(a.clause().context(), pi(ty.clone(), u(0)));
    assert_eq!(authorized["predicate_context"], json!(f));
    let spec = proven(try_sub(
        a,
        &b,
        &f,
        &[up(ty, 1), up(left, 1), up(right, 1), v(0)],
    ));
    let neutral = extend(&f, up(&i.transported_type(right), 1));
    let specialized = proven(try_sub(
        a,
        &c,
        &neutral,
        &[up(ty, 2), up(left, 2), up(right, 2), v(1), v(0)],
    ));
    let mapped = ops.map(|p| specialized.apply(&p).unwrap());
    let out_ty = spec.apply(&out).unwrap();
    let checks = mapped
        .clone()
        .map(|t| a.check(&typed(&neutral, t, up(&out_ty, 1))).unwrap());
    mismatch(a.check(&eq(
        &neutral,
        mapped[0].clone(),
        mapped[1].clone(),
        up(&out_ty, 1),
    )));

    // The UPA evidence telescope admits [P,b,G,id]. Verify the source
    // and target separately, using the actual transport receipt.
    let evidence: Ctx = serde_json::from_value(authorized["evidence_context"].clone()).unwrap();
    let image = |field: &str| serde_json::from_value::<Term>(authorized[field].clone()).unwrap();
    let g0 = spec.apply(&g).unwrap();
    let id0 = spec.apply(&id).unwrap();
    let plug = proven(try_sub(
        a,
        &evidence,
        &f,
        &[v(2), v(1), g0.clone(), id0.clone()],
    ));
    let source = plug.apply(&image("source_type")).unwrap();
    let target = plug.apply(&image("target_type")).unwrap();
    let input = plug.apply(&image("evidence")).unwrap();
    assert_eq!(input, id0);
    let goal = a.check(&eq(&f, target.clone(), out_ty.clone(), u(0)))?;
    let op0 = act(up(raw, 1), g0, id0);
    let direct0 = app(up(raw, 1), v(0));
    let source_eq = a.check(&eq(&f, op0.clone(), direct0.clone(), source.clone()))?;
    let returns_id = a.check(&eq(&f, op0.clone(), input, source))?;
    mismatch(a.check(&typed(&f, direct0, target.clone())));
    mismatch(a.check(&typed(&f, op0.clone(), target)));
    let wanted = typed(&f, op0, out_ty);
    let stock = mismatch(a.check(&wanted));

    // UPA certifies the general comparison in this very context. There
    // is no API here to pass an arbitrary elimination goal as that proof.
    let wf = public.instance(
        &f,
        &[v(2), v(1)],
        &eq(&f, up(left, 1), up(right, 1), up(ty, 1)),
    )?;
    let operand = wf.transport_goal();
    let reproduced = wf.transport(a, &operand)?;
    assert_eq!(reproduced["conclusion"], json!(operand));
    let exact = wf.transport(a, &wanted).unwrap_err();
    assert_eq!(exact, "transport is not the checked instance consequence");

    // Stock checks k at the specialized type, without assuming q. The
    // UPA-1 receipt above checks the operand in the identical context.
    let at_beta = a.check(&typed(
        &f,
        spec.apply(&k).unwrap(),
        spec.apply(&kty).unwrap(),
    ))?;
    let (application, reduced) = apply_once(&at_beta, &operand)?;
    assert_eq!(reduced, wanted);
    let stock_app = mismatch(a.check(&application));
    let stock_operand = mismatch(a.check(&operand));
    let reject_app = wf.transport(a, &application).unwrap_err();
    assert_eq!(reject_app, exact);

    // Same body at its stock reflexive type is a valid old judgment.
    // It cannot discharge this domain. A different context also fails.
    let reflexive = a.check(&typed(&f, up(raw, 1), up(&i.transported_type(left), 1)))?;
    let bad_operand = apply_once(&at_beta, &reflexive).unwrap_err();
    assert_eq!(bad_operand, "operand domain differs");
    let bad_context = apply_once(&at_beta, &i.transport_goal()).unwrap_err();
    assert_eq!(bad_context, "contexts differ");
    let composition = json!({"status":"external-application-candidates-only","bare_client":b3_k,
        "stock_function":at_beta,"upa_operand":operand,"application":application,"beta":reduced,
        "stock_application":stock_app,"stock_operand":stock_operand,"upa_application":reject_app,
        "reflexive_control":reflexive,"operand_mismatch":bad_operand,"context_mismatch":bad_context});
    Ok(
        json!({"B3":b3,"hypothetical":general,"neutral_conversion":diff,
        "applications":applications,"application_conversion":applied_diff,
        "operand_trials":trial,"operand_conversion":crossed,"specialization":spec.images(),
        "specialized_hypotheses":checks,"plug":plug.images(),"target_type":goal,
        "source_equality":source_eq,"returns_id":returns_id,
        "wanted":wanted,"stock_conversion":stock,"general_claim":reproduced,
        "specialized_claim":exact,"composition":composition}),
    )
}

fn run() -> Result<Value, String> {
    let a = Authority::load()?;
    let packet: Value = serde_json::from_str(include_str!("../package.json")).unwrap();
    let mut world = World::empty();
    assert_eq!(world.publish(&a, &packet)?, 1);
    let wire = world.wire();
    let gamma = a.clause().context();
    let beta = a.beta();
    mismatch(a.check(&beta));
    let i = world.instance(gamma, &[v(1), v(0)], &beta)?;
    let goal = i.transport_goal();
    let Judgment::HasType { term, ty, .. } = &goal else {
        unreachable!()
    };
    let left = a.clause().left();
    assert_eq!(
        term,
        &lam(pi(i.ty().clone(), u(0)), lam(app(v(0), up(left, 1)), v(0)))
    );
    assert_eq!(ty, &i.transported_type(i.right()));
    mismatch(a.check(&goal));
    mismatch(world.use_term(&goal));
    let authorized = i.transport(&a, &goal)?;
    assert_eq!(&authorized["beta_instance"], i.receipt());
    assert_eq!(authorized["evidence"], json!(v(0)));
    assert_eq!(authorized["new_primitive_families"], 0);
    let reopened = World::reopen(&a, &wire)?;
    let j = reopened.instance(gamma, &[v(1), v(0)], &beta)?;
    assert_eq!(j.transport(&a, &goal)?, authorized);
    assert_eq!(world.wire(), wire);

    // A spelling control. Stock certifies this wrapper at the reflexive
    // source type. UPA-1 accepts only the exact goal, even for such a body.
    let reflexive = i.transported_type(left);
    let wrapped = app(lam(reflexive.clone(), v(0)), term.clone());
    let normalized = a.check(&eq(gamma, wrapped.clone(), term.clone(), reflexive))?;
    let alternate = typed(gamma, wrapped, ty.clone());
    let exact = i.transport(&a, &alternate).unwrap_err();
    assert_eq!(exact, "transport is not the checked instance consequence");
    let actual = inputs(&a, &i, i.right(), term, false)?;
    let control = inputs(&a, &i, left, term, true)?;
    let no_input = operator(&a, &world, &i, term, &authorized)?;
    Ok(
        json!({"base":packet["base_boundary"],"equation":packet["admission"],
       "authorized":authorized,"spelling_source":normalized,"rejected_claim":alternate,
       "exact_match":exact,"beta_endpoints":actual,"reflexive_endpoints":control,
       "operator":no_input}),
    )
}

fn main() -> Result<(), String> {
    let report = run()?;
    std::fs::write("action.json", serde_json::to_vec_pretty(&report).unwrap())
        .map_err(|e| e.to_string())?;
    println!("UPA-1 replayed one fixed transport. The varying predicate needs target conversion.");
    println!(
        "Free comparison inputs differ at fixed old data, and agree after diagonal substitution."
    );
    println!(
        "Reuse at a constant predicate differs for a neutral witness and vanishes for the admitted body."
    );
    println!(
        "B3 checked q G id without a supplied element. Canonical source evaluation returns identity."
    );
    println!(
        "Matched stock k and UPA-1 q in one context. External beta reproduces the target exactly."
    );
    Ok(())
}
