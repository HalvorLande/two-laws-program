//! Compare the authenticated proof, its evidence at a constant predicate
//! and the value available to a later selector. No receipt is admitted
//! as an additional constant in the stock kernel.
use super::*;
use pen_m1_open::shift;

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
            let grant = &modules["modules"][4];
            assert_eq!(grant["rule"], json!(Rule::Functions));
            assert_eq!(extended.publish(&a, grant)?, 1);
            let five = World::reopen(&a, &extended.wire())?;
            let out = study(&a, &w, &four, &five)?;
            assert_eq!(w.wire(), old["UPA"]);
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(five.wire(), extended.wire());
            write(Path::new("readout.json"), &out)
        }
        _ => Err("expected issue or replay".into()),
    }
}

fn var(i: usize) -> Expr {
    m(i, vec![])
}
fn data() -> Expr {
    family(C)
}
fn base() -> Vec<MetaDecl> {
    vec![md(vec![UT], s(0)), md(vec![], data()), md(vec![], data())]
}
fn const_motive() -> Term {
    lam(U, app(v(3), PT))
}
fn seed(second: bool) -> Expr {
    if second { ue(UT, C, C) } else { C }
}
fn binder(a: &Authority, body: &Term) -> Result<Term, String> {
    let ms = base();
    let x = data().compile(a, &ms[..1], 0)?;
    let y = data().compile(a, &ms[..2], 0)?;
    Ok(lam(x, lam(y, body.clone())))
}

// Choose K:[x:A,y:A]U before either value arrives. Then compose it into
// S(x,y)=E(const A,x,K[x,y]) and compare with abstracting S directly.
fn abstract_maps(a: &Authority, raw: &Term, d: &Term) -> Result<Value, String> {
    let ms = base();
    let p = &ms[0];
    let k = md(vec![data(), data()], UT);
    let s = md(vec![data(), data()], data());
    let prefix = |slots: Vec<MetaDecl>| typed(slots, C, UT).context(a);
    let old = prefix(vec![p.clone(), s])?;
    let mid = prefix(vec![p.clone(), k])?;
    let new = prefix(vec![p.clone()])?;
    let chosen = map(a, &mid, &new, &[v(0), binder(a, raw)?])?;
    let expect = map(a, &mid, &new, &[v(0), binder(a, d)?])?;
    assert_eq!(show(&chosen), show(&expect));
    let slot = app(app(v(2), v(1)), v(0));
    let body = a.apply(lam(U, app(v(4), PT)), v(1), slot);
    let a0 = app(v(1), PT);
    let template = lam(a0.clone(), lam(shift(&a0, 1, 0), body));
    let expose = map(a, &old, &mid, &[v(1), template])?;
    let composed = compose(a, &expose, &chosen)?;
    let direct = map(
        a,
        &old,
        &new,
        &[
            v(0),
            binder(a, &a.apply(const_motive(), v(1), raw.clone()))?,
        ],
    )?;
    let simple = binder(a, &a.apply(const_motive(), v(1), d.clone()))?;
    assert_eq!(composed.images(), &[v(0), simple]);
    assert_eq!(show(&composed), show(&direct));
    // Hold x fixed and abstract only y. The result checks as a single
    // A -> U image even if x was chosen as the method in the receipt.
    let source = prefix(vec![p.clone(), ms[1].clone(), md(vec![data()], UT)])?;
    let target = prefix(ms[..2].to_vec())?;
    let y = data().compile(a, &ms[..2], 0)?;
    let unary = map(
        a,
        &source,
        &target,
        &[v(1), v(0), lam(y.clone(), raw.clone())],
    )?;
    assert_eq!(unary.images(), &[v(1), v(0), lam(y, d.clone())]);
    Ok(json!({"readout":show(&chosen),"unary":show(&unary),"selector":show(&composed)}))
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Motive {
    Constant,
    Direct,
    Wrapped,
}
fn issue(
    a: &Authority,
    w: &upa::World,
    c: &World,
    i: usize,
    kind: Motive,
) -> Result<(Sub, upa::Instance, Value), String> {
    let ms = base();
    let at = match kind {
        Motive::Constant => data(),
        Motive::Direct | Motive::Wrapped => family(local(0)),
    };
    let eqn = equation(ms, ue(at, var(i), C), var(i), data());
    let ctx = eqn.context(a)?;
    let motive = match kind {
        Motive::Constant => const_motive(),
        Motive::Direct => v(2),
        Motive::Wrapped => lam(U, app(v(3), v(0))),
    };
    let method = var(i).compile(a, &eqn.metas, 0)?;
    let f = map(a, a.clause().context(), &ctx, &[motive, method.clone()])?;
    let j = apply(&f, &a.beta());
    let instance = w.instance(&ctx, f.images(), &j)?;
    let proof = instance.transport(a, &instance.transport_goal())?;
    assert_eq!(instance.right(), &method);
    assert_eq!(proof["evidence"], json!(v(0)));
    assert_eq!(a.check(&j).unwrap_err(), "TypeMismatch");
    assert_eq!(
        a.check(&instance.transport_goal()).unwrap_err(),
        "TypeMismatch"
    );
    let OpenJudgment::DefinitionallyEqual {
        left, right, ty, ..
    } = &j
    else {
        unreachable!()
    };
    let old = observer(a, &ctx, ty.clone(), left, right, false)?;
    let public = if kind != Motive::Direct {
        let r = c.transport(a, &eqn, &eqn.transport()?)?;
        assert_eq!(r["proof"]["upa_transport"], proof);
        assert_eq!(r["stock_kernel_accepts"], false);
        assert_eq!(r["equation_proof"], c.execute(a, &eqn)?);
        r
    } else {
        Value::Null
    };
    Ok((
        f,
        instance,
        json!({"kind":format!("{kind:?}"),"method":i,"receipt":proof,"public":public,"endpoints":old}),
    ))
}

// Instantiate the two binders of the real evidence context. Applying
// the displayed lambda is a separate, ordinary term check at Unit.
fn specialize(
    a: &Authority,
    w: &upa::World,
    c: &World,
    five: &World,
    instance: &upa::Instance,
    kind: Motive,
    i: usize,
    second: bool,
) -> Result<Value, String> {
    let goal = instance.transport_goal();
    let OpenJudgment::HasType {
        context: ctx,
        term: lambda,
        ..
    } = &goal
    else {
        unreachable!()
    };
    let proof = instance.transport(a, &goal)?;
    let ms = base();
    let d = seed(second).compile(a, &ms, 0)?;
    let pred = lam(data().compile(a, &ms, 0)?, U);
    let act = app(lambda.clone(), pred.clone());
    let partial = observer(a, ctx, pi(U, U), &act, &lam(U, v(0)), true)?;
    let raw = app(act, d.clone());
    let ec: DependentContext = decode(&proof["evidence_context"])?;
    let source: Term = decode(&proof["source_type"])?;
    let target: Term = decode(&proof["target_type"])?;
    a.check(&upa::typed(&ec, v(0), source.clone()))?;
    assert_eq!(
        a.check(&upa::typed(&ec, v(0), target.clone())).unwrap_err(),
        "TypeMismatch"
    );
    let direct = map(a, &ec, ctx, &[v(2), v(1), v(0), pred.clone(), d.clone()])?;
    let mut extra = ctx.clone();
    extra.0.push(U);
    let staged = map(
        a,
        &ec,
        &extra,
        &[v(3), v(2), v(1), shift(&pred, 1, 0), v(0)],
    )?;
    let choose = map(a, &extra, ctx, &[v(2), v(1), v(0), d.clone()])?;
    assert_eq!(show(&direct), show(&compose(a, &staged, &choose)?));
    let src = subst(&direct, &source);
    let dst = subst(&direct, &target);
    let out = subst(&direct, &decode(&proof["evidence"])?);
    assert_eq!(out, d);
    let value = w.use_term(&upa::typed(ctx, d.clone(), U))?;
    for t in [src.clone(), dst.clone()] {
        a.check(&eq(ctx, t.clone(), U, u(0)))?;
        assert_eq!(w.use_term(&upa::typed(ctx, out.clone(), t))?, value);
    }
    let full = upa::typed(ctx, raw.clone(), U);
    assert_eq!(w.use_term(&full)?, value);
    let refusal = instance.transport(a, &full).unwrap_err();
    assert_eq!(refusal, "transport is not the checked instance consequence");
    let obs = observer(a, ctx, U, &raw, &d, true)?;
    let output = typed(ms.clone(), seed(second), UT);
    let public = c.execute(a, &output)?;
    assert_eq!(public["proof"]["normalized"], json!(value));
    let q = typed(ms.clone(), ue(data(), var(1), seed(second)), data());
    let normal = c.execute(a, &q)?;
    let at = data().compile(a, &ms, 0)?;
    let result = a.apply(const_motive(), v(1), raw.clone());
    let result_check = w.use_term(&upa::typed(ctx, result.clone(), at.clone()))?;
    assert_eq!(normal["proof"]["normalized"], json!(result_check));
    let selector = observer(a, ctx, at, &result, parts(&result_check).0, true)?;
    let mut gate = Value::Null;
    if kind != Motive::Direct {
        let form = if kind == Motive::Constant {
            data()
        } else {
            family(local(0))
        };
        let left = ue(form, var(i), C);
        let base_eq = equation(ms.clone(), left.clone(), var(i), data());
        let target_err = c.transport(a, &base_eq, &output).unwrap_err();
        assert_eq!(
            target_err,
            "transport claim is not the contextual equation consequence"
        );
        let witness = l(p(data(), s(0)), l(ap(local(0), left), local(0)));
        let applied = ap(ap(witness, l(data(), UT)), seed(second));
        let written = typed(ms.clone(), applied, UT);
        let denied = c.execute(a, &written).unwrap_err();
        assert_eq!(denied, "unavailable public rules: [Functions]");
        let extra = five.execute(a, &written)?;
        assert_eq!(extra["proof"]["normalized"], json!(value));
        let compiled = written.compile(a)?;
        a.check(&eq(ctx, raw.clone(), parts(&compiled).0.clone(), U))?;
        gate = json!({"four":denied,"five":extra,"specialized_claim":target_err});
    }
    let ask = equation(ms, q.left.clone(), var(1), data());
    let literal = if second {
        let msg = c.execute(a, &ask).unwrap_err();
        assert_eq!(msg, "Unit beta scrutinee is not the constructor");
        json!(msg)
    } else {
        c.transport(a, &ask, &ask.transport()?)?
    };
    Ok(
        json!({"second":second,"map":show(&direct),"staged":show(&staged),"choose":show(&choose),
    "source":src,"target":dst,"returned":value,"partial":partial,"application":obs,"specialized_claim":refusal,"gate":gate,
    "public":public,"selector":selector,"selector_public":normal,"constructor":literal,"abstract":abstract_maps(a,&raw,&d)?}),
    )
}

// A fresh readout can be supplied as an extra premise. This control
// deliberately puts the method into the input evidence itself.
fn independent(
    a: &Authority,
    w: &upa::World,
    c: &World,
    instance: &upa::Instance,
) -> Result<Value, String> {
    let mut metas = base();
    metas.push(md(vec![data()], UT));
    let d = |x| m(3, vec![x]);
    let req = |i| typed(metas.clone(), ue(data(), var(1), d(var(i))), data());
    let first = req(1);
    let second = req(2);
    let ctx = first.context(a)?;
    let x = c.execute(a, &first)?;
    let y = c.execute(a, &second)?;
    let first_raw = first.compile(a)?;
    let second_raw = second.compile(a)?;
    let read = observer(a, &ctx, U, &app(v(0), v(2)), &app(v(0), v(1)), false)?;
    let select = observer(
        a,
        &ctx,
        parts(&first_raw).1.clone(),
        parts(&first_raw).0,
        parts(&second_raw).0,
        false,
    )?;
    let goal = instance.transport_goal();
    let raw = shift(parts(&goal).0, 1, 0);
    let pred = lam(data().compile(a, &metas, 0)?, U);
    let input = app(v(0), v(1));
    let call = app(app(raw.clone(), pred), input.clone());
    let reused = observer(a, &ctx, U, &call, &input, true)?;
    let resulting = upa::typed(
        &ctx,
        a.apply(shift(&const_motive(), 1, 0), v(2), call),
        parts(&second_raw).1.clone(),
    );
    assert_eq!(w.use_term(&resulting)?, second_raw);

    // P(d[-]) is a genuinely dependent predicate. Supply only a fresh
    // premise at the source. The frozen lambda cannot cross in stock.
    let left = ue(data(), var(2), C);
    let old = family(d(left.clone()));
    let new = family(d(var(2)));
    let pred = l(data(), family(d(local(0)))).compile(a, &metas, 0)?;
    metas.push(md(vec![], old.clone()));
    let from = typed(metas.clone(), var(4), old);
    let to = typed(metas.clone(), var(4), new);
    let ext = from.context(a)?;
    let ec: DependentContext = decode(&instance.transport(a, &goal)?["evidence_context"])?;
    let g = map(a, &ec, &ext, &[v(4), v(3), v(2), shift(&pred, 1, 0), v(0)])?;
    let premise = c.execute(a, &from)?;
    let failed = c.execute(a, &to).unwrap_err();
    assert_eq!(failed, "TypeMismatch");
    let demand = app(app(shift(&raw, 1, 0), shift(&pred, 1, 0)), v(0));
    let ask = |t: &Schema| -> Result<OpenJudgment, String> {
        Ok(upa::typed(
            &ext,
            demand.clone(),
            parts(&t.compile(a)?).1.clone(),
        ))
    };
    assert_eq!(a.check(&ask(&from)?)?, from.compile(a)?);
    assert_eq!(a.check(&ask(&to)?).unwrap_err(), "TypeMismatch");
    let mut fresh = ext.clone();
    fresh.0.push(shift(parts(&goal).1, 2, 0));
    let op = app(app(v(0), shift(&pred, 2, 0)), v(1));
    let add = a.check(&upa::typed(
        &fresh,
        op,
        shift(parts(&to.compile(a)?).1, 1, 0),
    ))?;
    Ok(
        json!({"first":x,"second":y,"read":read,"select":select,"same_as_input":reused,
    "dependent":{"map":show(&g),"source":premise,"target":to,"target_error":failed,"with_added_operand":add}}),
    )
}
// A third interface: leave a universal transport operation fresh as a
// parameter. This assumption gives more terms than the issued receipt.
fn opaque(
    a: &Authority,
    four: &World,
    five: &World,
    instance: &upa::Instance,
) -> Result<Value, String> {
    let mut ms = base();
    ms.pop(); // P, x
    let lhs = ue(data(), local(1), C);
    let action = p(
        p(data(), s(0)),
        p(ap(local(0), lhs), ap(local(1), local(2))),
    );
    ms.push(md(vec![data()], action)); // r
    let before = typed(ms.clone(), C, UT).context(a)?;
    let prefix = typed(ms[..2].to_vec(), C, UT).context(a)?;
    let goal = instance.transport_goal(); // under P, x, y
    let ty = data().compile(a, &ms[..2], 0)?;
    let transport = lam(ty.clone(), parts(&goal).0.clone());
    a.check(&eq(
        &prefix,
        pi(ty, parts(&goal).1.clone()),
        before.0[2].clone(),
        u(1),
    ))?;
    let reject = map(a, &before, &prefix, &[v(1), v(0), transport])
        .err()
        .ok_or("receipt became an operand")?;
    assert_eq!(reject, "Unverified map: Unknown(KernelCouldNotCertify)");
    ms.push(md(vec![], data()));
    let req = |j| {
        let returned = ap(ap(m(2, vec![var(j)]), l(data(), UT)), C);
        typed(ms.clone(), ue(data(), var(1), returned), data())
    };
    let first = req(1);
    let second = req(3);
    let ctx = first.context(a)?;
    let unavailable = four.execute(a, &second).unwrap_err();
    assert_eq!(unavailable, "unavailable public rules: [Functions]");
    let one = five.execute(a, &first)?;
    let two = five.execute(a, &second)?;
    let first = first.compile(a)?;
    let second = second.compile(a)?;
    let q = observer(
        a,
        &ctx,
        parts(&first).1.clone(),
        parts(&first).0,
        parts(&second).0,
        false,
    )?;
    Ok(json!({"first":one,"second":two,"comparison":q,"four":unavailable,"supply_receipt":reject}))
}

fn study(a: &Authority, w: &upa::World, four: &World, five: &World) -> Result<Value, String> {
    let ms = base();
    let ctx = typed(ms.clone(), C, UT).context(a)?;
    let eta = map(a, &ctx, &ctx, &[lam(U, app(v(3), v(0))), v(1), v(0)])?;
    let mut rows = vec![];
    let mut controls = vec![];
    for method in [1, 2] {
        let mut routes = vec![];
        for kind in [Motive::Constant, Motive::Direct, Motive::Wrapped] {
            let (f, instance, mut record) = issue(a, w, four, method, kind)?;
            let mut tests = vec![];
            for second in [false, true] {
                tests.push(specialize(
                    a, w, four, five, &instance, kind, method, second,
                )?);
            }
            record["cases"] = json!(tests);
            assert_ne!(tests[0]["abstract"], tests[1]["abstract"]);
            if method == 2 && kind == Motive::Constant {
                record["independent"] = independent(a, w, four, &instance)?;
                record["opaque"] = opaque(a, four, five, &instance)?;
            }
            rows.push(record);
            routes.push(f);
        }
        let left = |f: &Sub| a.apply(f.images()[0].clone(), f.images()[1].clone(), PT);
        let direct = &routes[1];
        let expanded = &routes[2];
        let before = observer(
            a,
            &ctx,
            data().compile(a, &ms, 0)?,
            &left(direct),
            &left(expanded),
            false,
        )?;
        let q = compose(a, direct, &eta)?;
        let r = compose(a, expanded, &eta)?;
        assert_eq!(show(&q), show(&r));
        assert_eq!(show(&q), show(expanded));
        let after = observer(
            a,
            &ctx,
            data().compile(a, &ms, 0)?,
            &left(&q),
            &left(&r),
            true,
        )?;
        let issue = |f: &Sub| -> Result<Value, String> {
            let fresh = w.instance(&ctx, f.images(), &apply(f, &a.beta()))?;
            fresh.transport(a, &fresh.transport_goal())
        };
        assert_ne!(issue(direct)?, issue(expanded)?);
        assert_eq!(issue(&r)?, issue(&q)?);
        assert_eq!(issue(&q)?, issue(expanded)?);
        assert_eq!(show(&compose(a, &routes[0], &eta)?), show(&routes[0]));
        controls.push(json!({"method":method,"before":before,"after":after,"merged":show(&q)}));
    }
    for (j, row) in rows.iter().enumerate() {
        for k in 0..j {
            assert_ne!(row["receipt"], rows[k]["receipt"]);
            assert_ne!(
                row["cases"][0]["map"]["digest"],
                rows[k]["cases"][0]["map"]["digest"]
            );
        }
        for i in 0..2 {
            for key in ["returned", "abstract", "selector_public"] {
                assert_eq!(row["cases"][i][key], rows[0]["cases"][i][key]);
            }
        }
    }
    let seed0 = seed(false).compile(a, &ms, 0)?;
    let seed1 = seed(true).compile(a, &ms, 0)?;
    let distinguish = observer(a, &ctx, U, &seed0, &seed1, false)?;
    let wrap = |d| a.apply(const_motive(), v(1), d);
    let heads = observer(
        a,
        &ctx,
        data().compile(a, &ms, 0)?,
        &wrap(seed0),
        &wrap(seed1),
        false,
    )?;
    let q = equation(ms, seed(true), C, UT);
    let beta = four.transport(a, &q, &q.transport()?)?;
    println!(
        "6 distinct receipts, 12 specializations. At each fixed seed all normalized readouts and selectors coincide. The two seeds remain stock-distinct."
    );
    Ok(json!({"cases":rows,"eta":show(&eta),"composition":controls,
    "seeds":{"values":distinguish,"selectors":heads,"equation":beta}}))
}
