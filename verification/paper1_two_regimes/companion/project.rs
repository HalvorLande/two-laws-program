//! Probe the boundaries of the archived checker. R is an opaque contextual
//! declaration or the image of a checked map. The driver adds no rewrite.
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
            let at_five = five.wire();
            let out = study(&a, &w, &four, &five)?;
            assert_eq!(w.wire(), old["UPA"]);
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(five.wire(), at_five);
            write(Path::new("project.json"), &out)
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

fn composite() -> Expr {
    ue(UT, C, C)
}
fn op_type() -> Expr {
    p(data(), UT)
}
fn method() -> Expr {
    l(data(), C)
}
fn op(i: Expr) -> Expr {
    ue(op_type(), method(), i)
}
fn read(i: Expr, y: Expr) -> Expr {
    ap(op(i), y)
}
fn outer(x: Expr, r: Expr) -> Expr {
    ue(data(), x, r)
}
fn choose(i: Expr, x: Expr, y: Expr) -> Expr {
    outer(x, read(i, y))
}
fn context(a: &Authority, ms: &[MetaDecl]) -> Result<DependentContext, String> {
    typed(ms.to_vec(), C, UT).context(a)
}
fn raw(a: &Authority, ms: &[MetaDecl], e: Expr) -> Result<Term, String> {
    e.compile(a, ms, 0)
}
fn inspect(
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
    a.check(&eq(context, ty.clone(), u.clone(), upa::u(0)))?;
    observer(a, context, ty.clone(), term, t, same)
}
fn norm(
    a: &Authority,
    w: &upa::World,
    five: &World,
    ms: &[MetaDecl],
    e: Expr,
    ty: Expr,
) -> Result<OpenJudgment, String> {
    let q = typed(ms.to_vec(), e, ty);
    let j = w.use_term(&q.compile(a)?)?;
    assert_eq!(five.execute(a, &q)?["proof"]["normalized"], json!(j));
    Ok(j)
}

const NO_FN: &str = "unavailable public rules: [Functions]";

const UNVERIFIED: &str = "Unverified map: Unknown(KernelCouldNotCertify)";
const OUTSIDE: &str = "outside registered Unit equation profile";

// P, v, w, R, optionally z:U. Vary only R's contextual parameters.
fn prefix(indexed: bool, free: bool) -> Vec<MetaDecl> {
    let mut ms = base();
    let mut args = vec![];
    if indexed {
        args.push(UT);
    }
    args.push(data());
    ms.push(md(args, data()));
    if free {
        ms.push(md(vec![], UT));
    }
    ms
}
fn project(indexed: bool, r: Expr, t: Expr) -> Expr {
    if indexed {
        m(3, vec![r, t])
    } else {
        m(3, vec![t])
    }
}
fn readback(indexed: bool, r: Expr, x: Expr, y: Expr) -> Expr {
    project(indexed, r.clone(), choose(r, x, y))
}
fn claim(
    a: &Authority,
    w: &upa::World,
    five: &World,
    ms: &[MetaDecl],
    left: Expr,
    right: Expr,
    err: &str,
) -> Result<Value, String> {
    let j = norm(a, w, five, ms, left.clone(), data())?;
    let k = norm(a, w, five, ms, right.clone(), data())?;
    let comparison = inspect(a, &j, &k, false)?;
    let q = equation(ms.to_vec(), left, right, data());
    let rejection = five.execute(a, &q).unwrap_err();
    assert_eq!(rejection, err);
    assert_eq!(five.transport(a, &q, &q.transport()?).unwrap_err(), err);
    Ok(json!({"requested":q, "stock":comparison, "claim_and_transport": rejection}))
}

fn opaque(
    a: &Authority,
    w: &upa::World,
    four: &World,
    five: &World,
    indexed: bool,
) -> Result<Value, String> {
    let ms = prefix(indexed, true);
    let mut cases = Vec::new();
    for (label, i) in [("point", C), ("composite", composite()), ("free", var(4))] {
        let plain = project(indexed, i.clone(), var(1));
        let raw = typed(ms.clone(), plain.clone(), data());
        // The explicit argument r is absent in the unindexed version.
        let checked = four.execute(a, &raw)?;
        let reified = raw.reify_family(3)?;
        assert_eq!(raw.compile(a)?, reified.compile(a)?);
        assert_eq!(four.execute(a, &reified).unwrap_err(), NO_FN);
        assert_eq!(
            checked["proof"]["normalized"],
            five.execute(a, &reified)?["proof"]["normalized"]
        );
        let packet = choose(i.clone(), var(1), var(2));
        let call = project(indexed, i.clone(), packet.clone());
        let q = typed(ms.clone(), call.clone(), data());
        assert_eq!(four.execute(a, &q).unwrap_err(), NO_FN);
        let normal = norm(a, w, five, &ms, call.clone(), data())?;
        assert_eq!(normal, q.compile(a)?);
        let alt = readback(indexed, i.clone(), var(1), var(1));
        let other = norm(a, w, five, &ms, alt, data())?;
        let differs = inspect(a, &normal, &other, false)?;
        let retains = inspect(
            a,
            &norm(a, w, five, &ms, packet, data())?,
            &norm(a, w, five, &ms, var(1), data())?,
            false,
        )?;
        let plain_rejection = if indexed && i == composite() {
            OUTSIDE
        } else {
            "TypeMismatch"
        };
        let on_input = claim(a, w, five, &ms, plain, var(1), plain_rejection)?;
        let first = claim(a, w, five, &ms, call.clone(), var(1), OUTSIDE)?;
        let second = claim(a, w, five, &ms, call, var(2), OUTSIDE)?;
        cases.push(json!({"index":label,"bare_contextual":raw,"bare_four":"checked","reified_four":NO_FN,
            "packet_four":NO_FN,"bare_vs_input":on_input,"packet_vs_first":retains,"retains_y":differs,
            "first":first,"second":second}));
    }
    let observations = [true, false].map(|packet| {
        let t = |i| {
            project(
                indexed,
                i,
                if packet {
                    choose(var(4), var(1), var(2))
                } else {
                    var(1)
                },
            )
        };
        let l = norm(a, w, five, &ms, t(C), data())?;
        let r = norm(a, w, five, &ms, t(var(4)), data())?;
        inspect(a, &l, &r, !indexed)
    });
    let [packet, plain] = observations;
    Ok(
        json!({"indexed":indexed,"cases":cases,"change_exterior_only":{"packet":packet?,"plain":plain?}}),
    )
}

// Interpret R(r,u) by S(u) for a distinct unindexed declaration S.
fn forget(a: &Authority, free: bool) -> Result<Sub, String> {
    let old = prefix(true, free);
    let target = prefix(false, free);
    let k = u32::from(free);
    let body = raw(a, &target, l(UT, l(data(), project(false, C, local(0)))))?;
    let mut images = vec![v(k + 3), v(k + 2), v(k + 1), body];
    if free {
        images.push(v(0));
    }
    map(a, &context(a, &old)?, &context(a, &target)?, &images)
}

fn close(a: &Authority, indexed: bool, i: Expr) -> Result<Sub, String> {
    let dst = prefix(indexed, false);
    map(
        a,
        &context(a, &prefix(indexed, true))?,
        &context(a, &dst)?,
        &[v(3), v(2), v(1), v(0), raw(a, &dst, i)?],
    )
}

fn square(a: &Authority, w: &upa::World, five: &World, i: Expr) -> Result<Value, String> {
    let left = forget(a, true)?;
    let bottom = close(a, false, i.clone())?;
    let top = close(a, true, i.clone())?;
    let right = forget(a, false)?;
    let first = compose(a, &left, &bottom)?;
    let second = compose(a, &top, &right)?;
    assert_eq!(show(&first), show(&second));
    let ctx = prefix(true, true);
    let open = norm(
        a,
        w,
        five,
        &ctx,
        readback(true, var(4), var(1), var(2)),
        data(),
    )?;
    let closed = norm(
        a,
        w,
        five,
        &prefix(true, false),
        readback(true, i.clone(), var(1), var(2)),
        data(),
    )?;
    let expected = norm(
        a,
        w,
        five,
        &prefix(false, false),
        readback(false, i.clone(), var(1), var(2)),
        data(),
    )?;
    requested(a, w, &open, &top, &closed)?;
    requested(a, w, &open, &first, &expected)?;
    requested(a, w, &open, &second, &expected)?;
    Ok(
        json!({"index":i,"forget":show(&left),"close_unindexed":show(&bottom),"close_indexed":show(&top),
        "forget_after":show(&right),"both":show(&first),"open":open,"closed":closed,"expected":expected}),
    )
}

// Positive controls. The identity realizes the point law for every
// input used here. A constant can pass a chosen coordinate test.
fn implementations(
    a: &Authority,
    w: &upa::World,
    five: &World,
    indexed: bool,
) -> Result<Value, String> {
    let src = prefix(indexed, true);
    let mut dst = base();
    dst.push(md(vec![], UT));
    let original = |i, e| norm(a, w, five, &src, project(indexed, i, e), data());
    let mut rows = Vec::new();
    for (mode, ret) in [("identity", 0), ("always_v", 1), ("always_w", 2)] {
        let unary = l(data(), if ret == 0 { local(0) } else { var(ret) });
        let impl_term = raw(a, &dst, if indexed { l(UT, unary) } else { unary })?;
        let f = map(
            a,
            &context(a, &src)?,
            &context(a, &dst)?,
            &[v(3), v(2), v(1), impl_term, v(0)],
        )?;
        let mut points = Vec::new();
        let mut calls = Vec::new();
        for x in 1..=2 {
            let out = w.use_term(&apply(&f, &original(C, var(x))?))?;
            let arg = norm(a, w, five, &dst, var(x), data())?;
            points.push(inspect(a, &out, &arg, ret == 0 || ret == x)?);
            for y in 1..=2 {
                for (label, i) in [("free", var(4)), ("point", C)] {
                    let q = original(i.clone(), choose(i, var(x), var(y)))?;
                    let result = w.use_term(&apply(&f, &q))?;
                    let first = inspect(a, &result, &arg, ret == x)?;
                    let second = inspect(
                        a,
                        &result,
                        &norm(a, w, five, &dst, var(y), data())?,
                        ret == y,
                    )?;
                    calls.push(json!({"index":label,"x":x,"y":y,"first":first,"second":second}));
                }
            }
        }
        rows.push(json!({"choice":mode,"map":show(&f),"points":points,"calls":calls}));
    }
    Ok(json!({"indexed":indexed,"rows":rows}))
}

// Grant an explicit transfer for this instance, at an independent Q.
// This is a new hypothesis. We test whether an identity body checks
// when sent into the shorter context missing the transfer slot.
fn evidence(
    a: &Authority,
    w: &upa::World,
    four: &World,
    five: &World,
    kind: &str,
) -> Result<Value, String> {
    let mut ms = prefix(true, true);
    ms.push(md(vec![data()], s(0)));
    let q = |t| m(5, vec![t]);
    let source = match kind {
        "point" => project(true, C, var(1)),
        "reflexive" => var(1),
        _ => readback(true, var(4), var(1), var(2)),
    };
    let target = if kind == "second" { var(2) } else { var(1) };
    let ty = q(source);
    let goal = q(target);
    ms.push(md(vec![], ty.clone()));
    let mut ext = ms.clone();
    ext.push(md(vec![ty.clone()], goal.clone()));
    let req = typed(ext.clone(), m(7, vec![var(6)]), goal.clone());
    let at_five = five.execute(a, &req)?;
    let at_four = if matches!(kind, "first" | "second") {
        assert_eq!(four.execute(a, &req).unwrap_err(), NO_FN);
        NO_FN
    } else {
        assert_eq!(four.execute(a, &req)?, at_five);
        "checked"
    };
    let reified = req.reify_family(7)?;
    assert_eq!(req.compile(a)?, reified.compile(a)?);
    assert_eq!(four.execute(a, &reified).unwrap_err(), NO_FN);
    assert_eq!(
        five.execute(a, &reified)?["proof"]["normalized"],
        at_five["proof"]["normalized"]
    );
    let branch = typed(ms.clone(), var(6), goal.clone());
    let id = raw(a, &ms, l(ty, local(0)))?;
    let check = map(
        a,
        &context(a, &ext)?,
        &context(a, &ms)?,
        &[v(6), v(5), v(4), v(3), v(2), v(1), v(0), id],
    );
    let discharge = if kind == "reflexive" {
        let sigma = check?;
        requested(a, w, &req.compile(a)?, &sigma, &branch.compile(a)?)?;
        show(&sigma)
    } else {
        assert_eq!(a.check(&branch.compile(a)?).unwrap_err(), "TypeMismatch");
        let refusal = check.err().ok_or("identity unexpectedly certified")?;
        assert_eq!(refusal, UNVERIFIED);
        json!(refusal)
    };
    Ok(
        json!({"case":kind,"claim_without_transfer":branch,"with_transfer":req,"checked":at_five["proof"],
    "four":at_four,"four_reified":NO_FN,"identity_discharge":discharge}),
    )
}

// Register just one old constructor equation. Reuse its actual evidence
// telescope at an explicit predicate for one edge of the diagram.
fn link(
    a: &Authority,
    four: &World,
    five: &World,
    ms: &[MetaDecl],
    rule: (Expr, Expr, Expr),
    body: Expr,
    left: Expr,
    right: Expr,
) -> Result<Value, String> {
    let (lhs, rhs, ty) = rule;
    let q = |t| m(4, vec![t]);
    let eqn = equation(ms.to_vec(), lhs, rhs, ty.clone());
    let certified = five.transport(a, &eqn, &eqn.transport()?)?;
    let four_rule = if ty == op_type() {
        assert_eq!(four.execute(a, &eqn).unwrap_err(), NO_FN);
        NO_FN
    } else {
        assert_eq!(four.transport(a, &eqn, &eqn.transport()?)?, certified);
        "checked"
    };
    let (instance, _) = unit_instance(a, &five.unit(), &eqn)?;
    let proof = instance.transport(a, &instance.transport_goal())?;
    assert_eq!(proof, certified["proof"]["upa_transport"]);
    assert_eq!(certified["stock_kernel_accepts"], false);
    let ec: DependentContext = decode(&proof["evidence_context"])?;
    let pred = raw(a, ms, l(ty, q(body)))?;
    let mut ext = ms.to_vec();
    ext.push(md(vec![], q(left.clone())));
    let dest = context(a, &ext)?;
    let sigma = map(
        a,
        &ec,
        &dest,
        &[v(5), v(4), v(3), v(2), v(1), shift(&pred, 1, 0), v(0)],
    )?;
    let src = subst(&sigma, &decode(&proof["source_type"])?);
    let dst = subst(&sigma, &decode(&proof["target_type"])?);
    let evidence = subst(&sigma, &decode(&proof["evidence"])?);
    assert_eq!(evidence, v(0));
    let source = raw(a, &ext, q(left.clone()))?;
    let target = raw(a, &ext, q(right.clone()))?;
    a.check(&eq(&dest, src.clone(), source, u(0)))?;
    a.check(&eq(&dest, dst.clone(), target, u(0)))?;
    let accepted = a.check(&upa::typed(&dest, evidence.clone(), src))?;
    assert_eq!(
        a.check(&upa::typed(&dest, evidence, dst)).unwrap_err(),
        "TypeMismatch"
    );
    Ok(
        json!({"rule":eqn,"four_rule":four_rule,"from":left,"to":right,"map":show(&sigma),
              "checked_source":accepted,"stock_target":"TypeMismatch"}),
    )
}

fn branches(a: &Authority, w: &upa::World, four: &World, five: &World) -> Result<Value, String> {
    let mut ms = prefix(true, false);
    ms.push(md(vec![data()], s(0)));
    let mut branches = vec![];
    let mut ends = vec![];
    let mut starts = vec![];
    for y in [1, 2] {
        let at = |out, inside| project(true, out, choose(inside, var(1), var(y)));
        let block = |t| project(true, C, t);
        let initial = at(composite(), composite());
        let final_packet = at(C, C);
        let middle = block(outer(var(1), C));
        let end = block(var(1));
        let t = |e| norm(a, w, five, &ms, e, data());
        starts.push(t(final_packet.clone())?);
        ends.push(t(end.clone())?);
        let mut edges = vec![];
        for (x, y1, x1, y2, ctx) in [
            (
                composite(),
                composite(),
                C,
                composite(),
                at(local(0), composite()),
            ),
            (C, composite(), C, C, at(C, local(0))),
            (
                composite(),
                composite(),
                composite(),
                C,
                at(composite(), local(0)),
            ),
            (composite(), C, C, C, at(local(0), C)),
        ] {
            edges.push(link(
                a,
                four,
                five,
                &ms,
                (composite(), C, UT),
                ctx,
                at(x, y1),
                at(x1, y2),
            )?);
        }
        assert_eq!(edges[0]["from"], json!(initial));
        assert_eq!(edges[2]["from"], json!(initial));
        assert_eq!(edges[0]["to"], edges[1]["from"]);
        assert_eq!(edges[2]["to"], edges[3]["from"]);
        assert_eq!(edges[1]["to"], edges[3]["to"]);
        assert_eq!(edges[3]["to"], json!(final_packet));
        let after_head = link(
            a,
            four,
            five,
            &ms,
            (op(C), method(), op_type()),
            block(outer(var(1), ap(local(0), var(y)))),
            final_packet.clone(),
            middle.clone(),
        )?;
        let after_outer = link(
            a,
            four,
            five,
            &ms,
            (outer(var(1), C), var(1), data()),
            block(local(0)),
            middle,
            end.clone(),
        )?;
        assert_eq!(after_head["to"], after_outer["from"]);
        let last = claim(a, w, five, &ms, end, var(1), "TypeMismatch")?;
        branches.push(
            json!({"y":y,"index_edges":edges,"head":after_head,"outer":after_outer,
                        "remaining_obligation":last}),
        );
    }
    let before = inspect(a, &starts[0], &starts[1], false)?;
    let same_end = inspect(a, &ends[0], &ends[1], true)?;
    let labels = inspect(
        a,
        &norm(a, w, five, &ms, var(1), data())?,
        &norm(a, w, five, &ms, var(2), data())?,
        false,
    )?;
    Ok(json!({"cases":branches,"before":before,"same_end":same_end,"labels":labels}))
}

fn study(a: &Authority, w: &upa::World, four: &World, five: &World) -> Result<Value, String> {
    let mut declarations = vec![];
    let mut maps = vec![];
    let mut transfers = vec![];
    for indexed in [false, true] {
        declarations.push(opaque(a, w, four, five, indexed)?);
        maps.push(implementations(a, w, five, indexed)?);
    }
    let squares = [square(a, w, five, C)?, square(a, w, five, composite())?];
    for tag in ["point", "first", "second", "reflexive"] {
        transfers.push(evidence(a, w, four, five, tag)?);
    }
    let diagram = branches(a, w, four, five)?;
    println!(
        "Two opaque declarations, two closing squares, six typed maps, four evidence controls, twelve constructor edges."
    );
    Ok(
        json!({"declarations":declarations,"closing":squares,"maps":maps,
        "transfers":transfers,"diagram":diagram}),
    )
}
