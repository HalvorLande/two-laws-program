//! Dependent graph and method transport on two uses of the published section.
//! The driver checks maps out of authenticated evidence contexts separately
//! from public execution. Its chains are not new CRP or UPA certificates.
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
            let upa = upa::World::reopen(&a, &old["UPA"])?;
            let four = World::reopen(&a, &old["CRP"])?;
            let mut five = World::reopen(&a, &old["CRP"])?;
            let modules = load(Path::new("docs/open_s0/pen_contextual_rules/result.json"))?;
            let rule = &modules["modules"][4];
            assert_eq!(rule["rule"], json!(Rule::Functions));
            assert_eq!(five.publish(&a, rule)?, 1);
            let saved = five.wire();
            let five = World::reopen(&a, &saved)?;
            write(Path::new("graph.json"), &graph(&a, &upa, &four)?)?;
            write(
                Path::new("retraction.json"),
                &retraction(&a, &upa, &four, &five)?,
            )?;
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(upa.wire(), old["UPA"]);
            assert_eq!(five.wire(), saved);
            Ok(())
        }
        _ => Err("expected issue or replay".into()),
    }
}

fn var(i: usize) -> Expr {
    m(i, vec![])
}
fn r() -> Expr {
    ue(UT, C, C)
}
fn b(i: usize, x: Expr) -> Expr {
    ue(family(local(0)), var(i), x)
}
fn d(x: Expr, y: Expr) -> Expr {
    m(4, vec![x, y])
}
fn base() -> Vec<MetaDecl> {
    vec![
        md(vec![UT], s(0)),      // P
        md(vec![], family(C)),   // v
        md(vec![], family(C)),   // w
        md(vec![], family(r())), // independent method m
    ]
}
fn step(ms: &[MetaDecl], q: Expr, y: Expr, z: Expr) -> Schema {
    equation(ms.to_vec(), ue(q, y.clone(), C), y, z)
}
fn inner(ms: &[MetaDecl]) -> Schema {
    step(ms, UT, C, UT)
}
fn outer(ms: &[MetaDecl], i: usize) -> Schema {
    step(ms, family(local(0)), var(i), family(C))
}
fn first(ms: &[MetaDecl], y: Expr) -> Schema {
    step(ms, family(ue(UT, C, local(0))), y, family(r()))
}
fn raw(a: &Authority, ms: &[MetaDecl], x: &Expr) -> Result<Term, String> {
    x.compile(a, ms, 0)
}

struct Auth {
    base: Schema,
    cert: Value,
    instance: upa::Instance,
}
fn issue(a: &Authority, w: &upa::World, c: &World, base: Schema) -> Result<Auth, String> {
    let cert = c.transport(a, &base, &base.transport()?)?;
    let raw = base.compile(a)?;
    assert_eq!(a.check(&raw).unwrap_err(), "TypeMismatch");
    let proof = &cert["proof"]["upa_transport"];
    let beta = &proof["beta_instance"];
    let images: Vec<Term> = decode(&beta["images"])?;
    let i = w.instance(&base.context(a)?, &images, &decode(&beta["conclusion"])?)?;
    assert_eq!(i.transport(a, &i.transport_goal())?, *proof);
    assert_eq!(cert["stock_kernel_accepts"], false);
    assert_eq!(a.check(&i.transport_goal()).unwrap_err(), "TypeMismatch");
    assert_eq!(c.execute(a, &base)?, cert["equation_proof"]);
    Ok(Auth {
        base,
        cert,
        instance: i,
    })
}

// Verify the map from the actual contextual receipt under F and q.
// In the fresh case, q is a new assumption at this particular link.
fn specialize(
    a: &Authority,
    c: &World,
    link: &Auth,
    pred: Expr,
    source: Expr,
    target: Expr,
    evidence: Option<Expr>,
) -> Result<Value, String> {
    let ms = &link.base.metas;
    let mut ctx = link.base.context(a)?;
    let mut images = (0..ms.len() as u32).rev().map(v).collect::<Vec<_>>();
    let mut f = raw(a, ms, &pred)?;
    let mut x = raw(a, ms, &source)?;
    let mut y = raw(a, ms, &target)?;
    let mut ext = ms.clone();
    let q = if let Some(e) = evidence {
        e
    } else {
        ctx.0.push(x.clone());
        ext.push(md(vec![], source.clone()));
        for term in images.iter_mut().chain([&mut f, &mut x, &mut y]) {
            *term = shift(term, 1, 0);
        }
        var(ms.len())
    };
    let proof = &link.cert["proof"]["upa_transport"];
    let ec: DependentContext = decode(&proof["evidence_context"])?;
    let q_term = raw(a, &ext, &q)?;
    images.extend([f, q_term.clone()]);
    let sub = map(a, &ec, &ctx, &images)?;
    let src = subst(&sub, &decode(&proof["source_type"])?);
    let dst = subst(&sub, &decode(&proof["target_type"])?);
    assert_eq!(subst(&sub, &decode(&proof["evidence"])?), q_term);
    let src_eq = a.check(&eq(&ctx, src.clone(), x, u(0)))?;
    let dst_eq = a.check(&eq(&ctx, dst.clone(), y, u(0)))?;
    let checked = a.check(&upa::typed(&ctx, q_term.clone(), src))?;
    let exact = typed(ext.clone(), q.clone(), source);
    let concrete = typed(ext, q, target);
    assert_eq!(exact.context(a)?, ctx);
    assert_eq!(c.execute(a, &exact)?["proof"]["normalized"], json!(checked));
    let attempted = upa::typed(&ctx, q_term, dst);
    assert_eq!(a.check(&attempted).unwrap_err(), "TypeMismatch");
    let stock = c.execute(a, &concrete).unwrap_err();
    assert_eq!(stock, "TypeMismatch");
    let upa_refusal = link.instance.transport(a, &attempted).unwrap_err();
    assert_eq!(
        upa_refusal,
        "transport is not the checked instance consequence"
    );
    let contextual = c.transport(a, &link.base, &concrete).unwrap_err();
    assert_eq!(
        contextual,
        "transport claim is not the contextual equation consequence"
    );
    Ok(
        json!({"map":show(&sub),"source_bridge":src_eq,"target_bridge":dst_eq,
        "source":checked,"specialized_conclusion":attempted,
        "direct_failures":{"stock":stock,"UPA":upa_refusal,"CRP":contextual}}),
    )
}

// A supplied comparison e : EqL(U,r,*) accepts B(r) or m at P.
// Check its type and whether the stock kernel identifies the resulting
// term with v or with the independent h-based implementation.
fn compare(a: &Authority, link: &Auth, ms: &[MetaDecl], via_h: bool) -> Result<Value, String> {
    let OpenJudgment::HasType {
        mut context,
        term,
        ty,
    } = link.instance.transport_goal()
    else {
        unreachable!()
    };
    context.0.push(ty);
    let p = shift(&raw(a, ms, &l(UT, family(local(0))))?, 1, 0);
    let at = shift(&raw(a, ms, &family(C))?, 1, 0);
    let start = shift(&raw(a, ms, &family(r()))?, 1, 0);
    let expected = shift(&raw(a, ms, &var(1))?, 1, 0);
    let mut controls = vec![];
    for z in [b(1, r()), var(3)] {
        let input = shift(&raw(a, ms, &z)?, 1, 0);
        let image = app(app(v(0), p.clone()), input.clone());
        let receipt = app(app(shift(&term, 1, 0), p.clone()), input.clone());
        let checked = a.check(&upa::typed(&context, image.clone(), at.clone()))?;
        let actual = a
            .check(&upa::typed(&context, receipt.clone(), at.clone()))
            .unwrap_err();
        assert_eq!(actual, "TypeMismatch");
        let unchanged = a.check(&eq(&context, receipt, input, start.clone()))?;
        let vs_v = a
            .check(&eq(&context, image.clone(), expected.clone(), at.clone()))
            .unwrap_err();
        assert_eq!(vs_v, "TypeMismatch");
        let vs_h = if via_h {
            let h_term = shift(&raw(a, ms, &ap(h(r()), z))?, 1, 0);
            let err = a
                .check(&eq(&context, image, h_term, at.clone()))
                .unwrap_err();
            assert_eq!(err, "TypeMismatch");
            Some(err)
        } else {
            None
        };
        controls.push(
            json!({"supplied_comparison":checked,"receipt_at_old_type":unchanged,
            "receipt_at_new_type":actual,"against_method":vs_v,"against_section":vs_h}),
        );
    }
    Ok(json!(controls))
}

fn stale(a: &Authority, link: &Auth, pred: &Expr, q: &Expr) -> Result<Value, String> {
    let ms = &link.base.metas;
    let ec: DependentContext = decode(&link.cert["proof"]["upa_transport"]["evidence_context"])?;
    let ctx = link.base.context(a)?;
    let mut images = (0..ms.len() as u32).rev().map(v).collect::<Vec<_>>();
    images.extend([raw(a, ms, pred)?, raw(a, ms, q)?]);
    let reason = map(a, &ec, &ctx, &images)
        .err()
        .ok_or("stale evidence was accepted")?;
    assert_eq!(reason, "Unverified map: Unknown(KernelCouldNotCertify)");
    Ok(json!({"images":images,"status":reason}))
}

// Assemble contextual implication premises explicitly. The CRP checker
// receives them as inputs, not as a built-in rule for cutting receipts.
// Separately give the stock kernel universal transport types as binders.
// Replacing any binder by the archived lambda checks whether it is a
// usable stock implementation of that comparison.
fn chain(
    a: &Authority,
    c: &World,
    links: &[(&Auth, Expr)],
    types: &[Expr],
    q: Expr,
) -> Result<Value, String> {
    assert_eq!(types.len(), links.len() + 1);
    let ms = &links[0].0.base.metas;
    let mut ext = ms.clone();
    let mut result = q.clone();
    let mut steps = vec![];
    let mut stale_maps = vec![];
    let mut ctx = links[0].0.base.context(a)?;
    let mut actual = vec![];
    let mut params = vec![];
    for (i, (link, pred)) in links.iter().enumerate() {
        assert_eq!(&link.base.metas, ms);
        steps.push(specialize(
            a,
            c,
            link,
            pred.clone(),
            types[i].clone(),
            types[i + 1].clone(),
            (i == 0).then(|| q.clone()),
        )?);
        if i > 0 {
            stale_maps.push(stale(a, link, pred, &q)?);
        }
        let e = typed(ms.clone(), q.clone(), types[i + 1].clone());
        assert_eq!(c.execute(a, &e).unwrap_err(), "TypeMismatch");
        ext.push(md(vec![types[i].clone()], types[i + 1].clone()));
        result = m(ms.len() + i, vec![result]);
        let OpenJudgment::HasType { context, term, ty } = link.instance.transport_goal() else {
            unreachable!()
        };
        assert_eq!(context, link.base.context(a)?);
        ctx.0.push(shift(&ty, i as i64, 0));
        actual.push(term);
        params.push(raw(a, ms, pred)?);
    }
    let assumed = typed(ext, result, types.last().unwrap().clone());
    let scoped = c.execute(a, &assumed)?;
    let count = links.len() as i64;
    let end = shift(&raw(a, ms, types.last().unwrap())?, count, 0);
    let mut answers = vec![];
    for mask in 0..(1 << count) {
        let mut proof = shift(&raw(a, ms, &q)?, count, 0);
        for (i, (term, f)) in actual.iter().zip(&params).enumerate() {
            let witness = if mask & (1 << i) == 0 {
                v(count as u32 - i as u32 - 1)
            } else {
                shift(term, count, 0)
            };
            proof = app(app(witness, shift(f, count, 0)), proof);
        }
        let claim = upa::typed(&ctx, proof, end.clone());
        if mask == 0 {
            answers.push(json!({"mask":mask,"stock":a.check(&claim)?}));
        } else {
            let reason = a.check(&claim).unwrap_err();
            assert_eq!(reason, "TypeMismatch");
            answers.push(json!({"mask":mask,"stock":reason}));
        }
    }
    Ok(
        json!({"types":types,"links":steps,"stale_maps":stale_maps,"extra_contextual_premises":scoped,
        "universal_premises_and_replacements":answers}),
    )
}

fn graph(a: &Authority, w: &upa::World, c: &World) -> Result<Value, String> {
    let mut ms = base();
    ms.push(md(vec![UT, family(local(0))], s(0)));
    let start = d(r(), b(1, r()));
    let mid = d(C, b(1, C));
    let end = d(C, var(1));
    let other = d(r(), var(3));
    ms.push(md(vec![], start.clone()));
    ms.push(md(vec![], other.clone()));
    let i = issue(a, w, c, inner(&ms))?;
    let o = issue(a, w, c, outer(&ms, 1))?;
    let aw = issue(a, w, c, first(&ms, b(1, r())))?;
    let am = issue(a, w, c, first(&ms, var(3)))?;
    let graph_pred = l(UT, d(local(0), b(1, local(0))));
    let point_pred = l(family(C), d(C, local(0)));
    let at_r = l(family(r()), d(r(), local(0)));
    let path = chain(
        a,
        c,
        &[(&i, graph_pred.clone()), (&o, point_pred)],
        &[start.clone(), mid.clone(), end.clone()],
        var(5),
    )?;
    let common = specialize(
        a,
        c,
        &aw,
        at_r.clone(),
        d(r(), aw.base.left.clone()),
        start.clone(),
        None,
    )?;
    let independent = specialize(
        a,
        c,
        &am,
        at_r,
        d(r(), am.base.left.clone()),
        other.clone(),
        None,
    )?;
    let mut methods = vec![];
    for e in [b(1, r()), var(3)] {
        let direct = specialize(
            a,
            c,
            &i,
            l(UT, family(local(0))),
            family(r()),
            family(C),
            Some(e.clone()),
        )?;
        methods.push(direct);
    }
    let comparison = compare(a, &i, &ms, false)?;
    let crossed_evidence = stale(a, &i, &graph_pred, &var(6))?;
    let crossed_predicate = stale(a, &i, &l(UT, d(local(0), b(2, local(0)))), &var(5))?;
    let mut controls = vec![];
    // Exchange the method, scrutinee or graph evidence, then attempt
    // to pass the original q to the second link without a new binder.
    for (e, t) in [
        (var(5), d(r(), b(2, r()))),
        (var(5), other.clone()),
        (var(6), start.clone()),
        (var(5), mid.clone()),
        (var(5), end.clone()),
        (var(3), family(C)),
        (var(1), family(r())),
    ] {
        let ask = typed(ms.clone(), e, t);
        let reason = c.execute(a, &ask).unwrap_err();
        assert_eq!(reason, "TypeMismatch");
        controls.push(json!({"query":ask,"stock":reason}));
    }
    let invalid = equation(ms.clone(), b(1, r()), var(1), family(r()));
    let rejection = c.execute(a, &invalid).unwrap_err();
    assert_eq!(rejection, "Unit beta scrutinee is not the constructor");
    // A stronger control has two stock-typed endpoints in P(r).
    let at_same_type = equation(ms.clone(), b(1, r()), var(3), family(r()));
    let same_type_refused = c.execute(a, &at_same_type).unwrap_err();
    assert_eq!(same_type_refused, rejection);
    assert_eq!(
        a.check(&at_same_type.compile(a)?).unwrap_err(),
        "TypeMismatch"
    );
    let graph_object = typed(ms.clone(), graph_pred, p(UT, s(0)));
    let needed = c.execute(a, &graph_object).unwrap_err();
    assert_eq!(needed, "unavailable public rules: [Functions]");
    println!(
        "Four grants: inner and outer receipts checked, graph endpoints matched, crossed methods rejected."
    );
    Ok(
        json!({"inner":i.cert,"outer":o.cert,"A_common":aw.cert,"A_independent":am.cert,
        "A_common_map":common,"A_independent_map":independent,"method_images":methods,
        "graph":path,"concrete_P":comparison,"crossed_evidence":crossed_evidence,
        "crossed_predicate":crossed_predicate,"controls":controls,"direct_outer":rejection,"graph_object":needed}),
    )
}

fn id() -> Expr {
    l(family(C), local(0))
}
fn hp() -> Expr {
    p(family(local(0)), family(C))
}
fn h(x: Expr) -> Expr {
    ue(hp(), id(), x)
}
fn j(x: Expr) -> Expr {
    m(4, vec![x])
}
fn observe(x: Expr, z: Expr) -> Expr {
    j(ap(h(x), z))
}
fn retraction(a: &Authority, w: &upa::World, four: &World, c: &World) -> Result<Value, String> {
    let mut ms = base();
    ms.push(md(vec![family(C)], s(0)));
    let start = observe(r(), b(1, r()));
    let other = observe(r(), var(3));
    let intermediate = observe(C, b(1, C));
    let compared = observe(C, var(1));
    let end = j(var(1));
    let ret = step(&ms, hp(), id(), p(family(C), family(C)));
    let needed = four.transport(a, &ret, &ret.transport()?).unwrap_err();
    assert_eq!(needed, "unavailable public rules: [Functions]");
    ms.push(md(vec![], start.clone()));
    ms.push(md(vec![], other.clone()));
    let i = issue(a, w, c, inner(&ms))?;
    let o = issue(a, w, c, outer(&ms, 1))?;
    let g = issue(a, w, c, step(&ms, hp(), id(), p(family(C), family(C))))?;
    let comparison = compare(a, &i, &ms, true)?;
    let pred1 = l(UT, observe(local(0), b(1, local(0))));
    let pred2 = l(family(C), observe(C, local(0)));
    let pred3 = l(p(family(C), family(C)), j(ap(local(0), var(1))));
    let result = chain(
        a,
        c,
        &[(&i, pred1), (&o, pred2), (&g, pred3)],
        &[start.clone(), intermediate, compared, end.clone()],
        var(5),
    )?;
    let at_r = typed(ms.clone(), ap(h(r()), b(1, r())), family(C));
    let independent = typed(ms.clone(), ap(h(r()), var(3)), family(C));
    let tested = c.execute(a, &at_r)?;
    let method = c.execute(a, &independent)?;
    let wrong_evidence = typed(ms.clone(), var(6), start.clone());
    let crossed = c.execute(a, &wrong_evidence).unwrap_err();
    assert_eq!(crossed, "TypeMismatch");
    let direct = equation(ms.clone(), at_r.left.clone(), var(1), family(C));
    let stock = a.check(&direct.compile(a)?).unwrap_err();
    assert_eq!(stock, "TypeMismatch");
    let reason = c.execute(a, &direct).unwrap_err();
    assert_eq!(reason, "outside registered Unit equation profile");
    let final_goal = typed(ms.clone(), var(5), end);
    assert_eq!(c.execute(a, &final_goal).unwrap_err(), "TypeMismatch");
    println!(
        "Five grants: three-link retraction matched; checked composition with explicit premises only."
    );
    Ok(
        json!({"inner":i.cert,"outer":o.cert,"function_step":g.cert,"route":result,"concrete_P":comparison,
        "four_grants":needed,"common":tested,"independent":method,
        "wrong_evidence":crossed,"direct_stock":stock,"direct_CRP":reason}),
    )
}
