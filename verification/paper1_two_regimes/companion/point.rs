//! Audit open Unit clients in the pinned CRP-1 public grammar.
//! The only changes of public state are replayed CRP publications.
//! Matching images of a transport derivation is a diagnostic. It
//! never installs a mixed conversion in the stock kernel.
use super::*;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Map,
    verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, v};

fn var(i: usize) -> Expr {
    m(i, vec![])
}

fn fiber(t: Expr) -> Expr {
    m(0, vec![t])
}

fn h(t: Expr) -> Expr {
    ue(Expr::UnitType, Expr::Unit, t)
}

fn w(t: Expr) -> Expr {
    ue(fiber(local(0)), var(1), t)
}

fn map(a: &Authority, src: &Schema, dst: &Schema, images: &[Term]) -> Result<Map, String> {
    match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &src.context(a)?,
        &dst.context(a)?,
        images,
    ) {
        AuditDecision::Proven(s) => Ok(s),
        other => Err(format!("Unknown substitution: {other:?}")),
    }
}

// Check action on a typing claim literally, including its result type.
fn exact(a: &Authority, src: &Schema, dst: &Schema, images: &[Term]) -> Result<Value, String> {
    let sub = map(a, src, dst, images)?;
    let OpenJudgment::HasType { term, ty, .. } = src.compile(a)? else {
        return Err("Expected a typing claim".into());
    };
    let tm = sub.apply(&term).ok_or("invalid term image")?;
    let target = sub.apply(&ty).ok_or("invalid type image")?;
    assert_eq!(
        upa::typed(sub.target_context(), tm, target),
        dst.compile(a)?
    );
    Ok(json!({"images":images, "digest":sub.digest()}))
}

fn proof(wld: &World, a: &Authority, eq: &Schema) -> Result<Value, String> {
    let beta = wld.execute(a, eq)?;
    let transport = wld.transport(a, eq, &eq.transport()?)?;
    assert_eq!(beta, transport["equation_proof"]);
    assert_eq!(
        beta["proof"]["instance"],
        transport["proof"]["upa_transport"]["beta_instance"]
    );
    Ok(transport)
}

fn mismatch(wld: &World, a: &Authority, bad: &Schema) -> Result<Value, String> {
    let j = bad.compile(a)?;
    let raw = a.check(&j).unwrap_err();
    let refused = wld.execute(a, bad).unwrap_err();
    assert_eq!(raw, "TypeMismatch");
    assert_eq!(refused, raw);
    Ok(json!({"claim":j,"error":refused}))
}

// Γ = (P:Unit => U0, b:P(*), x:Unit). Obtain all three client
// invocations by checked substitution from the actual registered use.
// The extra contextual premise K has no public object Pi constructor.
fn clients(wld: &World, a: &Authority) -> Result<Value, String> {
    let registered = schemas(Rule::UnitElimination);
    let use_ = &registered[0].1;
    let beta = &registered[1].1;
    let ctx = use_.metas.clone();
    assert_eq!(use_, &typed(ctx.clone(), w(var(2)), fiber(var(2))));
    let promised = proof(wld, a, beta)?;
    let mut continuation = ctx.clone();
    continuation.push(md(vec![Expr::UnitType, fiber(local(0))], Expr::UnitType));
    let mut good = vec![];
    let mut crossed = vec![];
    let indices = [var(2), Expr::Unit, h(var(2))];
    for (i, z) in indices.iter().enumerate() {
        let call = typed(ctx.clone(), w(z.clone()), fiber(z.clone()));
        let run = wld.execute(a, &call)?;
        let images = [v(2), v(1), z.compile(a, &ctx, 0)?];
        let incoming = exact(a, use_, &call, &images)?;
        let result = |index: Expr| {
            typed(
                continuation.clone(),
                m(3, vec![index, w(z.clone())]),
                Expr::UnitType,
            )
        };
        let invoke = result(z.clone());
        let test = wld.execute(a, &invoke)?;
        let reified = invoke.reify_family(3)?;
        assert_eq!(reified.compile(a)?, invoke.compile(a)?);
        let control = deny("object-level continuation", wld.execute(a, &reified));
        assert_eq!(control["reason"], "unavailable public rules: [Functions]");
        for (j, t) in indices.iter().enumerate() {
            if i == j {
                continue;
            }
            let change = typed(ctx.clone(), w(z.clone()), fiber(t.clone()));
            let retype = mismatch(wld, a, &change)?;
            let apply = mismatch(wld, a, &result(t.clone()))?;
            crossed.push(json!({"from":i,"to":j,"retype":retype,"apply":apply}));
        }
        // Restrict x to the point. For h(x) this leaves h(*) syntactically,
        // so the right target needs the separate authenticated computation.
        let at = if i == 2 { h(Expr::Unit) } else { Expr::Unit };
        let restricted = typed(beta.metas.clone(), w(at.clone()), fiber(at));
        let collapse = exact(a, &call, &restricted, &[v(1), v(0), Term::Unit])?;
        let at_point = wld.execute(a, &restricted)?;
        good.push(json!({"use":run,"image":incoming,"continuation":test,
            "point_image":collapse,"restricted":at_point,"reified":control}));
    }
    assert_eq!(good[0]["restricted"], good[1]["restricted"]);
    assert_ne!(good[0]["restricted"], good[2]["restricted"]);
    assert_eq!(crossed.len(), 6);
    Ok(json!({"registered_computation":promised,"indices":indices,
        "checks":good,"crossed":crossed}))
}

// The very same value v is kept at the input. At a constructor
// application, stock refusal coexists with genuine CRP-1 conversion.
// At the open variable neither entry point certifies this conversion.
fn replacement(wld: &World, a: &Authority) -> Result<Value, String> {
    let point = equation(vec![], h(Expr::Unit), Expr::Unit, Expr::UnitType);
    let move_point = point.transport()?;
    let accepted = proof(wld, a, &point)?;
    let stock = mismatch(wld, a, &move_point)?;
    let mut trials = vec![];
    let x = var(0);
    for (left, right) in [
        (x.clone(), Expr::Unit),
        (h(x.clone()), Expr::Unit),
        (h(x.clone()), x),
    ] {
        let open = equation(
            vec![md(vec![], Expr::UnitType)],
            left,
            right,
            Expr::UnitType,
        );
        let goal = open.transport()?;
        let source = typed(
            goal.metas.clone(),
            goal.left.clone(),
            m(1, vec![open.left.clone()]),
        );
        let source_ok = wld.execute(a, &source)?;
        let raw = mismatch(wld, a, &goal)?;
        let refused = wld.transport(a, &open, &goal).unwrap_err();
        let denied = wld.execute(a, &open).unwrap_err();
        assert_eq!(refused, denied);
        if trials.is_empty() {
            assert_eq!(refused, "TypeMismatch");
        } else {
            assert_eq!(refused, "Unit beta scrutinee is not the constructor");
        }
        trials.push(
            json!({"equation":open,"typed_source":source_ok,"unchanged_evidence":raw,
            "transport_error":refused}),
        );
    }
    // Instantiate the exact transport body v : P(h(*)) |- v : P(*)
    // at P and the checked value w(h(*)). This identifies the required
    // claim but does not assert an additional CRP specialization rule.
    let c = unit_beta().metas;
    let same_term = typed(c.clone(), w(h(Expr::Unit)), fiber(Expr::Unit));
    let source = typed(c, w(h(Expr::Unit)), fiber(h(Expr::Unit)));
    let source_ok = wld.execute(a, &source)?;
    let body = exact(
        a,
        &move_point,
        &same_term,
        &[v(1), same_term.left.compile(a, &same_term.metas, 0)?],
    )?;
    let stock_specialized = mismatch(wld, a, &same_term)?;
    Ok(json!({"point":accepted,"stock_without_transport":stock,
        "open":trials,"source":source_ok,"transport_image":body,"stock_image":stock_specialized}))
}

// The motive t |-> P(t) -> P(*) is small. Its public expression uses
// Functions. The generated answer in the other fiber changes the term.
fn movement(weak: &World, strong: &World, a: &Authority) -> Result<Value, String> {
    let p_ = md(vec![Expr::UnitType], s(0));
    let x_ = md(vec![], Expr::UnitType);
    let x = var(1);
    let ctx = vec![p_.clone(), x_.clone(), md(vec![], fiber(x.clone()))];
    let evidence = var(2);
    let start = typed(ctx.clone(), evidence.clone(), fiber(x.clone()));
    let input = weak.execute(a, &start)?;
    let family = p(fiber(local(0)), fiber(Expr::Unit));
    let id = l(fiber(Expr::Unit), local(0));
    let go = |z| ue(family.clone(), id.clone(), z);
    let back = ap(go(x.clone()), evidence.clone());
    let backward = typed(ctx.clone(), back.clone(), fiber(Expr::Unit));
    let next = typed(
        ctx.clone(),
        ue(fiber(local(0)), back.clone(), h(x.clone())),
        fiber(h(x.clone())),
    );
    let primitive = typed(
        ctx.clone(),
        go(x.clone()),
        p(fiber(x.clone()), fiber(Expr::Unit)),
    );
    let mut results = vec![];
    for request in [primitive, backward, next] {
        let denied = weak.execute(a, &request).unwrap_err();
        assert_eq!(denied, "unavailable public rules: [Functions]");
        let enabled = strong.execute(a, &request)?;
        results.push(json!({"denied":denied,"enabled":enabled}));
    }
    let mut unchanged = vec![];
    for target in [Expr::Unit, h(x)] {
        let crossed = typed(ctx.clone(), evidence.clone(), fiber(target));
        let pre = mismatch(weak, a, &crossed)?;
        let post = mismatch(strong, a, &crossed)?;
        assert_eq!(pre, post);
        unchanged.push(pre);
    }
    let beta = equation(
        vec![p_],
        go(Expr::Unit),
        id.clone(),
        p(fiber(Expr::Unit), fiber(Expr::Unit)),
    );
    let equation = proof(strong, a, &beta)?;
    let point_denied = weak.execute(a, &beta).unwrap_err();
    assert_eq!(point_denied, "unavailable public rules: [Functions]");
    Ok(json!({"input":input,"routes":results,"unchanged":unchanged,
        "carrier_beta":equation,"denied_at_point":point_denied}))
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let packet = a.packet()?;
    let mut common = World::empty();
    for r in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert_eq!(common.publish(&a, &certify(&a, r, &packet)?)?, 1);
    }
    write(Path::new("point-boundary.json"), &common.wire())?;
    let weak = World::reopen(&a, &load(Path::new("point-boundary.json"))?)?;
    assert_eq!(weak.wire(), common.wire());
    assert_eq!(weak.next(), vec![Rule::Functions, Rule::Sums]);
    let panel = clients(&weak, &a)?;
    let conversions = replacement(&weak, &a)?;
    assert_eq!(
        common.publish(&a, &certify(&a, Rule::Functions, &packet)?)?,
        1
    );
    let strong = World::reopen(&a, &common.wire())?;
    assert_eq!(strong.next(), vec![Rule::Sums]);
    let moves = movement(&weak, &strong, &a)?;
    let digest = |v: &Value| Digest::of_domain_bytes("point", &serde_json::to_vec(v).unwrap());
    write(
        Path::new("point.json"),
        &json!({"profile":"CRP-1/open-unit",
        "identity":identity(),"weak_grants":weak.grants,"strong_grants":strong.grants,
        "weak_boundary":digest(&weak.wire()),"strong_boundary":digest(&strong.wire()),
        "clients":panel,"conversion":conversions,"movement":moves}),
    )?;
    println!(
        "Three registered Unit use instances pass. All six crossed result types and six crossed continuations fail stock typing."
    );
    println!(
        "The constructor comparison transports evidence. The three open comparisons lack that certificate."
    );
    println!(
        "Adding only Functions enables the small reverse and composite clients without retyping the unchanged evidence."
    );
    Ok(())
}
