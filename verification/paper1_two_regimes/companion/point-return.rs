//! Open return at a free index. Distinguish a contextual assumption from
//! its implementation and check the public support of each presentation.
use super::*;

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
            let mut extended = World::reopen(&a, &old["CRP"])?;
            let modules = load(Path::new("docs/open_s0/pen_contextual_rules/result.json"))?;
            let mut early = World::empty();
            for rule in &modules["modules"].as_array().unwrap()[..3] {
                assert_eq!(early.publish(&a, rule)?, 1);
            }
            let three = World::reopen(&a, &early.wire())?;
            let rule = &modules["modules"][4];
            assert_eq!(rule["rule"], json!(Rule::Functions));
            assert_eq!(extended.publish(&a, rule)?, 1);
            let five = World::reopen(&a, &extended.wire())?;
            let result = probe(&a, &upa, &three, &four, &five)?;
            assert_eq!(three.wire(), early.wire());
            assert_eq!(upa.wire(), old["UPA"]);
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(five.wire(), extended.wire());
            write(Path::new("point-return.json"), &result)
        }
        _ => Err("expected issue or replay".into()),
    }
}

fn var(i: usize) -> Expr {
    m(i, vec![])
}
fn h(x: Expr) -> Expr {
    ue(p(family(local(0)), family(C)), l(family(C), local(0)), x)
}
fn needs_functions(a: &Authority, four: &World, five: &World, s: &Schema) -> Result<Value, String> {
    let refusal = four.execute(a, s).unwrap_err();
    assert_eq!(refusal, "unavailable public rules: [Functions]");
    let success = five.execute(a, s)?;
    assert_eq!(
        success["proof"]["normalized"],
        json!(a.check(&s.compile(a)?)?)
    );
    Ok(json!({"four":refusal,"five":success}))
}

fn probe(
    a: &Authority,
    upa: &upa::World,
    three: &World,
    four: &World,
    five: &World,
) -> Result<Value, String> {
    assert_eq!(three.grants.len(), 3);
    assert_eq!(four.grants.len(), 4);
    assert_eq!(five.grants.len(), 5);
    let pred = md(vec![UT], s(0));
    let x = md(vec![], UT);
    let k = md(vec![UT, family(local(0))], family(C));

    // No seed at the point. The same evidence is usable at the point after
    // restricting x to the constructor, but fails the original free query.
    let open = vec![pred.clone(), x.clone(), md(vec![], family(var(1)))];
    let input = typed(open.clone(), var(2), family(var(1)));
    let given = four.execute(a, &input)?;
    let back = typed(open.clone(), var(2), family(C));
    let refused = four.execute(a, &back).unwrap_err();
    assert_eq!(refused, "TypeMismatch");
    let free = equation(open.clone(), var(1), C, UT);
    assert_eq!(four.execute(a, &free).unwrap_err(), "TypeMismatch");
    let fixed = typed(vec![pred.clone(), md(vec![], family(C))], var(1), family(C));
    let point = map(a, &back.context(a)?, &fixed.context(a)?, &[v(1), PT, v(0)])?;
    assert_eq!(apply(&point, &back.compile(a)?), fixed.compile(a)?);
    let at_point = four.execute(a, &fixed)?;

    // K is declared before x and m and takes both as explicit arguments.
    let with_k = vec![pred.clone(), k, x, md(vec![], family(var(2)))];
    let call = typed(with_k, m(1, vec![var(2), var(3)]), family(C));
    let supplied = four.execute(a, &call)?;
    assert_eq!(three.grants, call.support());
    assert_eq!(three.execute(a, &call)?, supplied);
    let object = call.reify_family(1)?;
    let raw = call.compile(a)?;
    assert_eq!(raw, object.compile(a)?);
    let reified = needs_functions(a, four, five, &object)?;
    let mut partial = call.clone();
    partial.left = m(1, vec![var(2)]);
    let arity = four.execute(a, &partial).unwrap_err();
    assert_eq!(arity, "wrong contextual metavariable arity");

    // Discharge K in the prefix P alone. Lift this assignment twice, so
    // there is no opportunity to inspect the eventual choice of x or m.
    let src = DependentContext(call.context(a)?.0[..2].to_vec());
    let dst = DependentContext(src.0[..1].to_vec());
    let implementation = typed(
        vec![pred],
        l(UT, h(local(0))),
        p(UT, p(family(local(0)), family(C))),
    );
    let expanded = implementation.compile(a)?;
    assert_eq!(implementation.context(a)?, dst);
    let (term, ty) = parts(&expanded);
    assert_eq!(*ty, src.0[1]);
    let prefix = map(a, &src, &dst, &[v(0), term.clone()])?;
    let over_x = lift(a, &prefix, &U)?;
    let over_m = lift(a, &over_x, &app(v(2), v(0)))?;
    assert_eq!(*over_m.source_context(), call.context(a)?);
    assert_eq!(*over_m.target_context(), back.context(a)?);
    let installed = apply(&over_m, &raw);
    let checked = upa.use_term(&installed)?;
    let direct = typed(open, ap(h(var(1)), var(2)), family(C));
    assert_eq!(checked, a.check(&direct.compile(a)?)?);
    let visible = needs_functions(a, four, five, &direct)?;
    let stored = needs_functions(a, four, five, &implementation)?;

    // The map checker reports Unknown on the attempted projection.
    // Query its typing goal directly to obtain the precise rejection.
    let proj = lam(U, lam(app(v(1), v(0)), v(0)));
    let bad = upa::typed(&dst, proj.clone(), ty.clone());
    assert_eq!(a.check(&bad).unwrap_err(), "TypeMismatch");
    let status = map(a, &src, &dst, &[v(0), proj])
        .err()
        .ok_or("projection accepted")?;
    assert_eq!(status, "Unverified map: Unknown(KernelCouldNotCertify)");
    println!(
        "Free evidence fails at the point. Its constructor restriction and the supplied K call check."
    );
    println!(
        "The backend discharges K before x and m. Reification, implementation and the direct call require Functions in CRP."
    );
    Ok(json!({
        "given":given, "free":{"query":back,"error":refused,"equation":free,"equation_error":"TypeMismatch"},
        "point":{"substitution":show(&point),"result":at_point},
        "contextual":supplied, "also_checked_with":three.grants, "partial":arity, "reified":reified,
        "discharge":{"prefix":show(&prefix),"lifted":show(&over_m),"image":installed,"UPA":checked},
        "direct":visible, "implementation":stored,
        "projection":{"query":bad,"error":"TypeMismatch","map":status}
    }))
}
