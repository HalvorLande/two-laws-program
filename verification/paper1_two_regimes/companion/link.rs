//! Fixed public goals and paired changes in the original four-grant world.
use super::*;
use Expr::{Unit as STAR, UnitType as U};
use upa::{Authority, lam, v};

fn y() -> Expr {
    m(0, vec![])
}
fn ctx() -> Vec<MetaDecl> {
    vec![md(vec![], U)]
}
fn residual() -> Vec<MetaDecl> {
    vec![md(vec![U, U], U)]
}
fn r(t: Expr, u: Expr) -> Expr {
    ue(U, t, u)
}
fn beta(c: Vec<MetaDecl>, t: Expr) -> Schema {
    equation(c, r(t.clone(), STAR), t, U)
}
fn refute(x: Result<Value, String>, reason: &str) {
    assert_eq!(x.unwrap_err(), reason)
}
fn digest(x: &Value) -> Value {
    json!(Digest::of_domain_bytes(
        "fixed-proof",
        &serde_json::to_vec(x).unwrap()
    ))
}
fn read<T: serde::de::DeserializeOwned>(path: &str) -> Result<T, String> {
    serde_json::from_value(load(Path::new(path))?).map_err(|e| e.to_string())
}

// Before erasure slot 0 is z and slot 1 is S. Afterwards only S remains.
// In the final context slot 0 is a fresh y. No operation in this fragment
// places an argument under a binder.
fn map(e: &Expr, mark: &Expr, op: fn(Expr, Expr) -> Expr) -> Expr {
    let f = |u| map(u, mark, op);
    match e {
        Expr::Unit => STAR,
        Expr::Meta { slot: 0, args } if args.is_empty() => mark.clone(),
        Expr::Meta { args, .. } if args.len() == 2 => op(f(&args[0]), f(&args[1])),
        Expr::UnitElim {
            base, scrutinee, ..
        } => r(f(base), f(scrutinee)),
        _ => panic!("outside panel"),
    }
}
fn pending(a: Expr, b: Expr) -> Expr {
    m(0, vec![a, b])
}
fn fresh(a: Expr, b: Expr) -> Expr {
    r(y(), r(y(), r(a, r(b, r(STAR, y())))))
}

// External decoding of the one-variable body directly to its residual.
// Only the five issued bodies are in the decoder's input contract.
fn decode(t: &Expr) -> Expr {
    let split = |e: &Expr| match e {
        Expr::UnitElim {
            base, scrutinee, ..
        } => (base.as_ref().clone(), scrutinee.as_ref().clone()),
        _ => panic!("missing R"),
    };
    if t == &STAR || *t == r(STAR, y()) {
        return STAR;
    }
    let (a, b) = split(t);
    if a == y() {
        let (tag, u) = split(&b);
        let (l, u) = split(&u);
        let (r0, tail) = split(&u);
        assert_eq!((tag, tail), (y(), r(STAR, y())));
        return pending(decode(&l), decode(&r0));
    }
    // R(*,*) is a deliberate representative of the point.
    assert_eq!((a, b), (STAR, STAR));
    STAR
}

fn proof(a: &Authority, w: &World, base: &Schema) -> Result<Value, String> {
    let t = w.transport(a, base, &base.transport()?)?;
    assert_eq!(t["proof"]["kind"], "authenticated_unit_transport");
    assert_eq!(
        t["equation_proof"]["proof"]["kind"],
        "authenticated_unit_beta"
    );
    Ok(digest(&t))
}

fn issue(a: &Authority) -> Result<(), String> {
    let mut w = World::empty();
    let packet = a.packet()?;
    for rule in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        w.publish(a, &certify(a, rule, &packet)?)?;
    }
    let wire = w.wire();
    let u = m(1, vec![STAR, STAR]);
    let repeated = m(1, vec![u.clone(), u.clone()]);
    let mut anchors = vec![];
    let mut proposals = vec![];
    let mut evidence = vec![];
    for p in [STAR, y(), u, repeated, r(STAR, STAR)] {
        let mut original = ctx();
        original.extend(residual());
        let src = beta(original, p.clone());
        let dst = beta(residual(), map(&p, &STAR, pending));
        let claim = dst.transport()?;
        let check = selector::both(a, &src, &dst, &[Term::Unit, v(0)])?;
        evidence
            .push(json!({"before":proof(a,&w,&src)?,"after":proof(a,&w,&dst)?,"erasure":check}));
        anchors.push((dst, claim));
        let q = map(&p, &r(STAR, y()), fresh);
        w.execute(a, &typed(ctx(), q.clone(), U))?;
        proposals.push(q);
    }
    assert_eq!(w.wire(), wire);
    write(Path::new("four.json"), &wire)?;
    write(Path::new("erasure.json"), &json!(evidence))?;
    // The anchor file is an independent input. It is not part of the World.
    write(Path::new("anchors.json"), &json!(anchors))?;
    write(Path::new("offers.json"), &json!(proposals))
}

fn predicate(e: Expr, c: Expr) -> Schema {
    let mut telescope = ctx();
    telescope.push(md(vec![U], s(0)));
    telescope.push(md(vec![], m(1, vec![e])));
    typed(telescope, m(2, vec![]), m(1, vec![c]))
}

// In the very same telescope d:Q(*) cannot be reused literally at
// Q(y), but the contextual Unit eliminator supplies an inhabitant.
fn alternate(a: &Authority, w: &World) -> Result<Value, String> {
    let mut goal = predicate(STAR, y());
    refute(w.execute(a, &goal), "TypeMismatch");
    let original = goal.clone();
    goal.left = ue(m(1, vec![local(0)]), m(2, vec![]), y());
    assert_eq!((&goal.metas, &goal.ty), (&original.metas, &original.ty));
    let forward = w.execute(a, &goal)?;
    assert_eq!(forward["proof"]["kind"], "native_kernel");

    // Separate extension. In y:U, Q:[U]U0, d:Q(y), eliminate y with
    // motive Q(t) -> Q(*) at the identity base, then apply to d.
    let rev = predicate(y(), STAR);
    refute(w.execute(a, &rev), "TypeMismatch");
    let mut backward = rev.clone();
    let at_point = m(1, vec![STAR]);
    let motive = p(m(1, vec![local(0)]), at_point.clone());
    let base = l(at_point, local(0));
    backward.left = ap(ue(motive, base, y()), m(2, vec![]));
    let missing = "unavailable public rules: [Functions]";
    refute(w.execute(a, &backward), missing);
    let mut five = World::reopen(a, &w.wire())?;
    assert_eq!(
        five.publish(a, &certify(a, Rule::Functions, &a.packet()?)?)?,
        1
    );
    assert_eq!(five.grants.len(), 5);
    refute(five.execute(a, &rev), "TypeMismatch");
    let reverse = five.execute(a, &backward)?;
    assert_eq!(reverse["proof"]["kind"], "native_kernel");
    Ok(
        json!({"literal":original,"reason":"TypeMismatch","alternate":forward,
        "reverse_literal":rev,"reverse_literal_both":"TypeMismatch",
        "reverse_four":missing,"reverse_five":reverse,"grants":five.grants}),
    )
}

const CLAIM: &str = "transport claim is not the contextual equation consequence";

// Hold the independently supplied equation and its evidence telescope
// fixed. Only the prospective answer c moves. Reissuing both obligations
// is a positive control tested separately, not a linkage check.
fn compare(
    a: &Authority,
    w: &World,
    expected: &Schema,
    candidate: &Schema,
    agree: bool,
) -> Result<Value, String> {
    let e = expected.right.clone().unwrap();
    let c = candidate.right.clone().unwrap();
    assert_eq!(e == c, agree);
    let goal = expected.transport()?;
    let mut target = goal.clone();
    target.ty = candidate.transport()?.ty;
    let mut bridge = expected.clone();
    bridge.right = Some(c.clone());
    assert_eq!(bridge.transport()?, target);
    let d = w.execute(a, &predicate(e, c));
    let fixed = w.transport(a, expected, &target);
    let swapped = w.transport(a, candidate, &goal);
    let changed = w.transport(a, &bridge, &target);
    if agree {
        assert_eq!(fixed?, swapped?);
        Ok(json!({"agree":true,"evidence":digest(&d?),"bridge":digest(&changed?)}))
    } else {
        refute(d, "TypeMismatch");
        refute(fixed, CLAIM);
        refute(swapped, CLAIM);
        refute(changed, "TypeMismatch");
        Ok(
            json!({"agree":false,"evidence":"TypeMismatch","fixed":CLAIM,"swapped":CLAIM,"bridge":"TypeMismatch"}),
        )
    }
}

fn check(a: &Authority) -> Result<(), String> {
    let wire = load(Path::new("four.json"))?;
    let w = World::reopen(a, &wire)?;
    assert_eq!(w.grants.len(), 4);
    let anchors: Vec<(Schema, Schema)> = read("anchors.json")?;
    let offers: Vec<Expr> = read("offers.json")?;
    assert_eq!((anchors.len(), offers.len()), (5, 5));
    let mut received = vec![];
    for q in &offers {
        w.execute(a, &typed(ctx(), q.clone(), U))?;
        let b = beta(residual(), decode(q));
        proof(a, &w, &b)?;
        received.push(b);
    }
    for (eq, claim) in &anchors {
        assert_eq!(&eq.transport()?, claim);
        w.transport(a, eq, claim)?;
    }
    // The honest body for R(*,*) decodes to *. Its residual normal form
    // agrees, but the precommitted raw transport schema is different.
    assert_eq!(received[4], received[0]);
    assert_ne!(anchors[4], anchors[0]);
    assert_eq!(anchors[0], anchors[1]);

    let mut rows = vec![];
    type Op = fn(Expr, Expr) -> Expr;
    let ops: [(&str, Op); 4] = [
        ("first", |a, _| a),
        ("second", |_, b| b),
        ("constant", |_, _| y()),
        ("fresh", fresh),
    ];
    for (name, op) in ops {
        let b = op(local(1), local(0)).compile(a, &ctx(), 2)?;
        let body = lam(Term::UnitType, lam(Term::UnitType, b));
        let specialize = |src: &Schema| -> Result<(Schema, Value), String> {
            let t = map(src.right.as_ref().unwrap(), &STAR, op);
            let dst = beta(ctx(), t);
            let checked = selector::both(a, src, &dst, std::slice::from_ref(&body))?;
            let receipt =
                json!({"request":dst,"transport":proof(a,&w,&dst)?,"maps":digest(&checked)});
            Ok((dst, receipt))
        };
        let mut expected = vec![];
        let mut actual = vec![];
        for i in 0..5 {
            expected.push(specialize(&anchors[i].0)?);
            actual.push(specialize(&received[i])?);
        }
        let mut paired = vec![];
        let proj = matches!(name, "first" | "second");
        for (i, j, agree) in [
            (0, 0, true),
            (2, 2, true),
            (0, 1, true),
            (1, 0, true),
            (0, 2, proj),
            (2, 0, proj),
            (2, 3, name != "fresh"),
            (3, 2, name != "fresh"),
            (4, 4, false),
            (4, 0, false),
        ] {
            let verdict = compare(a, &w, &expected[i].0, &actual[j].0, agree)?;
            paired.push(json!({"anchor":i,"offer":j,"result":verdict}));
        }
        rows.push(json!({"request":name,"anchors":expected,"offers":actual,"pairs":paired}));
    }
    // Separate proof of the contraction used by the reader. This step
    // starts with d:Q(R(*,*)), whereas the original base for R(*,*)
    // starts with d:Q(R(R(*,*),*)). Its transport goal cannot be exchanged.
    let contraction = beta(ctx(), STAR);
    let another = beta(ctx(), r(STAR, STAR));
    let jump = predicate(r(STAR, STAR), STAR);
    assert_eq!(jump, contraction.transport()?);
    refute(w.execute(a, &jump), "TypeMismatch");
    let extra = w.transport(a, &contraction, &jump)?;
    refute(w.transport(a, &another, &jump), CLAIM);
    let alt = alternate(a, &w)?;
    assert_eq!(w.wire(), wire);
    write(
        Path::new("link.json"),
        &json!({"tests":rows,"contraction":extra,
        "alternate":alt,"unchanged":true,"identity":identity()}),
    )?;
    println!(
        "Four grants. Five anchors, four late choices, 40 offer comparisons. Fixed and jointly reissued goals checked."
    );
    Ok(())
}

// The open term has no old mark. Give S the constant value y while
// retaining both Q and its evidence variable in the same typed map.
fn tied(a: &Authority, w: &World) -> Result<(), String> {
    use pen_semantic_audit::{AuditDecision, verify_typed_simultaneous_substitution_v1};
    let u = pending(STAR, STAR);
    let target = pending(u.clone(), u.clone());
    let mut telescope = residual();
    telescope.push(md(vec![U], s(0)));
    telescope.push(md(vec![], m(1, vec![u.clone()])));
    let d = m(2, vec![]);
    let mut open = typed(telescope, d.clone(), m(1, vec![target]));
    refute(w.execute(a, &open), "TypeMismatch");
    open.left = ue(m(1, vec![pending(local(0), local(0))]), d.clone(), u);
    let p = w.execute(a, &open)?;
    let literal = predicate(y(), y());
    let q = w.execute(a, &literal)?;
    let mut carried = literal.clone();
    carried.left = ue(m(1, vec![y()]), d, y());
    let r = w.execute(a, &carried)?;
    assert_ne!(
        r["proof"]["normalized"]["term"],
        q["proof"]["normalized"]["term"]
    );
    let ctx = literal.context(a)?;
    let assignment = [lam(Term::UnitType, lam(Term::UnitType, v(4))), v(1), v(0)];
    let change = match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &open.context(a)?,
        &ctx,
        &assignment,
    ) {
        AuditDecision::Proven(s) => s,
        other => return Err(format!("Unverified tie specialization: {other:?}")),
    };
    let image = |t: &Term| change.apply(t).ok_or("Missing typed image");
    let OpenJudgment::HasType { term, ty, .. } = open.compile(a)? else {
        unreachable!()
    };
    let OpenJudgment::HasType {
        term: result,
        ty: goal,
        ..
    } = carried.compile(a)?
    else {
        unreachable!()
    };
    let normal_ty = a.check(&upa::eq(&ctx, image(&ty)?, goal.clone(), upa::u(0)))?;
    let normal_image = a.check(&upa::eq(&ctx, image(&term)?, result.clone(), goal.clone()))?;
    assert_eq!(image(&v(0))?, v(0));
    let refused = a.check(&upa::eq(&ctx, result, v(0), goal)).unwrap_err();
    assert_eq!(refused, "TypeMismatch");
    write(
        Path::new("tie.json"),
        &json!({"open":p,"literal_open":"TypeMismatch",
        "assignment":assignment,"map":change.digest(),"carried":r,"literal":q,
        "target_check":normal_ty,"image_check":normal_image,"stock_equality":refused}),
    )
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    match std::env::args().nth(1).as_deref() {
        Some("issue") => issue(&a),
        Some("check") => {
            check(&a)?;
            let four = World::reopen(&a, &load(Path::new("four.json"))?)?;
            tied(&a, &four)
        }
        _ => Err("Expected issue or check".into()),
    }
}
