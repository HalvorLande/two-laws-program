//! Binary contextual premises, the actual registered Unit beta and transport.
//! Public calls take whole schemas. The driver supplies projection images to
//! the backend substitution checker and compares with fresh public calls.
use super::*;
use pen_semantic_audit::{
    compose_typed_substitutions_v1, verify_typed_simultaneous_substitution_v1, AuditDecision,
    TypedSimultaneousSubstitutionV1 as Sub,
};
use upa::{lam, v, Authority};

// z : Unit and S_i : [Unit, Unit] Unit. A leaf is the point or z.
// The first selector consumes the low bit of an assignment.
fn request(n: usize, row: usize) -> Schema {
    fn seed(n: usize, row: usize, i: usize, prefix: usize) -> Expr {
        if i == n {
            return if row >> prefix & 1 == 0 {
                Expr::Unit
            } else {
                m(0, vec![])
            };
        }
        m(
            i + 1,
            vec![
                seed(n, row, i + 1, prefix),
                seed(n, row, i + 1, prefix | (1 << i)),
            ],
        )
    }
    let mut ctx = vec![md(vec![], Expr::UnitType)];
    ctx.extend(vec![
        md(vec![Expr::UnitType, Expr::UnitType], Expr::UnitType);
        n
    ]);
    let b = seed(n, row, 0, 0);
    equation(
        ctx,
        ue(Expr::UnitType, b.clone(), Expr::Unit),
        b,
        Expr::UnitType,
    )
}

fn issue(w: &World, a: &Authority, eq: &Schema) -> Result<Value, String> {
    let t = w.transport(a, eq, &eq.transport()?)?;
    assert_eq!(t["proof"]["kind"], "authenticated_unit_transport");
    let proof = &t["equation_proof"];
    assert_eq!(proof["proof"]["kind"], "authenticated_unit_beta");
    assert_eq!(
        proof["proof"]["instance"],
        t["proof"]["upa_transport"]["beta_instance"]
    );
    assert_eq!(
        proof["executed_result"],
        json!(eq.right.as_ref().unwrap().compile(a, &eq.metas, 0)?)
    );
    assert!(!eq.support().contains(&Rule::Functions));
    assert!(!eq.transport()?.support().contains(&Rule::Functions));
    Ok(t)
}

// Images of a binary contextual premise in the backend. Bound indices
// 0 and 1 are its arguments. Index 2 in the open target refers to z.
fn projection(right: bool) -> Term {
    lam(
        Term::UnitType,
        lam(Term::UnitType, v(if right { 0 } else { 1 })),
    )
}

fn specialize(
    a: &Authority,
    generic: &Schema,
    target: &Schema,
    assignment: &[Term],
    transport: bool,
) -> Result<(Sub, Value), String> {
    let images = if transport {
        let mut lifted: Vec<_> = assignment
            .iter()
            .map(|t| pen_m1_open::shift(t, 2, 0))
            .collect();
        lifted.extend([v(1), v(0)]); // keep Q and its original evidence
        lifted
    } else {
        assignment.to_vec()
    };
    let claims = if transport {
        (generic.transport()?, target.transport()?)
    } else {
        (generic.clone(), target.clone())
    };
    let (src, dst) = claims;
    let ctx = dst.context(a)?;
    let s = match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &src.context(a)?,
        &ctx,
        &images,
    ) {
        AuditDecision::Proven(s) => s,
        other => return Err(format!("Unverified substitution: {other:?}")),
    };
    let image = |t: &Term| s.apply(t).ok_or("Missing substitution image");
    let mut comparisons = vec![];
    match (src.compile(a)?, dst.compile(a)?) {
        (
            OpenJudgment::DefinitionallyEqual {
                left, right, ty, ..
            },
            OpenJudgment::DefinitionallyEqual {
                left: l,
                right: r,
                ty: t,
                ..
            },
        ) => {
            // Compare images of corresponding sides only. The actual Unit
            // equation above is authenticated by CRP, never by raw equality.
            comparisons.push(a.check(&upa::eq(&ctx, image(&ty)?, t.clone(), upa::u(0)))?);
            comparisons.push(a.check(&upa::eq(&ctx, image(&left)?, l, t.clone()))?);
            comparisons.push(a.check(&upa::eq(&ctx, image(&right)?, r, t))?);
        }
        (OpenJudgment::HasType { term, ty, .. }, OpenJudgment::HasType { term: t, ty: u, .. }) => {
            // In the target evidence context the term has the SOURCE type.
            // Preserve the variable literally and compare the public targets.
            assert_eq!(image(&term)?, t);
            comparisons.push(a.check(&upa::eq(&ctx, image(&ty)?, u, upa::u(0)))?);
        }
        _ => return Err("Changed judgment kind".into()),
    }
    let log = json!({"images":images, "substitution":s.digest(), "normalized":comparisons});
    Ok((s, log))
}

struct Check {
    maps: [Sub; 2],
    receipt: Value,
}

fn check(a: &Authority, src: &Schema, dst: &Schema, images: &[Term]) -> Result<Check, String> {
    let (f, beta) = specialize(a, src, dst, images, false)?;
    let (g, transport) = specialize(a, src, dst, images, true)?;
    Ok(Check {
        maps: [f, g],
        receipt: json!({"beta":beta,"transport":transport}),
    })
}

// At two selectors, fix just the first projection, leaving the second
// as a contextual variable. The panel already checks every one-selector
// residual publicly. Compare BOTH typed composites with direct delivery.
fn staged(a: &Authority, row: usize, x: usize, direct: &Check) -> Result<Value, String> {
    let b = x & 1;
    let residual = (row >> b & 1) | ((row >> (b + 2) & 1) << 1);
    let middle = request(1, residual);
    let first = check(
        a,
        &request(2, row),
        &middle,
        &[v(1), projection(b == 1), v(0)],
    )?;
    let second = check(
        a,
        &middle,
        &request(0, row >> x & 1),
        &[v(0), projection(x & 2 == 2)],
    )?;
    for i in 0..2 {
        match compose_typed_substitutions_v1(
            a.b.kernel(),
            a.signature(),
            &first.maps[i],
            &second.maps[i],
        ) {
            AuditDecision::Proven(s) => assert_eq!(s, direct.maps[i]),
            other => return Err(format!("Unverified composition: {other:?}")),
        }
    }
    Ok(json!({"residual_table":residual,"first":first.receipt,"second":second.receipt}))
}

fn controls(a: &Authority, w: &World) -> Result<Value, String> {
    let point = request(0, 0);
    let open = request(0, 1);
    let split = request(1, 0); // S(*, *)
    let mut plain = point.clone();
    plain.metas = split.metas.clone(); // same telescope, S unused
    let plain_proof = issue(w, a, &plain)?;
    let split_proof = issue(w, a, &split)?;
    let constant_z = lam(Term::UnitType, lam(Term::UnitType, v(2)));
    let mut trials = vec![];
    for (name, body) in [
        ("first", projection(false)),
        ("second", projection(true)),
        ("constant_z", constant_z),
    ] {
        let images = [v(0), body];
        let u = check(a, &plain, &point, &images)?.receipt;
        let dst = if name == "constant_z" { &open } else { &point };
        let v = check(a, &split, dst, &images)?.receipt;
        for part in ["beta", "transport"] {
            assert_eq!(
                u[part]["normalized"] == v[part]["normalized"],
                name != "constant_z"
            );
        }
        trials.push(json!({"choice":name, "plain":u, "split":v}));
    }

    // Substitute the point for z. The two source judgments then share
    // even their transport target, though Q and the evidence stay open.
    let mut closed = point.clone();
    closed.metas.clear();
    let proof = issue(w, a, &closed)?;
    let left = check(a, &point, &closed, &[Term::Unit])?.receipt;
    let right = check(a, &open, &closed, &[Term::Unit])?.receipt;
    for part in ["beta", "transport"] {
        assert_eq!(left[part]["normalized"], right[part]["normalized"]);
    }
    Ok(
        json!({"plain":plain_proof,"split":split_proof,"selector_trials":trials,
        "at_point":{"proof":proof,"left":left,"right":right}}),
    )
}

// R(a,b) eliminates b into constant Unit with base a. In these open
// terms the inner scrutinee is always the same variable z, never *.
fn nest(left: Expr, right: Expr) -> Expr {
    ue(
        Expr::UnitType,
        left,
        ue(Expr::UnitType, right, m(0, vec![])),
    )
}

fn tagged(i: usize, left: Expr, right: Expr) -> Expr {
    let tag = (0..i).fold(Expr::Unit, |t, _| nest(Expr::Unit, t));
    nest(tag, nest(left, right))
}

fn beta(ctx: Vec<MetaDecl>, b: Expr) -> Schema {
    equation(
        ctx,
        ue(Expr::UnitType, b.clone(), Expr::Unit),
        b,
        Expr::UnitType,
    )
}

// Compare outputs in exactly (z,Q), independent of the evidence binders.
// First check that each type is well formed and already normal there.
fn compare_targets(a: &Authority, l: &Schema, r: &Schema) -> Result<Value, String> {
    assert_eq!(l.metas, r.metas);
    let mut ctx = l.context(a)?;
    ctx.0.push(upa::pi(Term::UnitType, upa::u(0)));
    let target = |s: &Schema| -> Result<Term, String> {
        let b = s.right.as_ref().unwrap().compile(a, &s.metas, 0)?;
        let ty = upa::app(v(0), pen_m1_open::shift(&b, 1, 0));
        let j = OpenJudgment::TypeFormation {
            context: ctx.clone(),
            term: ty.clone(),
        };
        assert_eq!(a.check(&j)?, j);
        Ok(ty)
    };
    let left = target(l)?;
    let right = target(r)?;
    let crossed = deny(
        "different tagged indices",
        a.check(&upa::eq(&ctx, left.clone(), right.clone(), upa::u(0))),
    );
    assert_eq!(crossed["reason"], "TypeMismatch");
    Ok(json!({"common":ctx,"left":left,"right":right,"comparison":crossed}))
}

fn richer(a: &Authority, w: &World) -> Result<Value, String> {
    let u = request(1, 2); // S(*,z)
    let b = u.right.clone().unwrap();
    let doubled = beta(u.metas.clone(), m(1, vec![b.clone(), b])); // S(u,u)
    let left = issue(w, a, &u)?;
    let right = issue(w, a, &doubled)?;
    let mut ties = vec![];
    for (name, body, bit) in [
        ("first", projection(false), 0),
        ("second", projection(true), 1),
        (
            "constant_point",
            lam(Term::UnitType, lam(Term::UnitType, Term::Unit)),
            0,
        ),
        (
            "constant_z",
            lam(Term::UnitType, lam(Term::UnitType, v(2))),
            1,
        ),
    ] {
        let images = [v(0), body];
        let dst = request(0, bit);
        let l = check(a, &u, &dst, &images)?.receipt;
        let r = check(a, &doubled, &dst, &images)?.receipt;
        for part in ["beta", "transport"] {
            assert_eq!(l[part]["normalized"], r[part]["normalized"]);
        }
        ties.push(json!({"body":name, "left":l, "right":r}));
    }
    let z = request(0, 0).metas;
    let mut separate = vec![];
    for i in 0..=1 {
        // Publicly type the body in (z,a,b). Its compiled term is
        // exactly the contextual body with two local binders over z.
        let body = typed(
            vec![md(vec![], Expr::UnitType); 3],
            tagged(i, m(1, vec![]), m(2, vec![])),
            Expr::UnitType,
        );
        assert!(body.support().contains(&Rule::UnitElimination));
        assert!(!body.support().contains(&Rule::Functions));
        let public = w.execute(a, &body)?;
        let term = tagged(i, local(1), local(0)).compile(a, &z, 2)?;
        assert_eq!(body.left.compile(a, &body.metas, 0)?, term);
        let images = [v(0), lam(Term::UnitType, lam(Term::UnitType, term))];
        let p = tagged(i, Expr::Unit, m(0, vec![]));
        let l = beta(z.clone(), p.clone());
        let r = beta(z.clone(), tagged(i, p.clone(), p));
        let l_proof = issue(w, a, &l)?;
        let r_proof = issue(w, a, &r)?;
        // Can the actual equation entry point distinguish the pair
        // when the caller supplies an endpoint, without reading a result?
        let mut challenges = vec![];
        for (src, other, proof) in [(&l, &r, &l_proof), (&r, &l, &r_proof)] {
            let matched = w.execute(a, src)?;
            assert_eq!(matched, proof["equation_proof"]);
            let mut crossed = src.clone();
            crossed.right = other.right.clone();
            let refusal = deny("crossed beta endpoint", w.execute(a, &crossed));
            assert_eq!(refusal["reason"], "TypeMismatch");
            challenges.push(
                json!({"matched":matched["proof"]["kind"],"crossed":crossed,"refusal":refusal}),
            );
        }
        let l_image = check(a, &u, &l, &images)?.receipt;
        let r_image = check(a, &doubled, &r, &images)?.receipt;
        for (proof, image) in [(&l_proof, &l_image), (&r_proof, &r_image)] {
            assert_eq!(
                image["beta"]["normalized"][2]["left"],
                proof["equation_proof"]["executed_result"]
            );
            assert_eq!(
                image["transport"]["normalized"][0]["left"],
                proof["proof"]["normalized_public_target"]["term"]
            );
        }
        let types = compare_targets(a, &l, &r)?;
        separate.push(
            json!({"tag":i, "body":public, "left_proof":l_proof, "right_proof":r_proof,
            "left":l_image, "right":r_image, "targets":types, "challenges":challenges}),
        );
    }
    Ok(json!({"left":left, "right":right, "ties":ties, "separations":separate}))
}

// Private decoding for the panel grammar only. The received term uses
// de Bruijn indices in (z,S_1,...,S_n). No table index is available.
fn recover(t: &Term, n: u32) -> Result<Expr, String> {
    match t {
        Term::Unit => Ok(Expr::Unit),
        Term::Var { index } if *index == n => Ok(m(0, vec![])),
        Term::Apply {
            function,
            argument: r,
        } => {
            let Term::Apply {
                function: f,
                argument: l,
            } = &**function
            else {
                return Err("Expected a binary premise".into());
            };
            let Term::Var { index } = &**f else {
                return Err("Expected a premise variable".into());
            };
            if *index >= n {
                return Err("Unknown selector".into());
            }
            Ok(m(
                (n - index) as usize,
                vec![recover(l, n)?, recover(r, n)?],
            ))
        }
        _ => Err("Seed outside the selector grammar".into()),
    }
}

// A separate process for one private instance, one assignment and the
// same public world. No original schema, full panel or answers are read.
fn replay(choice: &str) -> Result<(), String> {
    let a = Authority::load()?;
    let world = load(Path::new("selector-boundary.json"))?;
    let w = World::reopen(&a, &world)?;
    let receipt = load(Path::new("instance.json"))?;
    let OpenJudgment::DefinitionallyEqual { context, right, .. } =
        serde_json::from_value(receipt["conclusion"].clone()).map_err(|e| e.to_string())?
    else {
        return Err("Expected a Unit equation".into());
    };
    let n = context.0.len().checked_sub(1).ok_or("Missing z")?;
    let selectors = choice
        .strip_prefix('x')
        .ok_or("Missing projection sequence")?;
    if n > 2 || selectors.len() != n {
        return Err("Unexpected selector count".into());
    }
    let z = vec![md(vec![], Expr::UnitType)];
    let mut ctx = z.clone();
    ctx.extend(vec![
        md(vec![Expr::UnitType, Expr::UnitType], Expr::UnitType);
        n
    ]);
    let src = beta(ctx, recover(&right, n as u32)?);
    // A JSON receipt carries no authority. Require the entire original
    // instance to match a fresh proof before any later specialization.
    let fresh = issue(&w, &a, &src)?;
    if fresh["equation_proof"]["proof"]["instance"] != receipt {
        return Err("Private instance failed reconstruction".into());
    }
    let mut images = vec![v(0)];
    for b in selectors.bytes() {
        match b {
            b'L' | b'R' => images.push(projection(b == b'R')),
            _ => return Err("Expected L or R".into()),
        }
    }
    let dest = DependentContext(vec![Term::UnitType]);
    let map = match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &context,
        &dest,
        &images,
    ) {
        AuditDecision::Proven(s) => s,
        other => return Err(format!("Unverified replay substitution: {other:?}")),
    };
    let seed = map.apply(&right).ok_or("Invalid seed image")?;
    let OpenJudgment::HasType { term, .. } = a.check(&upa::typed(&dest, seed, Term::UnitType))?
    else {
        return Err("Expected a typed result".into());
    };
    let dst = beta(z, recover(&term, 0)?);
    let target = issue(&w, &a, &dst)?;
    let delivered = check(&a, &src, &dst, &images)?;
    assert_eq!(map, delivered.maps[0]);
    assert_eq!(
        delivered.receipt["transport"]["normalized"][0]["left"],
        target["proof"]["normalized_public_target"]["term"]
    );
    assert_eq!(w.wire(), world);
    println!(
        "{}",
        json!({"result":term, "predicate":target["proof"]["normalized_public_target"]["term"],
        "beta_map":map.digest(),"transport_map":delivered.maps[1].digest()})
    );
    Ok(())
}

pub(super) fn dispatch() -> Result<(), String> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [mode, input] if mode == "--replay" => return replay(input),
        [] => (),
        _ => return Err("Expected no arguments or --replay x[LR]*".into()),
    }
    let a = Authority::load()?;
    let packet = a.packet()?;
    let mut w = World::empty();
    for r in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert_eq!(w.publish(&a, &certify(&a, r, &packet)?)?, 1);
    }
    let path = Path::new("selector-boundary.json");
    write(path, &w.wire())?;
    let wire = load(path)?;
    let w = World::reopen(&a, &wire)?;
    assert_eq!(w.next(), vec![Rule::Functions, Rule::Sums]);

    // Two successful histories, one identical saved world, distinct typed
    // endpoints. No further input identifies the previous client.
    let mut endpoints = vec![];
    for b in 0..2 {
        let copy = World::reopen(&a, &wire)?;
        let eq = request(0, b);
        let result = issue(&copy, &a, &eq)?;
        assert_eq!(copy.wire(), wire);
        assert_eq!(
            result["equation_proof"]["executed_result"],
            json!(if b == 0 { Term::Unit } else { v(0) })
        );
        endpoints.push(result);
    }
    let c = request(0, 0).context(&a)?;
    assert_eq!(
        a.check(&upa::eq(&c, Term::Unit, v(0), Term::UnitType))
            .unwrap_err(),
        "TypeMismatch"
    );
    // Compare the target types in the common context (z, Q) before
    // adding either proof-specific evidence binder.
    let mut common = c.clone();
    common.0.push(upa::pi(Term::UnitType, upa::u(0)));
    let q = |t| upa::app(v(0), t);
    let crossed = deny(
        "Q(*) versus Q(z)",
        a.check(&upa::eq(&common, q(Term::Unit), q(v(1)), upa::u(0))),
    );
    assert_eq!(crossed["reason"], "TypeMismatch");

    let mut panels = vec![];
    let mut total = 0;
    for n in 0..=2 {
        let mut rows = vec![];
        let mut distinct = BTreeSet::new();
        for row in 0..(1 << (1 << n)) {
            let eq = request(n, row);
            let proof = issue(&w, &a, &eq)?;
            let mut checks = vec![];
            let mut answers = vec![];
            for x in 0..(1 << n) {
                let b = row >> x & 1;
                let dst = request(0, b);
                let mut images = vec![v(0)];
                images.extend((0..n).map(|i| projection(x >> i & 1 == 1)));
                let direct = check(&a, &eq, &dst, &images)?;
                let answer = &direct.receipt["beta"]["normalized"][2]["left"];
                assert_eq!(answer, &endpoints[b]["equation_proof"]["executed_result"]);
                assert_eq!(
                    direct.receipt["transport"]["normalized"][0]["left"],
                    endpoints[b]["proof"]["normalized_public_target"]["term"]
                );
                answers.push(answer == &json!(v(0)));
                let mut log = direct.receipt.clone();
                log["binding"] = json!(x);
                log["endpoint"] = json!(b);
                if n == 2 {
                    log["staged"] = staged(&a, row, x, &direct)?;
                }
                checks.push(log);
                total += 1;
            }
            assert!(distinct.insert(answers.clone()));
            rows.push(json!({"table":row,"open_proof":proof,"checks":checks,"answers":answers}));
        }
        assert_eq!(distinct.len(), 1 << (1 << n));
        panels.push(json!({"arity":n,"rows":rows,"distinct":distinct.len()}));
    }
    assert_eq!(total, 74);
    let extra = controls(&a, &w)?;
    let tagged_control = richer(&a, &w)?;
    assert_eq!(w.wire(), wire);
    let reified = request(1, 2).reify_family(1)?;
    assert_eq!(reified.compile(&a)?, request(1, 2).compile(&a)?);
    let denied = w.execute(&a, &reified).unwrap_err();
    assert_eq!(denied, "unavailable public rules: [Functions]");
    write(
        Path::new("selector.json"),
        &json!({
            "profile":"CRP-1/selector", "identity":identity(), "grants":w.grants,
            "unchanged_world":w.wire()==wire, "endpoints":endpoints, "panels":panels,
            "checked_bindings":total,"object_reification_denied":denied,
            "crossed_types":crossed,"controls":extra,"tagged_control":tagged_control
        }),
    )?;
    println!("Authenticated 2, 4, 16 rows over 74 bindings. Two endpoints share one saved world.");
    println!("Checked 128 staged composites. A constant body separates the projection tie. Closing z identifies both endpoints.");
    println!("S(*,z) and S(u,u) agree at four bare bodies. Each of two Unit eliminator bodies separates them.");
    println!("Matched beta endpoints passed. All four crossed challenges returned TypeMismatch.");
    Ok(())
}
