//! Separate issuers and fresh receivers. Mode identifies the receipt
//! format; neither the file nor the command names a history for the reader.
use super::*;
use Expr::{Unit as PT, UnitType as U};
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Map, compose_typed_substitutions_v1,
    verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, lam, v};

const MODES: [&str; 9] = [
    "world",
    "endpoints",
    "map",
    "image",
    "answer",
    "typing",
    "instance",
    "goal",
    "bit",
];
fn save(name: &str, x: &Value) -> Result<(), String> {
    write(Path::new(&format!("{name}.json")), x)
}
fn get(name: &str) -> Result<Value, String> {
    load(Path::new(&format!("{name}.json")))
}
fn parse<T: serde::de::DeserializeOwned>(v: &Value) -> Result<T, String> {
    serde_json::from_value(v.clone()).map_err(|e| e.to_string())
}
fn digest(v: &Value) -> Value {
    json!(Digest::of_domain_bytes(
        "retention",
        &serde_json::to_vec(v).unwrap()
    ))
}
fn publish(a: &Authority) -> Result<World, String> {
    let packet = a.packet()?;
    let mut w = World::empty();
    for rule in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        w.publish(a, &certify(a, rule, &packet)?)?;
    }
    assert!(w.next().contains(&Rule::Functions));
    Ok(w)
}
fn op(body: Term) -> Term {
    lam(Term::UnitType, lam(Term::UnitType, body))
}
fn r(t: Expr) -> Expr {
    ue(U, PT, t)
}
fn y() -> Expr {
    m(0, vec![])
}
fn c() -> Vec<MetaDecl> {
    vec![md(vec![], U)]
}
fn stage(t: Expr) -> Schema {
    typed(c(), t, U)
}
fn history(n: usize) -> Expr {
    (0..n).fold(y(), |t, _| r(t))
}
fn beta(t: &Schema) -> Schema {
    equation(
        t.metas.clone(),
        ue(t.ty.clone(), t.left.clone(), PT),
        t.left.clone(),
        t.ty.clone(),
    )
}
fn proof(a: &Authority, w: &World, s: &Schema) -> Result<Value, String> {
    let t = w.transport(a, s, &s.transport()?)?;
    assert_eq!(t["proof"]["kind"], "authenticated_unit_transport");
    assert_eq!(
        t["equation_proof"]["proof"]["kind"],
        "authenticated_unit_beta"
    );
    Ok(t)
}

// S,T:[U,U]U, Q:[U]U0, d:Q(T(*,*)). The program goes to
// Q(T(u,u)) by dependent elimination on u=S(*,*).
fn open() -> Schema {
    let u = m(0, vec![PT, PT]);
    let q = |t| m(2, vec![t]);
    let ty = q(m(1, vec![u.clone(), u.clone()]));
    let env = vec![
        md(vec![U, U], U),
        md(vec![U, U], U),
        md(vec![U], s(0)),
        md(vec![], q(m(1, vec![PT, PT]))),
    ];
    typed(
        env,
        ue(q(m(1, vec![local(0), local(0)])), m(3, vec![]), u),
        ty,
    )
}
// Fix T constantly to the point with S still arbitrary.
fn early(reissue: bool) -> Schema {
    let ty = m(1, vec![PT]);
    let d = m(2, vec![]);
    let env = vec![md(vec![U, U], U), md(vec![U], s(0)), md(vec![], ty.clone())];
    let t = if reissue {
        d
    } else {
        ue(ty.clone(), d, m(0, vec![PT, PT]))
    };
    typed(env, t, ty)
}
fn composed(
    a: &Authority,
    before: &[Map; 2],
    after: &[Map; 2],
    direct: &[Map; 2],
) -> Result<(), String> {
    for i in 0..2 {
        match compose_typed_substitutions_v1(a.b.kernel(), a.signature(), &before[i], &after[i]) {
            AuditDecision::Proven(m) => assert_eq!(m, direct[i]),
            x => return Err(format!("Unverified composition {x:?}")),
        }
    }
    Ok(())
}
fn record(m: &[Map; 2]) -> Value {
    json!({"images":m[0].images(),"equation":m[0].digest(),"evidence":m[1].digest()})
}
fn commit(a: &Authority) -> Result<(), String> {
    let w = publish(a)?;
    let mut targets = vec![];
    for i in 0..3 {
        let eq = beta(&stage(r(history(i))));
        targets
            .push(json!({"request":eq,"claim":eq.transport()?,"proof":digest(&proof(a,&w,&eq)?)}));
    }
    let first = beta(&open());
    save(
        "commit",
        &json!({"open":first,"proof":digest(&proof(a,&w,&first)?),"targets":targets}),
    )
}

// Recover the small public answer syntax from a backend normal term.
// The compiler comparison checks every head, motive and base.
fn recover(a: &Authority, t: &Term) -> Result<Expr, String> {
    let value = match t {
        Term::Var { index: 0 } => y(),
        Term::Apply { argument, .. } => r(recover(a, argument)?),
        _ => return Err("Not a retained neutral image".into()),
    };
    if value.compile(a, &c(), 0)? != *t {
        return Err("Outside the readback grammar".into());
    }
    Ok(value)
}
fn replay_map(a: &Authority, data: &Value) -> Result<Expr, String> {
    let images: Vec<Term> = parse(&data["images"])?;
    let src = open();
    let dst = stage(PT).context(a)?;
    let f = match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &src.context(a)?,
        &dst,
        &images,
    ) {
        AuditDecision::Proven(f) => f,
        x => return Err(format!("Unverified map {x:?}")),
    };
    let t = f
        .apply(&src.left.compile(a, &src.metas, 0)?)
        .ok_or("No image")?;
    let OpenJudgment::HasType { term, .. } = a.check(&upa::typed(&dst, t, Term::UnitType))? else {
        unreachable!()
    };
    let witness = recover(a, &term)?;
    let fresh = selector::both(a, &beta(&src), &beta(&stage(witness.clone())), &images)?;
    assert_eq!(record(&fresh), *data);
    Ok(witness)
}

fn issue(a: &Authority, i: usize) -> Result<(), String> {
    let w = publish(a)?;
    let wire = w.wire();
    let chosen = beta(&open());
    let partial = beta(&early(false));
    let replacement = beta(&early(true));
    let first = selector::both(a, &chosen, &partial, &[v(2), op(Term::Unit), v(1), v(0)])?;
    let mut wrong = open();
    wrong.left = m(3, vec![]);
    assert_eq!(
        deny("early identity", w.execute(a, &wrong))["reason"],
        "TypeMismatch"
    );
    save(
        "before",
        &json!({"original":proof(a,&w,&chosen)?,"first":record(&first),
        "carried":proof(a,&w,&partial)?,"identity":proof(a,&w,&replacement)?}),
    )?;

    let image = history(i);
    let result = stage(r(image.clone()));
    let end = beta(&result);
    let reopen = beta(&stage(PT));
    let s = op(image.compile(a, &c(), 2)?);
    let family = lam(Term::UnitType, Term::UnitType);
    let late = [s.clone(), family.clone(), Term::Unit];
    let all = [s, op(Term::Unit), family, Term::Unit];
    let last = selector::both(a, &partial, &end, &late)?;
    let direct = selector::both(a, &chosen, &end, &all)?;
    composed(a, &first, &last, &direct)?;
    let again = selector::both(a, &replacement, &reopen, &late)?;
    let mut endpoints = vec![];
    let u = m(0, vec![PT, PT]);
    for args in [vec![PT, PT], vec![u.clone(), u.clone()]] {
        let request = typed(open().metas, m(1, args), U);
        let maps = selector::both(a, &beta(&request), &reopen, &all)?;
        assert_eq!(maps[0], direct[0]);
        endpoints.push(w.execute(a, &stage(PT))?);
    }
    save(
        "endpoints",
        &json!({"context":c(),"indices":endpoints,"predicate":late[1],
        "evidence":PT,"target":U,"reissued":proof(a,&w,&reopen)?}),
    )?;
    save(
        "stages",
        &json!({"continued":record(&last),"reissued":record(&again)}),
    )?;
    save("map", &record(&direct))?;
    save("image", &json!(image))?;
    save("answer", &json!(result.left))?;
    save("typing", &w.execute(a, &result)?)?;
    let t = proof(a, &w, &end)?;
    save("instance", &t["equation_proof"]["proof"]["instance"])?;
    save("goal", &json!(end.transport()?))?;
    save("transport", &t)?;
    // One bit from an actual question. Only adequate on the first pair.
    let mut probe = beta(&stage(image));
    probe.right = Some(y());
    let answer = match w.execute(a, &probe) {
        Ok(_) => true,
        Err(e) if e == "TypeMismatch" => false,
        Err(e) => return Err(e),
    };
    save("bit", &json!(answer))?;
    assert_eq!(wire, w.wire());
    save("world", &wire)
}

// All modes share the fixed protocol. Only the map mode reconstructs the
// original typed substitution. An instance or typing receipt is rechecked.
fn receive(a: &Authority, mode: &str) -> Result<(), String> {
    let w = World::reopen(a, &get("world")?)?;
    let data = if mode == "world" {
        Value::Null
    } else {
        get("payload")?
    };
    let answer = match mode {
        "world" | "endpoints" => {
            proof(a, &w, &beta(&early(true)))?;
            let dst = beta(&stage(PT));
            if mode == "endpoints" {
                assert_eq!(
                    data["indices"],
                    json!([w.execute(a, &stage(PT))?, w.execute(a, &stage(PT))?])
                );
                assert_eq!(data["reissued"], proof(a, &w, &dst)?);
            }
            PT
        }
        "map" => replay_map(a, &data)?,
        "image" => r(parse(&data)?),
        "answer" => parse(&data)?,
        "typing" => parse::<Schema>(&data["schema"])?.left,
        "instance" => {
            let OpenJudgment::DefinitionallyEqual { right, .. } = parse(&data["conclusion"])?
            else {
                unreachable!()
            };
            recover(a, &right)?
        }
        "goal" => {
            let claim: Schema = parse(&data)?;
            let Expr::Meta { slot: 1, args } = claim.ty else {
                unreachable!()
            };
            args[0].clone()
        }
        "bit" => r(if parse::<bool>(&data)? { y() } else { r(y()) }),
        _ => return Err("Unknown policy".into()),
    };
    let new = stage(answer);
    let p = w.execute(a, &new)?;
    let t = proof(a, &w, &beta(&new))?;
    match mode {
        "typing" => assert_eq!(p, data),
        "instance" => assert_eq!(t["equation_proof"]["proof"]["instance"], data),
        "goal" => assert_eq!(json!(beta(&new).transport()?), data),
        _ => (),
    }
    save("replayed", &json!({"answer":new,"typing":p,"transport":t}))
}

fn file(i: usize, name: &str) -> Result<Value, String> {
    get(&format!("issuer-{i}/{name}"))
}
fn audit(a: &Authority) -> Result<(), String> {
    let request = get("commit")?;
    let mut maps = vec![];
    let mut eqs = vec![];
    let mut rows = vec![];
    let mut logs = vec![];
    for i in 0..3 {
        let w = World::reopen(a, &file(i, "world")?)?;
        let issued = file(i, "transport")?;
        let typing = file(i, "typing")?;
        let eq: Schema = parse(&issued["equation_proof"]["schema"])?;
        let src: Schema = parse(&request["open"])?;
        assert_eq!(src, beta(&open()));
        assert_eq!(request["proof"], digest(&file(i, "before")?["original"]));
        let data = file(i, "map")?;
        let images: Vec<Term> = parse(&data["images"])?;
        let checked = selector::both(a, &src, &eq, &images)?;
        assert_eq!(record(&checked), data);
        maps.push(checked);
        let mut receipts = vec![];
        for name in [
            "world",
            "before",
            "endpoints",
            "stages",
            "map",
            "image",
            "answer",
            "typing",
            "instance",
            "goal",
            "transport",
            "bit",
        ] {
            let x = file(i, name)?;
            let same = x == file(0, name)?;
            assert_eq!(
                same,
                i == 0 || matches!(name, "world" | "before" | "endpoints")
            );
            receipts.push(json!({"name":name,"digest":digest(&x)}));
        }
        let mut panel = vec![];
        for mode in MODES {
            let replay = file(i, &format!("{mode}/replayed"))?;
            let faithful = !matches!(mode, "world" | "endpoints") && !(mode == "bit" && i == 2);
            assert_eq!(replay["transport"] == issued, faithful);
            assert_eq!(replay["typing"] == typing, faithful);
            let offered: Schema = parse(&replay["answer"])?;
            let mut answers = vec![];
            for j in 0..3 {
                let target = &request["targets"][j];
                let fixed: Schema = parse(&target["request"])?;
                let goal: Schema = parse(&target["claim"])?;
                let mut candidate = beta(&offered);
                candidate.right = fixed.right.clone();
                if candidate == fixed {
                    assert_eq!(digest(&w.transport(a, &candidate, &goal)?), target["proof"]);
                    answers.push(true);
                } else {
                    assert_eq!(w.execute(a, &candidate).unwrap_err(), "TypeMismatch");
                    assert_eq!(
                        w.transport(a, &candidate, &goal).unwrap_err(),
                        "transport claim is not the contextual equation consequence"
                    );
                    answers.push(false);
                }
                let expected = if matches!(mode, "world" | "endpoints") {
                    false
                } else if mode == "bit" && i == 2 {
                    j == 1
                } else {
                    j == i
                };
                assert_eq!(answers[j], expected);
            }
            panel.push(
                json!({"mode":mode,"faithful":faithful,"fixed":answers,"digest":digest(&replay)}),
            );
        }
        eqs.push(eq);
        rows.push(json!({"files":receipts,"receivers":panel}));
    }
    assert_eq!(file(1, "bit")?, file(2, "bit")?);
    let w = World::reopen(a, &file(0, "world")?)?;
    for i in 0..2 {
        let linked = selector::both(a, &eqs[i], &eqs[i + 1], &[r(y()).compile(a, &c(), 0)?])?;
        composed(a, &maps[i], &linked, &maps[i + 1])?;
        let complete = proof(a, &w, &eqs[i + 1])?;
        assert_eq!(complete, file(i + 1, "transport")?);
        let mut crossed = eqs[i + 1].clone();
        crossed.right = eqs[i].right.clone();
        assert_eq!(w.execute(a, &crossed).unwrap_err(), "TypeMismatch");
        logs.push(json!({"both":record(&linked),"linked":digest(&complete),"held":"TypeMismatch"}));
    }
    save(
        "retention",
        &json!({"commit":digest(&request),"branches":rows,"linked":logs}),
    )?;
    println!(
        "Three independent issuers; 27 new receiver processes. Seven faithful policies for the pair, six for all three. Both linked reindexings verified."
    );
    Ok(())
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("commit") => commit(&a),
        Some("issue") => issue(&a, args.next().unwrap().parse().unwrap()),
        Some("receive") => receive(&a, &args.next().unwrap()),
        Some("audit") => audit(&a),
        _ => Err("Expected commit, issue, receive or audit".into()),
    }
}
