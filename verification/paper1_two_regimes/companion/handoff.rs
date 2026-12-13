//! Issuer, client, receiver and control run as separate processes.
//! CRP-1 remains the only public execution grammar. The probe itself
//! imports the unmodified World implementation from its parent module.
use super::*;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    verify_typed_simultaneous_substitution_v1,
};
use serde::{Deserialize, Serialize};
use upa::{Authority, v};

fn before_functions(a: &Authority) -> Result<World, String> {
    let unit = a.packet()?;
    let mut w = World::empty();
    for r in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
        Rule::Sums,
    ] {
        assert_eq!(w.publish(a, &certify(a, r, &unit)?)?, 1);
    }
    assert_eq!(w.next(), vec![Rule::Functions]);
    Ok(w)
}

fn issue() -> Result<(), String> {
    let a = Authority::load()?;
    let w = before_functions(&a)?;
    // A second experiment fixes C = P,b0,b1 and selects b0. The
    // extra basis data consists of exactly one contextual beta schema
    // in C. This is a client premise, not an additional CRP grant.
    let mut prior = unit_beta();
    prior.metas.push(md(vec![], m(0, vec![Expr::Unit])));
    w.execute(&a, &prior)?;
    w.transport(&a, &prior, &prior.transport()?)?;
    write(Path::new("premise.json"), &json!(prior))?;
    write(Path::new("boundary.json"), &w.wire())
}

// The receiver accepts a fresh CRP telescope and a choice of contextual
// family, base expression and scrutinee. The three claims share those
// choices by construction. Their certificates are rebuilt independently.
#[derive(Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
struct Query {
    metas: Vec<MetaDecl>,
    family_slot: usize,
    seed: Expr,
    at: Expr,
}

impl Query {
    fn claims(&self) -> Result<[Schema; 3], String> {
        let apply = |x| m(self.family_slot, vec![x]);
        let term = |x| ue(apply(local(0)), self.seed.clone(), x);
        let use_ = typed(
            self.metas.clone(),
            term(self.at.clone()),
            apply(self.at.clone()),
        );
        let beta = equation(
            self.metas.clone(),
            term(Expr::Unit),
            self.seed.clone(),
            apply(Expr::Unit),
        );
        let transport = beta.transport()?;
        Ok([use_, beta, transport])
    }
}

// The request stage reads neither boundary nor prior evidence.
// D = P, b0, b1, Q, c, x, y. The contextual families have arity one.
fn request() -> Result<(), String> {
    // For the fixed experiment only two late scrutinee positions.
    write(Path::new("late.json"), &json!([0, 1]))?;
    let metas = vec![
        md(vec![Expr::UnitType], s(0)),
        md(vec![], m(0, vec![Expr::Unit])),
        md(vec![], m(0, vec![Expr::Unit])),
        md(vec![Expr::UnitType], s(0)),
        md(vec![], m(3, vec![Expr::Unit])),
        md(vec![], Expr::UnitType),
        md(vec![], Expr::UnitType),
    ];
    let query = |family_slot, b, x| Query {
        metas: metas.clone(),
        family_slot,
        seed: m(b, vec![]),
        at: m(x, vec![]),
    };
    write(
        Path::new("requests.json"),
        &json!([
            query(0, 1, 5),
            query(0, 2, 5),
            query(0, 1, 6),
            query(3, 4, 5)
        ]),
    )
}

fn generic() -> Result<[Schema; 3], String> {
    let mut unit = schemas(Rule::UnitElimination).into_iter();
    let (_, use_) = unit.next().ok_or("missing Unit use")?;
    let (_, beta) = unit.next().ok_or("missing Unit beta")?;
    let transport = beta.transport()?;
    Ok([use_, beta, transport])
}

// A typed map and its exact action on every field. This audit never
// substitutes a raw claim for the guarded public execution below.
fn verified_image(
    a: &Authority,
    src: &Schema,
    dst: &Schema,
    images: &[Term],
) -> Result<Sub, String> {
    let first = src.compile(a)?;
    let last = dst.compile(a)?;
    let map = match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        first.context(),
        last.context(),
        images,
    ) {
        AuditDecision::Proven(s) => s,
        reason => return Err(format!("Unknown substitution: {reason:?}")),
    };
    let sub = |x| map.apply(x).ok_or("ill-scoped image");
    let target = last.context();
    let actual = match &first {
        OpenJudgment::HasType { term, ty, .. } => upa::typed(target, sub(term)?, sub(ty)?),
        OpenJudgment::DefinitionallyEqual {
            left, right, ty, ..
        } => upa::eq(target, sub(left)?, sub(right)?, sub(ty)?),
        _ => return Err("outside the Unit clients".into()),
    };
    if actual != last {
        return Err("reindexing did not preserve the exact claim".into());
    }
    Ok(map)
}
fn describe(map: &Sub) -> Value {
    json!({"images":map.images(),"substitution_digest":map.digest()})
}
fn check_image(
    a: &Authority,
    src: &Schema,
    dst: &Schema,
    images: &[Term],
) -> Result<Value, String> {
    Ok(describe(&verified_image(a, src, dst, images)?))
}

fn lift(images: &[Term]) -> Vec<Term> {
    let mut out: Vec<_> = images.iter().map(|t| pen_m1_open::shift(t, 2, 0)).collect();
    out.extend([v(1), v(0)]);
    out
}

fn check_maps(
    a: &Authority,
    src: &[Schema; 3],
    dst: &[Schema; 3],
    use_images: &[Term],
    beta_images: &[Term],
) -> Result<Value, String> {
    Ok(json!({
        "use": check_image(a,&src[0],&dst[0],use_images)?,
        "beta": check_image(a,&src[1],&dst[1],beta_images)?,
        "transport": check_image(a,&src[2],&dst[2],&lift(beta_images))?
    }))
}

fn execute(w: &World, a: &Authority, q: &Query) -> Result<Value, String> {
    let claims = q.claims()?;
    let [use_, beta, transport] = &claims;
    let usage = w.execute(a, use_)?;
    let equation = w.execute(a, beta)?;
    let replacement = w.transport(a, beta, transport)?;
    if replacement["equation_proof"] != equation
        || replacement["proof"]["upa_transport"]["beta_instance"] != equation["proof"]["instance"]
    {
        return Err("the two consumers used different beta instances".into());
    }
    // Compilation already checked the family index and its arity.
    let idx = u32::try_from(q.metas.len() - 1 - q.family_slot).map_err(|e| e.to_string())?;
    let images = [
        v(idx),
        q.seed.compile(a, &q.metas, 0)?,
        q.at.compile(a, &q.metas, 0)?,
    ];
    let maps = check_maps(a, &generic()?, &claims, &images, &images[..2])?;
    Ok(json!({"query":q, "use":usage,"beta":equation,"transport":replacement,"images":maps}))
}

fn run_requests(w: &World, a: &Authority, queries: &[Query]) -> Result<Value, String> {
    let before = w.wire();
    let rows = queries
        .iter()
        .map(|q| execute(w, a, q))
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(before, w.wire());
    Ok(json!(rows))
}

fn queries() -> Result<Vec<Query>, String> {
    serde_json::from_value(load(Path::new("requests.json"))?).map_err(|e| e.to_string())
}

// For the second experiment, verify a triangle of typed substitutions
// for use, beta and transport separately. Every edge acts on an exact claim.
fn triangle(
    a: &Authority,
    src: &Schema,
    mid: &Schema,
    dst: &Schema,
    before: &[Term],
    later: &[Term],
    direct: &[Term],
) -> Result<Value, String> {
    let f = verified_image(a, src, mid, before)?;
    let g = verified_image(a, mid, dst, later)?;
    let h = verified_image(a, src, dst, direct)?;
    match compose_typed_substitutions_v1(a.b.kernel(), a.signature(), &f, &g) {
        AuditDecision::Proven(fg) => assert_eq!(fg, h),
        reason => return Err(format!("Unknown composition: {reason:?}")),
    }
    Ok(json!({"prior":describe(&f),"later":describe(&g),"direct":describe(&h)}))
}

fn fixed(w: &World, a: &Authority, prior: &Schema, slots: &[usize]) -> Result<Value, String> {
    w.execute(a, prior)?;
    w.transport(a, prior, &prior.transport()?)?;
    let seed = prior.right.clone().ok_or("missing fixed seed")?;
    let mut metas = prior.metas.clone();
    metas.push(md(vec![], Expr::UnitType));
    let formal = Query {
        metas,
        family_slot: 0,
        seed,
        at: m(3, vec![]),
    };
    let [open, _, _] = formal.claims()?;
    w.execute(a, &open)?;
    let [usage, beta, transport] = generic()?;
    let early = [v(2), v(1)]; // P,b0 into C
    let weak = [v(4), v(3), v(2)]; // keep each old position, then add x,y
    let direct = [v(4), v(3)];
    let mut rows = vec![];
    for &slot in slots {
        if slot > 1 {
            return Err("outside the two late slots".into());
        }
        let z = v(1 - slot as u32);
        let mut late = formal.clone();
        late.metas.push(md(vec![], Expr::UnitType));
        late.at = m(3 + slot, vec![]);
        let [u, b, t] = late.claims()?;
        let answer = execute(w, a, &late)?;
        let maps = [
            triangle(
                a,
                &usage,
                &open,
                &u,
                &[v(3), v(2), v(0)],
                &[v(4), v(3), v(2), z.clone()],
                &[v(4), v(3), z],
            )?,
            triangle(a, &beta, prior, &b, &early, &weak, &direct)?,
            triangle(
                a,
                &transport,
                &prior.transport()?,
                &t,
                &lift(&early),
                &lift(&weak),
                &lift(&direct),
            )?,
        ];
        for (m, key) in maps.iter().zip(["use", "beta", "transport"]) {
            assert_eq!(m["direct"], answer["images"][key]);
        }
        rows.push(json!({"answer":answer,"maps":maps}));
    }
    Ok(json!(rows))
}

// The generic rule allows either seed. A typed exchange of the old
// positions changes which one is delivered. It is not a weakening.
fn fixed_control(w: &World, a: &Authority, prior: &Schema, old: &Value) -> Result<Value, String> {
    let mut new: Query =
        serde_json::from_value(old["answer"]["query"].clone()).map_err(|e| e.to_string())?;
    new.seed = m(2, vec![]);
    let other = execute(w, a, &new)?;
    assert_ne!(
        other["beta"]["executed_result"],
        old["answer"]["beta"]["executed_result"]
    );
    let [_, b, _] = new.claims()?;
    let swap = check_image(a, prior, &b, &[v(4), v(2), v(3)])?;
    let wrong = check_image(a, prior, &b, &[v(4), v(3), v(2)]).unwrap_err();
    assert_eq!(wrong, "reindexing did not preserve the exact claim");
    Ok(
        json!({"exchange":swap,"changed_beta_result":other["beta"]["executed_result"],"under_weakening":wrong}),
    )
}

// A fresh authority verifies the public trace and each future request.
// The generic trial reads boundary.json and requests.json. The fixed
// trial reads boundary.json, premise.json and late.json.
// The verifier and its pinned basis remain local to the receiver.
fn receive() -> Result<(), String> {
    let a = Authority::load()?;
    let w = World::reopen(&a, &load(Path::new("boundary.json"))?)?;
    if w.grants.contains(&Rule::Functions) || w.next() != vec![Rule::Functions] {
        return Err("outside pre-Functions scope".into());
    }
    let prior =
        serde_json::from_value(load(Path::new("premise.json"))?).map_err(|e| e.to_string())?;
    let slots: Vec<usize> =
        serde_json::from_value(load(Path::new("late.json"))?).map_err(|e| e.to_string())?;
    write(Path::new("fixed.json"), &fixed(&w, &a, &prior, &slots)?)?;
    write(Path::new("anchor.json"), &anchor(&w, &a)?)?;
    write(
        Path::new("answers.json"),
        &run_requests(&w, &a, &queries()?)?,
    )
}

fn negatives(w: &World, a: &Authority, qs: &[Query]) -> Result<Value, String> {
    let [use_, beta, transport] = qs[0].claims()?;
    let mut rows = vec![];
    let mut missing = w.wire();
    missing["publications"][3][0]["unit_authority"] = Value::Null;
    rows.push(deny("missing Unit authority", World::reopen(a, &missing)));
    let mut fake = w.wire();
    fake["publications"][3][0]["unit_authority"]["br1_receipt"]["request"]["origin"]["post_boundary"] =
        json!("other");
    rows.push(deny("changed origin", World::reopen(a, &fake)));
    let mut fake = w.wire();
    fake["grants"] = json!(RULES);
    rows.push(deny("forged Functions grant", World::reopen(a, &fake)));
    let mut fake = w.wire();
    fake["publications"] = json!([]);
    rows.push(deny("grants without publications", World::reopen(a, &fake)));
    let mut no_unit = World::empty();
    for r in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::Sums,
    ] {
        let p = certify(a, r, &Value::Null)?;
        no_unit.publish(a, &p)?;
    }
    rows.push(deny(
        "use before Unit elimination",
        no_unit.execute(a, &use_),
    ));
    rows.push(deny(
        "beta before Unit elimination",
        no_unit.execute(a, &beta),
    ));
    rows.push(deny(
        "transport before Unit elimination",
        no_unit.transport(a, &beta, &transport),
    ));
    let reified = beta.reify_family(qs[0].family_slot)?;
    assert_eq!(reified.compile(a)?, beta.compile(a)?);
    assert_eq!(reified.transport()?.compile(a)?, transport.compile(a)?);
    rows.push(deny(
        "identical backend after reification",
        w.execute(a, &reified),
    ));
    rows.push(deny(
        "reified transport",
        w.transport(a, &reified, &reified.transport()?),
    ));
    rows.push(deny(
        "ordinary application",
        w.execute(a, &schemas(Rule::Functions)[2].1),
    ));
    let mut hidden = qs[0].clone();
    hidden
        .metas
        .push(md(vec![], p(Expr::UnitType, Expr::UnitType)));
    rows.push(deny(
        "object Pi in unused late premise",
        execute(w, a, &hidden),
    ));
    let [_, other, other_transport] = qs[1].claims()?;
    let mut cross = beta.clone();
    cross.right = other.right;
    rows.push(deny("wrong same-typed seed", w.execute(a, &cross)));
    rows.push(deny(
        "transport tied to the other seed",
        w.transport(a, &beta, &other_transport),
    ));
    let mut malformed = qs[0].clone();
    malformed.family_slot = 1;
    rows.push(deny("wrong contextual arity", execute(w, a, &malformed)));
    if rows
        .iter()
        .any(|r| r["reason"].as_str().is_none_or(|s| s.contains("Unknown")))
    {
        return Err("unresolved negative control".into());
    }
    Ok(json!(rows))
}

// Check the support claim in all coherent subsets of CRP-1, including
// the empty state. This is relative to the registered module inventory.
fn grants(a: &Authority, qs: &[Query], answers: &Value) -> Result<Value, String> {
    let unit = a.packet()?;
    let packets = RULES
        .into_iter()
        .map(|r| certify(a, r, &unit))
        .collect::<Result<Vec<_>, _>>()?;
    let mut states = vec![];
    let mut accepted = 0;
    for bits in 0..(1 << RULES.len()) {
        let set: BTreeSet<Rule> = RULES
            .into_iter()
            .enumerate()
            .filter(|(i, _)| bits & (1 << i) != 0)
            .map(|(_, r)| r)
            .collect();
        if !set.iter().all(|r| imports(*r).is_subset(&set)) {
            continue;
        }
        let bundle = RULES
            .into_iter()
            .enumerate()
            .filter(|(_, r)| set.contains(r))
            .map(|(i, _)| packets[i].clone())
            .collect::<Vec<_>>();
        let mut initial = World::empty();
        if !bundle.is_empty() {
            assert_eq!(initial.publish_bundle(a, &bundle)?, set.len());
        }
        let w = World::reopen(a, &initial.wire())?;
        assert_eq!(w.grants, set);
        let ok = set.contains(&Rule::UnitElimination);
        if ok {
            assert_eq!(&run_requests(&w, a, qs)?, answers);
            accepted += 1;
        } else {
            for q in qs {
                let [use_, beta, transport] = q.claims()?;
                for res in [
                    w.execute(a, &use_),
                    w.execute(a, &beta),
                    w.transport(a, &beta, &transport),
                ] {
                    let err = res.expect_err("Unit execution without its public grant");
                    assert!(
                        err.starts_with("unavailable public rules:")
                            && err.contains("UnitElimination")
                    );
                }
            }
        }
        states.push(json!({"grants":set,"all_twelve":ok}));
    }
    assert_eq!((states.len(), accepted), (17, 4));
    Ok(json!(states))
}

fn compare() -> Result<(), String> {
    let a = Authority::load()?;
    let direct = before_functions(&a)?;
    let wire = load(Path::new("boundary.json"))?;
    assert_eq!(direct.wire(), wire);
    let qs = queries()?;
    assert_eq!(qs.len(), 4);
    let answers = load(Path::new("answers.json"))?;
    assert_eq!(answers, run_requests(&direct, &a, &qs)?);
    // Contraction collapses the two families, both seeds for P, and
    // both scrutinees. The beta client forgets the scrutinee entirely.
    let mut maps = vec![];
    for (i, q) in qs.iter().enumerate() {
        for j in 0..i {
            assert_ne!(answers[i]["use"]["backend"], answers[j]["use"]["backend"]);
        }
        maps.push(check_maps(
            &a,
            &q.claims()?,
            &generic()?,
            &[v(2), v(1), v(1), v(2), v(1), v(0), v(0)],
            &[v(1), v(0), v(0), v(1), v(0), Term::Unit, Term::Unit],
        )?);
        assert_eq!(answers[i]["beta"]["stock_kernel_accepts"], false);
        assert_eq!(answers[i]["transport"]["stock_kernel_accepts"], false);
    }
    for (i, j) in [(0, 1), (1, 3), (3, 0)] {
        assert_ne!(
            answers[i]["beta"]["executed_result"],
            answers[j]["beta"]["executed_result"]
        );
        assert_ne!(
            answers[i]["transport"]["backend"],
            answers[j]["transport"]["backend"]
        );
    }
    assert_eq!(answers[0]["beta"], answers[2]["beta"]);
    assert_eq!(answers[0]["transport"], answers[2]["transport"]);
    let reopened = World::reopen(&a, &wire)?;
    let controls = negatives(&reopened, &a, &qs)?;
    let digest = |v: &Value| Digest::of_domain_bytes("handoff", &serde_json::to_vec(v).unwrap());
    let prior: Schema =
        serde_json::from_value(load(Path::new("premise.json"))?).map_err(|e| e.to_string())?;
    let committed = load(Path::new("fixed.json"))?;
    assert_eq!(committed, fixed(&direct, &a, &prior, &[0, 1])?);
    assert_ne!(committed[0]["answer"]["use"], committed[1]["answer"]["use"]);
    for key in ["beta", "transport"] {
        assert_eq!(committed[0]["answer"][key], committed[1]["answer"][key]);
    }
    let exchange = fixed_control(&reopened, &a, &prior, &committed[0])?;
    let challenge = load(Path::new("anchor.json"))?;
    assert_eq!(challenge, anchor(&direct, &a)?);
    write(
        Path::new("handoff.json"),
        &json!({
            "profile":"CRP-1/delayed-input",
            "point_challenge":challenge,
            "compiler_and_checker":wire["identity"], "grants":wire["grants"],
            "boundary":digest(&wire), "answers":digest(&answers),
            "fixed":digest(&committed), "prior":prior,"fixed_control":exchange,
            "direct_execution_agreed":true, "contractions":maps, "controls":controls,
            "grants_tested":grants(&a,&qs,&answers)?
        }),
    )?;
    println!(
        "Replayed four late Unit clients (use, beta, transport) with exact direct evidence agreement."
    );
    println!(
        "Checked twelve typed images, twelve contractions and {} controls.",
        controls.as_array().unwrap().len()
    );
    println!("All twelve judgments replayed in exactly four of 17 coherent CRP-1 states.");
    println!(
        "Fixed P,b0 with late x,y passed six substitution triangles. Seed exchange changes the old premise."
    );
    Ok(())
}

// Extend the task to three distinct old contextual programs at the
// constant Unit motive. They need not be alternative registered heads.
// Only observable agreement at the constructor is being compared here.
fn anchor(w: &World, a: &Authority) -> Result<Value, String> {
    let ctx = vec![md(vec![], Expr::UnitType)];
    let x = m(0, vec![]);
    let generated = |t| ue(Expr::UnitType, Expr::Unit, t);
    let programs = [
        (x.clone(), Expr::Unit),
        (Expr::Unit, Expr::Unit),
        (generated(x.clone()), generated(Expr::Unit)),
    ];
    let mut rows = Vec::new();
    for (open, closed) in programs {
        let output = typed(ctx.clone(), open, Expr::UnitType);
        let restricted = typed(vec![], closed.clone(), Expr::UnitType);
        let point = equation(vec![], closed, Expr::Unit, Expr::UnitType);
        let map = check_image(a, &output, &restricted, &[Term::Unit])?;
        let evidence = w.execute(a, &point)?;
        rows.push(
            json!({"open":w.execute(a,&output)?, "at_point":w.execute(a,&restricted)?,
            "restriction":map, "equation":evidence}),
        );
    }
    let mut comparisons = Vec::new();
    for (l, r) in [
        (x.clone(), Expr::Unit),
        (generated(x.clone()), x.clone()),
        (generated(x), Expr::Unit),
    ] {
        let j = equation(ctx.clone(), l, r, Expr::UnitType);
        let stock = a.check(&j.compile(a)?).unwrap_err();
        let contextual = w.execute(a, &j).unwrap_err();
        assert_eq!(stock, "TypeMismatch");
        if comparisons.is_empty() {
            assert_eq!(contextual, "TypeMismatch");
        } else {
            assert_eq!(contextual, "Unit beta scrutinee is not the constructor");
        }
        comparisons.push(json!({"claim":j, "stock":stock, "contextual":contextual}));
    }
    println!("Three contextual programs agree at the Unit point. Checked three open comparisons.");
    Ok(json!({"programs":rows,"comparisons":comparisons}))
}

pub(super) fn dispatch() -> Result<(), String> {
    match std::env::args().nth(1).as_deref() {
        Some("issue") => issue(),
        Some("request") => request(),
        Some("receive") => receive(),
        Some("compare") => compare(),
        _ => Err("expected issue, request, receive or compare".into()),
    }
}
