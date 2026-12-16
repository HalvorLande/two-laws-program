//! Native higher-order receipts. The receiver has the five-grant world,
//! serialized lambda expressions and the two fixed probes. Source examples
//! and expected answers are used only by the issuer and comparison process.
use super::*;
use Expr::{Unit as STAR, UnitType as U};
use upa::Authority;
mod unary;

fn z() -> Expr {
    m(0, vec![])
}
fn ctx() -> Vec<MetaDecl> {
    vec![md(vec![], U)]
}
fn op() -> Expr {
    p(U, p(U, U))
}
fn code() -> Expr {
    p(op(), U)
}
fn r(a: Expr, b: Expr) -> Expr {
    ue(U, a, b)
}
fn ask(a: Expr, b: Expr) -> Expr {
    m(1, vec![a, b])
}
fn nest(a: Expr, b: Expr) -> Expr {
    r(a, r(b, z()))
}

// FixedNeutral at the sole selector label (index zero).
fn fixed(tagged: bool, a: Expr, b: Expr) -> Expr {
    nest(if tagged { z() } else { STAR }, nest(a, b))
}

fn probe(tagged: bool) -> Expr {
    l(U, l(U, fixed(tagged, local(1), local(0))))
}

fn panel() -> Vec<(&'static str, Expr)> {
    let u = ask(STAR, z());
    let repeated = ask(u.clone(), u.clone());
    vec![
        ("point", STAR),
        ("mark", z()),
        ("single", u.clone()),
        ("repeated", repeated.clone()),
        ("plain_copy", fixed(false, STAR, z())),
        ("tagged_copy", fixed(true, STAR, z())),
        ("outer_R", r(u.clone(), z())),
        ("mixed", ask(r(STAR, z()), r(z(), u.clone()))),
        ("repeated_R", r(repeated, u.clone())),
        ("constructor", r(u, STAR)),
    ]
}

// No binder occurs in any argument of this grammar. The motive of R
// is constant Unit. z remains a free contextual variable throughout.
fn bind(e: &Expr) -> Expr {
    match e {
        Expr::Meta { slot: 1, args } if args.len() == 2 => {
            ap(ap(local(0), bind(&args[0])), bind(&args[1]))
        }
        Expr::UnitElim {
            base, scrutinee, ..
        } => r(bind(base), bind(scrutinee)),
        _ if *e == STAR || *e == z() => e.clone(),
        _ => panic!("Outside the one-selector source"),
    }
}

// Direct substitution in the old grammar, with no object lambdas.
fn view(e: &Expr, tag: bool) -> Expr {
    match e {
        Expr::Meta { slot: 1, args } if args.len() == 2 => {
            fixed(tag, view(&args[0], tag), view(&args[1], tag))
        }
        Expr::UnitElim {
            base, scrutinee, ..
        } => r(view(base, tag), view(scrutinee, tag)),
        _ if *e == STAR || *e == z() => e.clone(),
        _ => panic!("Outside the one-selector source"),
    }
}

fn read<T: serde::de::DeserializeOwned>(path: &str) -> Result<T, String> {
    serde_json::from_value(load(Path::new(path))?).map_err(|e| e.to_string())
}

fn digest(proof: &Value) -> Value {
    json!(Digest::of_domain_bytes(
        "functional-proof",
        &serde_json::to_vec(proof).unwrap()
    ))
}

fn refused(w: &World, a: &Authority, s: &Schema, reason: &str) -> Value {
    let bad = deny("public check", w.execute(a, s));
    assert_eq!(bad["reason"], reason);
    bad
}

const NO_FUNCTIONS: &str = "unavailable public rules: [Functions]";

fn issue(a: &Authority) -> Result<(), String> {
    let packet = a.packet()?;
    let mut w = World::empty();
    for rule in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert_eq!(w.publish(a, &certify(a, rule, &packet)?)?, 1);
    }
    write(Path::new("four.json"), &w.wire())?;
    let four = World::reopen(a, &w.wire())?;
    assert_eq!(w.publish(a, &certify(a, Rule::Functions, &packet)?)?, 1);
    assert_eq!(w.next(), vec![Rule::Sums]);
    let dir = Path::new("receiver");
    fs::create_dir(dir).map_err(|e| e.to_string())?;
    write(&dir.join("five.json"), &w.wire())?;
    let mut receipts = vec![];
    let mut log = vec![];
    for (name, e) in panel() {
        let mut source = ctx();
        source.push(md(vec![U, U], U));
        let open = typed(source.clone(), e.clone(), U);
        let old = four.execute(a, &open)?;
        let reified = open.reify_family(1)?;
        assert_eq!(open.compile(a)?, reified.compile(a)?);
        refused(&four, a, &reified, NO_FUNCTIONS);
        w.execute(a, &reified)?;
        let body = bind(&e);
        // Moving the final contextual S under a lambda preserves the
        // compiled body, including all de Bruijn references to z.
        assert_eq!(e.compile(a, &source, 0)?, body.compile(a, &ctx(), 1)?);
        let receipt = l(op(), body);
        let claim = typed(ctx(), receipt.clone(), code());
        let no = refused(&four, a, &claim, NO_FUNCTIONS);
        let yes = w.execute(a, &claim)?;
        assert_eq!(yes["proof"]["kind"], "native_kernel");
        receipts.push(receipt);
        log.push(json!({"name":name,"source":open,"old_typing":digest(&old),
            "four":no,"five_typing":digest(&yes)}));
    }
    write(&dir.join("expressions.json"), &json!(receipts))?;
    write(Path::new("issuer.json"), &json!(log))
}

fn receive(a: &Authority) -> Result<(), String> {
    let w = World::reopen(a, &load(Path::new("five.json"))?)?;
    assert_eq!(w.next(), vec![Rule::Sums]);
    let receipts: Vec<Expr> = read("expressions.json")?;
    let mut results = vec![];
    for f in receipts {
        w.execute(a, &typed(ctx(), f.clone(), code()))?;
        let mut pair = vec![];
        for b in [false, true] {
            let test = probe(b);
            w.execute(a, &typed(ctx(), test.clone(), op()))?;
            let app = typed(ctx(), ap(f.clone(), test), U);
            let response = w.execute(a, &app)?;
            assert_eq!(response["proof"]["kind"], "native_kernel");
            let value = &response["proof"]["normalized"]["term"];
            assert!(!value.is_null());
            pair.push(json!({"term":value,"proof":digest(&response)}));
        }
        results.push(pair);
    }
    write(Path::new("answers.json"), &json!(results))
}

// Public conversion in the context z, Q:[U]U0, d:Q(actual).
fn predicate(actual: Expr, expected: Expr) -> Schema {
    let mut c = ctx();
    c.push(md(vec![U], s(0)));
    c.push(md(vec![], m(1, vec![actual])));
    typed(c, m(2, vec![]), m(1, vec![expected]))
}

fn constructor(a: &Authority, w: &World, expected: Expr, right: Expr) -> Result<Value, String> {
    let eq = equation(ctx(), r(expected, STAR), right, U);
    let proof = w.transport(a, &eq, &eq.transport()?)?;
    assert_eq!(proof["proof"]["kind"], "authenticated_unit_transport");
    assert_eq!(
        proof["equation_proof"]["proof"]["kind"],
        "authenticated_unit_beta"
    );
    assert_eq!(proof["equation_proof"]["stock_kernel_accepts"], false);
    Ok(digest(&proof))
}

fn compare(a: &Authority) -> Result<(), String> {
    let four = World::reopen(a, &load(Path::new("four.json"))?)?;
    let five = World::reopen(a, &load(Path::new("receiver/five.json"))?)?;
    let fs: Vec<Expr> = read("receiver/expressions.json")?;
    let results: Vec<Vec<Value>> = read("receiver/answers.json")?;
    assert_eq!(panel().len(), results.len());
    assert_eq!(fs.len(), results.len());
    let mut log = vec![];
    let mut all = BTreeSet::new();
    let mut redex = vec![];
    for (i, (name, src)) in panel().into_iter().enumerate() {
        let mut pair = vec![];
        let mut checked = vec![];
        for (j, tag) in [false, true].into_iter().enumerate() {
            let test = probe(tag);
            refused(&four, a, &typed(ctx(), test.clone(), op()), NO_FUNCTIONS);
            let app = ap(fs[i].clone(), test);
            let typing = typed(ctx(), app.clone(), U);
            let no = refused(&four, a, &typing, NO_FUNCTIONS);
            assert_eq!(digest(&five.execute(a, &typing)?), results[i][j]["proof"]);
            let expected = view(&src, tag);
            let old = four.execute(a, &typed(ctx(), expected.clone(), U))?;
            let actual = &results[i][j]["term"];
            assert_eq!(actual, &old["proof"]["normalized"]["term"]);
            assert_eq!(actual, &json!(expected.compile(a, &ctx(), 0)?));
            pair.push(actual.clone());
            // A stock equality checks. A direct CRP equation mentioning
            // Unit elimination routes to the narrower constructor profile.
            let eq = equation(ctx(), app.clone(), expected.clone(), U);
            let native = a.check(&eq.compile(a)?)?;
            let direct = refused(&five, a, &eq, "outside registered Unit equation profile");
            let q = predicate(app.clone(), expected.clone());
            let converted = five.execute(a, &q)?;
            let wrong = if expected == z() { STAR } else { z() };
            let crossed = refused(&five, a, &predicate(app.clone(), wrong), "TypeMismatch");
            let transport = constructor(a, &five, expected.clone(), app.clone())?;
            if name == "constructor" {
                // The stock result still contains R(view(u),*). Only the
                // authenticated point equation takes this to view(u).
                let base = view(&ask(STAR, z()), tag);
                assert_eq!(expected, r(base.clone(), STAR));
                let denied = refused(
                    &five,
                    a,
                    &predicate(app.clone(), base.clone()),
                    "TypeMismatch",
                );
                let extra = constructor(a, &four, base.clone(), base)?;
                redex.push(json!({"stock":denied,"authenticated":extra}));
            }
            checked.push(
                json!({"tagged":tag,"four":no,"stock":digest(&json!(native)),
                "direct_public_equation":direct,"converted_Q":digest(&converted),
                "crossed_Q":crossed,"constructor_transport":transport}),
            );
        }
        assert!(all.insert(serde_json::to_string(&pair).unwrap()));
        log.push(json!({"source":name,"checks":checked}));
    }
    // The two literal copies agree with S(*,z) on opposite single probes.
    for (j, k) in [(0, 4), (1, 5)] {
        assert_eq!(results[2][j]["term"], results[k][j]["term"]);
        assert_ne!(results[2][1 - j]["term"], results[k][1 - j]["term"]);
    }
    for j in 0..2 {
        assert_ne!(results[2][j]["term"], results[3][j]["term"]);
        assert_ne!(results[2][j]["term"], results[9][j]["term"]);
    }
    assert_eq!(all.len(), 10);
    write(
        Path::new("functional.json"),
        &json!({"cases":log,"constructor_control":redex,
        "distinct_stock_pairs":all.len(),"identity":identity()}),
    )?;
    println!(
        "Ten function receipts applied to two fixed probes. All 20 raw images, Q conversions and authenticated transports agree."
    );
    println!(
        "Four grants refuse the function terms. Direct application equations lie outside the public Unit equation profile."
    );
    Ok(())
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    match std::env::args().nth(1).as_deref() {
        Some("issue") => issue(&a),
        Some("receive") => receive(&a),
        Some("check") => compare(&a),
        Some("unary-issue") => unary::issue(&a),
        Some("unary-read") => unary::receive(&a),
        Some("unary-check") => unary::compare(&a),
        _ => Err("Expected issue, receive or check".into()),
    }
}
