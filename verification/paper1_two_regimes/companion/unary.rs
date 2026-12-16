//! One contextual argument, no public object functions. The external
//! reader performs Unit normalization and decoding before the later calls.
use super::*;
use pen_semantic_audit::{AuditDecision, verify_typed_simultaneous_substitution_v1};
use upa::{lam, v};

fn world(a: &Authority, path: &str) -> Result<World, String> {
    let w = World::reopen(a, &load(Path::new(path))?)?;
    assert_eq!(
        w.grants,
        BTreeSet::from([
            Rule::Universe,
            Rule::UnitFormation,
            Rule::UnitIntroduction,
            Rule::UnitElimination
        ])
    );
    Ok(w)
}

fn cases() -> Vec<(&'static str, Expr)> {
    let mut all = panel();
    all.push(("both_points", ask(STAR, STAR)));
    all
}

fn source() -> Vec<MetaDecl> {
    vec![md(vec![], U), md(vec![U, U], U)]
}

fn binary(e: &Expr) -> Option<(&Expr, &Expr)> {
    match e {
        Expr::UnitElim {
            base, scrutinee, ..
        } => Some((base, scrutinee)),
        _ => None,
    }
}

// The local parameter x can occur repeatedly. It is distinct from the
// ambient z and S, which are discarded by a checked context substitution.
fn encode(e: &Expr, x: &Expr) -> Expr {
    let mark = r(STAR, x.clone());
    match e {
        Expr::Meta { slot: 1, args } => r(
            x.clone(),
            r(
                x.clone(),
                r(encode(&args[0], x), r(encode(&args[1], x), mark)),
            ),
        ),
        Expr::UnitElim {
            base, scrutinee, ..
        } => r(encode(base, x), encode(scrutinee, x)),
        _ if *e == STAR => STAR,
        _ if *e == z() => mark,
        _ => panic!("Unknown source"),
    }
}

// The only contraction in the external Unit fragment is R(a,*) -> a.
fn nf(e: &Expr) -> Expr {
    if let Some((a, b)) = binary(e) {
        let (p, q) = (nf(a), nf(b));
        if q == STAR { p } else { r(p, q) }
    } else if let Expr::Meta { slot: 1, args } = e {
        ask(nf(&args[0]), nf(&args[1]))
    } else {
        e.clone()
    }
}

fn decode(e: &Expr) -> Expr {
    if *e == STAR {
        return STAR;
    }
    if *e == r(STAR, z()) {
        return z();
    }
    let (a, b) = binary(e).expect("Missing constructor");
    if *a != z() {
        return r(decode(a), decode(b));
    }
    let (tag, c) = binary(b).unwrap();
    let (left, d) = binary(c).unwrap();
    let (right, tail) = binary(d).unwrap();
    assert_eq!(tag, &z());
    assert_eq!(tail, &r(STAR, z()));
    ask(decode(left), decode(right))
}

// Compile both contexts afresh, verify the map, and compare the actual
// term image after stock lambda normalization with a public typed answer.
fn changed(
    a: &Authority,
    w: &World,
    src: &Schema,
    dst: &Schema,
    images: &[Term],
) -> Result<Value, String> {
    let src_ctx = src.context(a)?;
    let dst_ctx = dst.context(a)?;
    let map = match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &src_ctx,
        &dst_ctx,
        images,
    ) {
        AuditDecision::Proven(s) => s,
        other => return Err(format!("Unchecked substitution: {other:?}")),
    };
    let t = src.left.compile(a, &src.metas, 0)?;
    let image = map.apply(&t).ok_or("Missing image")?;
    let normal = a.check(&upa::typed(&dst_ctx, image, Term::UnitType))?;
    let expected = w.execute(a, dst)?;
    assert_eq!(json!(normal), expected["proof"]["normalized"]);
    Ok(json!({"map":map.digest(),"typing":digest(&expected)}))
}

pub(super) fn issue(a: &Authority) -> Result<(), String> {
    let w = world(a, "four.json")?;
    let mut extended = source();
    extended.push(md(vec![], U));
    let mut sent = vec![];
    let mut log = vec![];
    for (name, e) in cases() {
        w.execute(a, &typed(source(), e.clone(), U))?;
        let early = typed(extended.clone(), encode(&e, &m(2, vec![])), U);
        w.execute(a, &early)?;
        let q = encode(&e, &z()); // slot zero now denotes x alone
        let erase = [
            Term::Unit,
            lam(Term::UnitType, lam(Term::UnitType, Term::Unit)),
            v(0),
        ];
        let proof = changed(a, &w, &early, &typed(ctx(), q.clone(), U), &erase)?;
        log.push(json!({"case":name,"erasure":proof}));
        sent.push(q);
    }
    let dir = Path::new("unary");
    fs::create_dir(dir).map_err(|e| e.to_string())?;
    write(&dir.join("four.json"), &w.wire())?;
    write(&dir.join("q.json"), &json!(sent))?;
    write(Path::new("unary-issuer.json"), &json!(log))
}

fn point(e: &Expr) -> Expr {
    if let Some((a, b)) = binary(e) {
        r(point(a), point(b))
    } else {
        STAR
    }
}

// The late assignment clears z. Its codomain has one *new* variable y.
// Case zero returns y. Cases one and two use the two FixedNeutral bodies.
fn body(k: usize, a: Expr, b: Expr) -> Expr {
    if k == 0 { z() } else { fixed(k == 2, a, b) }
}

fn expand(e: &Expr, k: usize) -> Expr {
    match e {
        Expr::UnitElim {
            base, scrutinee, ..
        } => r(expand(base, k), expand(scrutinee, k)),
        Expr::Meta { slot: 1, args } => body(k, expand(&args[0], k), expand(&args[1], k)),
        _ => STAR,
    }
}

// This function receives no source, index or expected result. Public
// stock typing leaves the Unit head opaque. The reader supplies nf.
fn read_one(a: &Authority, w: &World, q: &Expr) -> Result<Value, String> {
    let open = typed(ctx(), q.clone(), U);
    let result = w.execute(a, &open)?;
    assert_eq!(
        result["proof"]["normalized"]["term"],
        json!(q.compile(a, &ctx(), 0)?)
    );
    let at_point = point(q);
    let closed = changed(
        a,
        w,
        &open,
        &typed(vec![], at_point.clone(), U),
        &[Term::Unit],
    )?;
    assert_eq!(nf(&at_point), STAR);
    let decoded = decode(&nf(q));
    let recovered = typed(source(), decoded.clone(), U);
    w.execute(a, &recovered)?;
    let mut replies = vec![];
    for k in 0..3 {
        let b = body(k, local(1), local(0)).compile(a, &ctx(), 2)?;
        let map = [Term::Unit, lam(Term::UnitType, lam(Term::UnitType, b))];
        let actual = expand(&decoded, k);
        let proof = changed(a, w, &recovered, &typed(ctx(), actual.clone(), U), &map)?;
        let answer = nf(&actual);
        w.execute(a, &typed(ctx(), answer.clone(), U))?;
        replies.push(json!({"result":answer,"checked_raw":proof}));
    }
    Ok(json!({"decoded":decoded,"closed":closed,"replies":replies}))
}

pub(super) fn receive(a: &Authority) -> Result<(), String> {
    let w = world(a, "four.json")?;
    let qs: Vec<Expr> = read("q.json")?;
    let answers = qs
        .iter()
        .map(|q| read_one(a, &w, q))
        .collect::<Result<Vec<_>, _>>()?;
    write(Path::new("answers.json"), &json!(answers))
}

pub(super) fn compare(a: &Authority) -> Result<(), String> {
    let w = world(a, "four.json")?;
    let answers: Vec<Value> = read("unary/answers.json")?;
    assert_eq!(answers.len(), cases().len());
    assert_eq!(
        answers
            .iter()
            .map(|r| r["decoded"].to_string())
            .collect::<BTreeSet<_>>()
            .len(),
        10
    );
    for ((_, src), row) in cases().iter().zip(&answers) {
        assert_eq!(row["decoded"], json!(nf(src)));
        for k in 0..3 {
            assert_eq!(row["replies"][k]["result"], json!(nf(&expand(src, k))));
        }
    }
    // Both wires are individually well typed. Swapping only the receipts
    // loses the linkage to their sources at the fresh constant client.
    let qs: Vec<Expr> = read("unary/q.json")?;
    for (i, j) in [(0, 10), (10, 0)] {
        let other = read_one(a, &w, &qs[j])?;
        assert_ne!(
            other["replies"][0]["result"],
            answers[i]["replies"][0]["result"]
        );
    }
    assert_eq!(answers[0]["replies"][0]["result"], json!(STAR));
    assert_eq!(answers[10]["replies"][0]["result"], json!(z()));
    // The point-collapse assertion uses external contraction. Stock
    // equality alone would already fail on the closed code for the mark.
    let eq = equation(vec![], point(&qs[1]), STAR, U);
    assert_eq!(a.check(&eq.compile(a)?).unwrap_err(), "TypeMismatch");
    w.transport(a, &eq, &eq.transport()?)?;
    println!(
        "Four grants: 11 unary receipts recover 10 source normal forms and all 33 late answers. Both swapped receipts fail linkage."
    );
    Ok(())
}
