//! When can the image of a supplied contextual operation be observed?
//! Reuse the archive, beta authority and substitution checker from generic.rs.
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
            let rule = &modules["modules"][4];
            assert_eq!(rule["rule"], json!(Rule::Functions));
            assert_eq!(extended.publish(&a, rule)?, 1);
            let five = World::reopen(&a, &extended.wire())?;
            let call = typed(
                fresh(vec![predicate(), md(vec![UT, family(local(0))], family(C))]),
                m(1, vec![var(2), var(3)]),
                family(C),
            );
            let given = four.execute(&a, &call)?;
            let same = expansion(&a, &upa, &four, &call)?;
            let hidden = point(&a, &upa, &four, &five, &call)?;
            let panel = selector(&a, &upa, &four, &five, &call)?;
            assert_eq!(upa.wire(), old["UPA"]);
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(five.wire(), extended.wire());
            write(
                Path::new("reflect.json"),
                &json!({
                    "given":given,"expansion":same,"point":hidden,"selector":panel
                }),
            )
        }
        _ => Err("expected issue or replay".into()),
    }
}
fn var(i: usize) -> Expr {
    m(i, vec![])
}
fn predicate() -> MetaDecl {
    md(vec![UT], s(0))
}
fn fresh(mut ms: Vec<MetaDecl>) -> Vec<MetaDecl> {
    let n = ms.len();
    ms.push(md(vec![], UT));
    ms.push(md(vec![], family(var(n))));
    ms
}
fn arrow() -> Expr {
    p(family(local(0)), family(C))
}
fn identity_at_point() -> Expr {
    l(family(C), local(0))
}
fn h(z: Expr) -> Expr {
    ue(arrow(), identity_at_point(), z)
}
fn function(a: &Authority, four: &World, five: &World, s: &Schema) -> Result<Value, String> {
    let unavailable = four.execute(a, s).unwrap_err();
    assert_eq!(unavailable, "unavailable public rules: [Functions]");
    let grant = five.execute(a, s)?;
    assert_eq!(
        grant["proof"]["normalized"],
        json!(a.check(&s.compile(a)?)?)
    );
    Ok(json!({"four":unavailable,"five":grant}))
}
// Assign P and K in the earlier prefix. Only afterwards introduce z and b.
fn assign(a: &Authority, call: &Schema, dst: &[MetaDecl], k: Expr) -> Result<Sub, String> {
    let src = DependentContext(call.context(a)?.0[..2].to_vec());
    let dstctx = typed(dst.to_vec(), C, UT).context(a)?;
    let image = k.compile(a, dst, 0)?;
    map(a, &src, &dstctx, &[v(dst.len() as u32 - 1), image])
}
fn expose(a: &Authority, s: &Sub) -> Result<Sub, String> {
    let n = s.source_context().0.len() as u32;
    lift(a, &lift(a, s, &U)?, &app(v(n), v(0)))
}

// Expand the neutral K into a pair of lambdas, with a saturated K in
// the body. This substitution preserves every exposed application here.
fn expansion(a: &Authority, w: &upa::World, c: &World, call: &Schema) -> Result<Value, String> {
    let dst = &call.metas[..2];
    // An unapplied K is available in the compiled telescope only.
    let base = DependentContext(call.context(a)?.0[..2].to_vec());
    let neutral = map(a, &base, &base, &[v(1), v(0)])?;
    let expanded = assign(
        a,
        call,
        dst,
        l(UT, l(family(local(0)), m(1, vec![local(1), local(0)]))),
    )?;
    assert_ne!(neutral.digest(), expanded.digest());
    let at = |f: &Sub| f.images()[1].clone();
    let prefix = neutral.target_context();
    let kty = pen_m1_open::shift(&prefix.0[1], 1, 0);
    let whole = observer(a, prefix, kty, &at(&neutral), &at(&expanded), false)?;
    let one = lift(a, &neutral, &U)?;
    let one_eta = lift(a, &expanded, &U)?;
    let part = |f: &Sub| app(at(f), v(0));
    let pty = pi(app(v(2), v(0)), app(v(3), PT));
    let partial = observer(
        a,
        one.target_context(),
        pty,
        &part(&one),
        &part(&one_eta),
        false,
    )?;
    let mut attempt = call.clone();
    attempt.left = m(1, vec![var(2)]);
    let arity = c.execute(a, &attempt).unwrap_err();
    assert_eq!(arity, "wrong contextual metavariable arity");

    let opened = expose(a, &expanded)?;
    let j = call.compile(a)?;
    let image = apply(&opened, &j);
    assert_ne!(j, image);
    assert_eq!(w.use_term(&j)?, w.use_term(&image)?);
    let ctx = opened.target_context();
    let saturated = observer(
        a,
        ctx,
        parts(&j).1.clone(),
        parts(&j).0,
        parts(&image).0,
        true,
    )?;

    // An actual constructor receipt whose method is K[z,b].
    let q = equation(
        call.metas.clone(),
        ue(family(C), call.left.clone(), C),
        call.left.clone(),
        family(C),
    );
    let cert = c.transport(a, &q, &q.transport()?)?;
    let proof = &cert["proof"]["upa_transport"];
    let beta = &proof["beta_instance"];
    let terms: Vec<Term> = decode(&beta["images"])?;
    let original: OpenJudgment = decode(&beta["conclusion"])?;
    let original_map = map(a, a.clause().context(), ctx, &terms)?;
    assert_eq!(apply(&original_map, &a.beta()), original);
    // Substitute first, without beta normalization of the resulting
    // equation. The exact receipt check sees its altered method.
    let unsimplified = apply(&opened, &original);
    assert_ne!(original, unsimplified);
    let raw_terms = terms.iter().map(|t| subst(&opened, t)).collect::<Vec<_>>();
    let refusal = w
        .instance(ctx, &raw_terms, &unsimplified)
        .err()
        .ok_or("raw claim silently normalized")?;
    assert_eq!(refusal, "equation is not the authenticated beta instance");
    let simplified = compose(a, &original_map, &opened)?;
    assert_eq!(simplified.digest(), original_map.digest());
    let replay = apply(&simplified, &a.beta());
    assert_eq!(replay, original);
    let i = w.instance(ctx, simplified.images(), &replay)?;
    assert_eq!(i.transport(a, &i.transport_goal())?, *proof);

    // Lift over the actual dependent predicate and its dependent evidence.
    let wire: DependentContext = decode(&proof["evidence_context"])?;
    assert_eq!(wire.0.len(), 6);
    let over_f = lift(a, &opened, &wire.0[4])?;
    let over_q = lift(a, &over_f, &wire.0[5])?;
    // The raw receipt uses (λ_.P(*))(*) as the predicate domain.
    // Lifting and simultaneous assignment both normalize that entry.
    let vars = (0..6).rev().map(v).collect::<Vec<_>>();
    let checked = map(a, &wire, &wire, &vars)?;
    let ec = checked.source_context().clone();
    assert_ne!(ec.0[4], wire.0[4]);
    assert_eq!(over_q.source_context(), &ec);
    assert_eq!(over_q.target_context(), &ec);
    let src: Term = decode(&proof["source_type"])?;
    let tgt: Term = decode(&proof["target_type"])?;
    let bridge = |e: &Term| a.check(&eq(&ec, e.clone(), subst(&over_q, e), u(0)));
    let left = bridge(&src)?;
    let right = bridge(&tgt)?;
    let input = upa::typed(&ec, v(0), src);
    assert_eq!(a.check(&input)?, a.check(&apply(&over_q, &input))?);
    let output = upa::typed(&ec, v(0), tgt);
    assert_eq!(a.check(&output).unwrap_err(), "TypeMismatch");
    assert_eq!(
        a.check(&apply(&over_q, &output)).unwrap_err(),
        "TypeMismatch"
    );
    println!(
        "K and eta K differ at arity 0 and 1. At arity 2 both evidence types agree. Normalized composition restores the exact receipt."
    );
    Ok(
        json!({"neutral":show(&neutral),"expanded":show(&expanded),"whole":whole,
       "partial":partial,"arity":arity,"exposed":show(&opened),"image":image,"saturated":saturated,
       "receipt":cert,"unsimplified":unsimplified,"raw_error":refusal,"composed":show(&simplified),
       "original":show(&original_map),"lifted":show(&over_q),"source":left,"target":right}),
    )
}

// The hidden assignment from the free-return test. At the point the
// payload has the right type, yet stock beta does not reduce the Unit head.
fn point(
    a: &Authority,
    w: &upa::World,
    four: &World,
    five: &World,
    call: &Schema,
) -> Result<Value, String> {
    let pred = vec![predicate()];
    let prefix = assign(a, call, &pred, l(UT, h(local(0))))?;
    let open = expose(a, &prefix)?;
    let direct = typed(fresh(pred.clone()), ap(h(var(1)), var(2)), family(C));
    let expanded = apply(&open, &call.compile(a)?);
    assert_eq!(w.use_term(&expanded)?, a.check(&direct.compile(a)?)?);
    let unavailable = function(a, four, five, &direct)?;
    let mut wrong = direct.clone();
    wrong.left = var(2);
    assert_eq!(four.execute(a, &wrong).unwrap_err(), "TypeMismatch");
    let fixed = typed(vec![predicate(), md(vec![], family(C))], var(1), family(C));
    let available = four.execute(a, &fixed)?;
    let ctx = fixed.context(a)?;
    let restrict = map(a, open.target_context(), &ctx, &[v(1), PT, v(0)])?;
    let final_map = compose(a, &open, &restrict)?;
    let endpoint = w.use_term(&apply(&final_map, &call.compile(a)?))?;
    let typed_payload = fixed.compile(a)?;
    let compare = observer(
        a,
        &ctx,
        parts(&endpoint).1.clone(),
        parts(&endpoint).0,
        parts(&typed_payload).0,
        false,
    )?;
    let beta = equation(pred, h(C), identity_at_point(), p(family(C), family(C)));
    let gate = four.execute(a, &beta).unwrap_err();
    assert_eq!(gate, "unavailable public rules: [Functions]");
    let cert = five.transport(a, &beta, &beta.transport()?)?;
    println!(
        "At the point the payload checks, but is not stock equal to h(*)b. The h(*) constructor receipt requires Functions."
    );
    Ok(
        json!({"prefix":show(&prefix),"generic":unavailable,"restriction":show(&restrict),
        "endpoint":endpoint,"payload":available,"comparison":compare,"gate":gate,"receipt":cert}),
    )
}

// Earlier prefix P,v,w,S. S takes two P(*) inputs. Both K images are
// assigned before z,b exist. Only the second uses the arrow motive.
fn selector(
    a: &Authority,
    w: &upa::World,
    four: &World,
    five: &World,
    call: &Schema,
) -> Result<Value, String> {
    let seed = md(vec![], family(C));
    let ms = vec![
        predicate(),
        seed.clone(),
        seed,
        md(vec![family(C), family(C)], family(C)),
    ];
    let select = |x, y| m(3, vec![x, y]);
    let short = select(var(1), var(2));
    let long = |z, b| select(var(1), select(ap(h(z), b), var(2)));
    let implementation = |e| l(UT, l(family(local(0)), e));
    let visible = assign(a, call, &ms, implementation(short.clone()))?;
    let hidden = assign(a, call, &ms, implementation(long(local(1), local(0))))?;
    let raw = call.compile(a)?;
    let plain = typed(fresh(ms.clone()), short, family(C));
    let complex = typed(plain.metas.clone(), long(var(4), var(5)), family(C));
    let present = four.execute(a, &plain)?;
    let requires = function(a, four, five, &complex)?;
    let first = expose(a, &visible)?;
    let second = expose(a, &hidden)?;
    let j = w.use_term(&apply(&first, &raw))?;
    let k = w.use_term(&apply(&second, &raw))?;
    assert_eq!(j, plain.compile(a)?);
    assert_eq!(k, complex.compile(a)?);
    let ctx = first.target_context();
    let difference = observer(a, ctx, parts(&j).1.clone(), parts(&j).0, parts(&k).0, false)?;
    let prefix = visible.target_context();
    let seeds = DependentContext(prefix.0[..3].to_vec());
    let mut rows = vec![];
    for (label, i) in [("first", 1), ("second", 0)] {
        // The same selector assignment acts at both nested calls.
        let body = l(family(C), l(family(C), local(i))).compile(a, &ms[..3], 0)?;
        let sigma = map(a, prefix, &seeds, &[v(2), v(1), v(0), body])?;
        let left = compose(a, &visible, &sigma)?;
        let right = compose(a, &hidden, &sigma)?;
        assert_eq!(show(&left), show(&right));
        let lifted = expose(a, &sigma)?;
        let first_final = compose(a, &first, &lifted)?;
        let second_final = compose(a, &second, &lifted)?;
        assert_eq!(show(&first_final), show(&second_final));
        assert_eq!(show(&first_final), show(&expose(a, &left)?));
        let expected = typed(
            fresh(ms[..3].to_vec()),
            var(if i == 1 { 1 } else { 2 }),
            family(C),
        );
        let public = four.execute(a, &expected)?;
        let output = expected.compile(a)?;
        for image in [
            apply(&first_final, &raw),
            apply(&second_final, &raw),
            apply(&lifted, &j),
            apply(&lifted, &k),
        ] {
            assert_eq!(w.use_term(&image)?, output);
        }
        rows.push(
            json!({"branch":label,"projection":show(&sigma),"common_prefix":show(&left),
            "common_lift":show(&first_final),"public":public}),
        );
    }
    println!(
        "Both projections merge the complete K assignments, even before z,b. At a fresh S the two applications differ."
    );
    Ok(
        json!({"visible":show(&visible),"hidden":show(&hidden),"open":present,
        "complex":requires,"difference":difference,"projections":rows}),
    )
}
