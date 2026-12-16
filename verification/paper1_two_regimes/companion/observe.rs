//! A common checked beta transport, two typed maps, and a fixed client.
use super::*;
use Expr::{Unit as PT, UnitType as U};
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Map, compose_typed_substitutions_v1,
    verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, lam, v};

fn r(base: Expr, t: Expr) -> Expr {
    ue(U, base, t)
}
fn digest(p: &Value) -> Value {
    json!(Digest::of_domain_bytes(
        "observation",
        &serde_json::to_vec(p).unwrap()
    ))
}
fn table(a: &Authority) -> Result<World, String> {
    let mut w = World::empty();
    let unit = a.packet()?;
    for rule in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        w.publish(a, &certify(a, rule, &unit)?)?;
    }
    write(Path::new("four.json"), &w.wire())?;
    World::reopen(a, &load(Path::new("four.json"))?)
}

// Each image is checked in its dependent target telescope. At the
// specializations here the predicate in the authenticated source becomes
// constant, so both its input and output types are also stock convertible.
fn change(a: &Authority, src: &Schema, dst: &Schema, images: &[Term]) -> Result<Map, String> {
    let c = dst.context(a)?;
    let f = match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &src.context(a)?,
        &c,
        images,
    ) {
        AuditDecision::Proven(f) => f,
        x => return Err(format!("Unverified substitution {x:?}")),
    };
    let apply = |t: &Term| f.apply(t).ok_or("Missing typed image");
    let OpenJudgment::HasType { term, ty, .. } = src.compile(a)? else {
        unreachable!()
    };
    let OpenJudgment::HasType { term: t, ty: u, .. } = dst.compile(a)? else {
        unreachable!()
    };
    a.check(&upa::eq(&c, apply(&ty)?, u.clone(), upa::u(0)))?;
    a.check(&upa::eq(&c, apply(&term)?, t, u))?;
    Ok(f)
}
fn compose(a: &Authority, f: &Map, g: &Map) -> Result<Map, String> {
    match compose_typed_substitutions_v1(a.b.kernel(), a.signature(), f, g) {
        AuditDecision::Proven(h) => Ok(h),
        x => Err(format!("Unverified composition {x:?}")),
    }
}

// B = P:[U]U0, k:P(R(*,*)) |- k:P(*). Choose the image of P
// constant at the output type and the image of k the output term.
// This construction depends on a separately checked solution.
fn from_beta(a: &Authority, b: &Schema, t: &Schema) -> Result<Map, String> {
    let family = lam(Term::UnitType, t.ty.compile(a, &t.metas, 1)?);
    let witness = t.left.compile(a, &t.metas, 0)?;
    change(a, b, t, &[family, witness])
}

fn endpoints() -> [Schema; 2] {
    let u = m(0, vec![PT, PT]);
    let target = m(0, vec![u.clone(), u.clone()]);
    let c = vec![
        md(vec![U, U], U),
        md(vec![U], s(0)),
        md(vec![], m(1, vec![u.clone()])),
    ];
    let d = m(2, vec![]);
    let motive = m(1, vec![m(0, vec![local(0), local(0)])]);
    [
        typed(c.clone(), d.clone(), m(1, vec![u.clone()])),
        typed(c, ue(motive, d, u), m(1, vec![target])),
    ]
}

fn refusal(r: Result<Value, String>, reason: &str) {
    assert_eq!(r.unwrap_err(), reason)
}
fn confirmed(a: &Authority, w: &World, g: &Schema) -> Result<Value, String> {
    let p = w.transport(a, g, &g.transport()?)?;
    assert_eq!(p["proof"]["kind"], "authenticated_unit_transport");
    assert_eq!(
        p["equation_proof"]["proof"]["kind"],
        "authenticated_unit_beta"
    );
    Ok(p)
}

// An externally selected four-grant question. Keep the RHS d fixed,
// then ask the same rule about the other output with its own RHS.
fn observe(a: &Authority, w: &World, t: &[Schema; 2], point: bool) -> Result<Value, String> {
    let d = t[0].left.clone();
    let result = t[1].left.clone();
    let c = t[0].metas.clone();
    let request = |x: Expr, z: Expr| equation(c.clone(), r(x, PT), z, U);
    let held = request(d.clone(), d.clone());
    let other = request(result.clone(), result.clone());
    let crossed = request(result.clone(), d.clone());
    let yes = confirmed(a, w, &held)?;
    let separate = confirmed(a, w, &other)?;
    refusal(w.execute(a, &crossed), "TypeMismatch");
    refusal(
        w.transport(a, &crossed, &crossed.transport()?),
        "TypeMismatch",
    );
    refusal(
        w.transport(a, &other, &held.transport()?),
        "transport claim is not the contextual equation consequence",
    );
    let direct = equation(c.clone(), result.clone(), d.clone(), U);
    assert_eq!(a.check(&direct.compile(a)?).unwrap_err(), "TypeMismatch");
    let status = if point {
        assert_eq!(direct, held);
        digest(&confirmed(a, w, &direct)?)
    } else {
        let why = "Unit beta scrutinee is not the constructor";
        refusal(w.execute(a, &direct), why);
        json!(why)
    };
    // A second ordinary observation. No equality or proof rule is
    // requested: test the same variable e:H(d) at H(returned).
    let mut telescope = c;
    let i = telescope.len();
    telescope.push(md(vec![U], s(0)));
    telescope.push(md(vec![], m(i, vec![d])));
    let mut consumer = typed(telescope, m(i + 1, vec![]), m(i, vec![t[0].left.clone()]));
    let old = w.execute(a, &consumer)?;
    consumer.ty = m(i, vec![result]);
    refusal(w.execute(a, &consumer), "TypeMismatch");
    Ok(
        json!({"fixed":held,"fixed_transport":digest(&yes),"separate":other,
        "separate_transport":digest(&separate),"crossed":crossed,"crossed_result":"TypeMismatch",
        "direct":direct,"stock_direct":"TypeMismatch","public_direct":status,
        "reused":digest(&old),"changed_type":consumer,"changed_result":"TypeMismatch"}),
    )
}

// Verify the two compositions into one common final telescope. It
// contains fresh y,x whether or not they are used in a particular test.
fn row(
    a: &Authority,
    w: &World,
    base: &Schema,
    open: &[Schema; 2],
    first: &[Map; 2],
    point: bool,
    seed: bool,
) -> Result<Value, String> {
    let c = vec![md(vec![], U), md(vec![], U)];
    let z = if point { PT } else { m(0, vec![]) };
    let d = if seed { PT } else { m(1, vec![]) };
    let image = if point { Term::Unit } else { v(3) };
    let op = lam(Term::UnitType, lam(Term::UnitType, image));
    let family = lam(Term::UnitType, Term::UnitType);
    let variable = if seed { Term::Unit } else { v(0) };
    let images = [op, family, variable];
    let results = [typed(c.clone(), d.clone(), U), typed(c, r(d, z), U)];
    let mut maps = vec![];
    for i in 0..2 {
        let p = w.execute(a, &results[i])?;
        let second = change(a, &open[i], &results[i], &images)?;
        let composite = compose(a, &first[i], &second)?;
        let direct = from_beta(a, base, &results[i])?;
        assert_eq!(direct, composite);
        maps.push(json!({"typed":digest(&p),"specialization":second.digest(),
            "composite":composite.digest(),"images":composite.images(),"direct":direct.digest()}));
    }
    assert_eq!(maps[0]["specialization"], maps[1]["specialization"]);
    let k = from_beta(a, base, &results[0])?;
    let h = from_beta(a, base, &results[1])?;
    assert_eq!(k.apply(&v(1)), h.apply(&v(1)));
    assert_ne!(k.apply(&v(0)), h.apply(&v(0)));
    Ok(
        json!({"constant_point":point,"point_evidence":seed,"images":images,
        "results":results,"maps":maps,"local":observe(a,w,&results,point)?}),
    )
}

// Retain only y:U, Q=constant U, d=*. The old variable and the image
// R(*,y) determine two different constants for S in that same context.
fn moved(a: &Authority, w: &World, open: &Schema) -> Result<Value, String> {
    let c = vec![md(vec![], U)];
    let y = m(0, vec![]);
    let new = r(PT, y.clone());
    let wire = [
        typed(c.clone(), r(PT, y.clone()), U),
        typed(c.clone(), r(PT, new.clone()), U),
    ];
    let cases = [y, new.clone()];
    let mut assignments = vec![];
    for i in 0..2 {
        w.execute(a, &wire[i])?;
        let index = cases[i].compile(a, &c, 2)?;
        let images = [
            lam(Term::UnitType, lam(Term::UnitType, index)),
            lam(Term::UnitType, Term::UnitType),
            Term::Unit,
        ];
        assignments.push(change(a, open, &wire[i], &images)?);
    }
    let reindex = change(a, &wire[0], &wire[1], &[new.compile(a, &c, 0)?])?;
    assert_eq!(compose(a, &assignments[0], &reindex)?, assignments[1]);
    let left = assignments[0].images();
    let right = assignments[1].images();
    assert_ne!(left[0], right[0]);
    assert_eq!(left[1..], right[1..]);
    assert_eq!(wire[0].metas, wire[1].metas);
    assert_eq!(wire[0].ty, wire[1].ty);
    Ok(
        json!({"first":left,"second":right,"change":reindex.digest(),
        "composite":assignments[1].digest(),"results":wire,"local":observe(a,w,&wire,false)?}),
    )
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let w = table(&a)?;
    let wire = w.wire();
    let beta = equation(vec![], r(PT, PT), PT, U);
    let authority = confirmed(&a, &w, &beta)?;
    let base = beta.transport()?;
    let terms = endpoints();
    for t in &terms {
        w.execute(&a, t)?;
    }
    assert_eq!(w.grants.len(), 4);
    assert!(w.next().contains(&Rule::Functions));
    let reified = terms[1].reify_family(0)?;
    assert_eq!(terms[1].compile(&a)?, reified.compile(&a)?);
    let denied = deny("object operation", w.execute(&a, &reified));
    assert_eq!(denied["reason"], "unavailable public rules: [Functions]");
    let mut reuse = terms[1].clone();
    reuse.left = terms[0].left.clone();
    refusal(w.execute(&a, &reuse), "TypeMismatch");
    let f = [
        from_beta(&a, &base, &terms[0])?,
        from_beta(&a, &base, &terms[1])?,
    ];
    assert_ne!(f[0].apply(&v(1)), f[1].apply(&v(1)));
    let mut rows = vec![];
    for point in [false, true] {
        for seed in [false, true] {
            rows.push(row(&a, &w, &base, &terms, &f, point, seed)?);
        }
    }
    let variable_change = moved(&a, &w, &terms[1])?;
    two(&a, &w)?;
    assert_eq!(wire, w.wire());
    write(
        Path::new("observe.json"),
        &json!({"authority":authority,"base":base,
        "open":terms,"literal_reuse":"TypeMismatch","first_images":[f[0].images(),f[1].images()],
        "rows":rows,"reindex":variable_change,"object_control":denied,"unchanged":true}),
    )?;
    println!("One beta transport. Two open maps. Eight composites agree with their direct maps.");
    Ok(())
}

// Two independent operations. The alternative is precisely two
// function-valued eliminators followed by application (DefaultControl).
fn arrow(x: Expr, b: Expr, q: fn(Expr) -> Expr, d: Expr) -> Expr {
    let id = l(q(PT), local(0));
    let down = ue(p(q(local(0)), q(PT)), id, x.clone());
    // The codomain is under the arrow argument and then the motive binder.
    let up = ue(p(q(x), q(local(1))), down, b);
    ap(up, d)
}
fn compare_stock(a: &Authority, l: &Schema, rhs: &Schema, same: bool) -> Result<(), String> {
    assert_eq!(l.metas, rhs.metas);
    assert_eq!(l.ty, rhs.ty);
    let eq = equation(
        l.metas.clone(),
        l.left.clone(),
        rhs.left.clone(),
        l.ty.clone(),
    );
    let tested = a.check(&eq.compile(a)?);
    if same {
        tested?;
    } else {
        assert_eq!(tested.unwrap_err(), "TypeMismatch");
    }
    Ok(())
}

// Public computation of the two arrows at constant Unit family. Only
// at the point can the driver separately request both constructor steps.
fn arrows(
    a: &Authority,
    w: &World,
    ctx: &[MetaDecl],
    c: Expr,
    program: &Schema,
) -> Result<Value, String> {
    let ty = p(U, U);
    let id = l(U, local(0));
    let inner = ue(ty.clone(), id.clone(), c.clone());
    let outer = ue(ty.clone(), inner.clone(), c.clone());
    assert_eq!(program.left, ap(outer.clone(), PT));
    let at_d = equation(ctx.to_vec(), program.left.clone(), PT, U);
    let reason = "outside registered Unit equation profile";
    refusal(w.execute(a, &at_d), reason);
    assert_eq!(a.check(&at_d.compile(a)?).unwrap_err(), "TypeMismatch");
    let mut steps = vec![];
    for (src, dst) in [(outer, inner.clone()), (inner, id.clone())] {
        let eq = equation(ctx.to_vec(), src, dst, ty.clone());
        if c == PT {
            steps.push(digest(&confirmed(a, w, &eq)?));
        } else {
            let why = "Unit beta scrutinee is not the constructor";
            refusal(w.execute(a, &eq), why);
            steps.push(json!(why));
        }
    }
    let last = equation(ctx.to_vec(), ap(id, PT), PT, U);
    let identity = w.transport(a, &last, &last.transport()?)?;
    Ok(
        json!({"direct_public":reason,"stock":"TypeMismatch","separate_steps":steps,
              "identity_application":digest(&identity)}),
    )
}

fn two(a: &Authority, four: &World) -> Result<(), String> {
    let mut five = World::reopen(a, &four.wire())?;
    five.publish(a, &certify(a, Rule::Functions, &a.packet()?)?)?;
    assert_eq!(five.grants.len(), 5);
    let u = m(0, vec![PT, PT]);
    let x = m(1, vec![PT, PT]);
    let b = m(1, vec![u.clone(), u.clone()]);
    let q = |t| m(2, vec![t]);
    let d = m(3, vec![]);
    let src = vec![
        md(vec![U, U], U),
        md(vec![U, U], U),
        md(vec![U], s(0)),
        md(vec![], q(x.clone())),
    ];
    let left = typed(src.clone(), x.clone(), U);
    let right = typed(src.clone(), b.clone(), U);
    let goal = q(b.clone());
    let m0 = typed(
        src.clone(),
        ue(q(m(1, vec![local(0), local(0)])), d.clone(), u),
        goal.clone(),
    );
    let f0 = typed(src.clone(), arrow(x, b, q, d.clone()), goal.clone());
    refusal(
        four.execute(a, &typed(src, d.clone(), goal)),
        "TypeMismatch",
    );
    four.execute(a, &m0)?;
    refusal(
        four.execute(a, &f0),
        "unavailable public rules: [Functions]",
    );
    five.execute(a, &f0)?;
    let op = |body| lam(Term::UnitType, lam(Term::UnitType, body));
    let w = m(0, vec![]);
    let neutral = m(1, vec![]);
    let mut rows = vec![];
    for c in [PT, neutral] {
        // Both paths end at exactly the same generic Q,d telescope.
        let mut middle = vec![md(vec![], U), md(vec![], U), md(vec![U], s(0))];
        middle.push(md(vec![], q(c.clone())));
        let endpoint = typed(middle.clone(), c.clone(), U);
        let literal = typed(middle.clone(), d.clone(), q(c.clone()));
        four.execute(a, &literal)?;
        // Fix T first, leaving S open at the end of the telescope.
        // A fresh choice of d is now legal. Neither original program
        // is replaced when we subsequently specialize S.
        let mut partial = middle.clone();
        partial.push(md(vec![U, U], U));
        let pos_t = typed(
            partial.clone(),
            ue(q(c.clone()), d.clone(), m(4, vec![PT, PT])),
            q(c.clone()),
        );
        let alt_t = typed(
            partial.clone(),
            arrow(c.clone(), c.clone(), q, d.clone()),
            q(c.clone()),
        );
        let id_t = typed(partial.clone(), d.clone(), q(c.clone()));
        four.execute(a, &id_t)?;
        four.execute(a, &pos_t)?;
        five.execute(a, &alt_t)?;
        let fix_t = [v(0), op(c.compile(a, &partial, 2)?), v(2), v(1)];
        let early = change(a, &m0, &pos_t, &fix_t)?;
        assert_eq!(early, change(a, &f0, &alt_t, &fix_t)?);
        compare_stock(a, &pos_t, &id_t, false)?;
        compare_stock(a, &alt_t, &id_t, false)?;
        let std = vec![md(vec![], U), md(vec![], U)];
        let specialize = [v(1), v(0), lam(Term::UnitType, Term::UnitType), Term::Unit];
        let mut first = vec![];
        let mut second = vec![];
        let mut log = vec![];
        for s in [w.clone(), r(PT, w.clone())] {
            let images = [
                op(s.compile(a, &middle, 2)?),
                op(c.compile(a, &middle, 2)?),
                v(1),
                v(0),
            ];
            let f = change(a, &left, &endpoint, &images)?;
            // These compare the old left and right INDEX images to c,
            // independently of the later constant-family specialization.
            assert_eq!(f, change(a, &right, &endpoint, &images)?);
            let pos = typed(
                middle.clone(),
                ue(q(c.clone()), d.clone(), s.clone()),
                q(c.clone()),
            );
            let alt = typed(
                middle.clone(),
                arrow(c.clone(), c.clone(), q, d.clone()),
                q(c.clone()),
            );
            four.execute(a, &pos)?;
            five.execute(a, &alt)?;
            assert_eq!(f, change(a, &m0, &pos, &images)?);
            assert_eq!(f, change(a, &f0, &alt, &images)?);
            let fix_s = [v(3), v(2), v(1), v(0), images[0].clone()];
            let late = change(a, &pos_t, &pos, &fix_s)?;
            assert_eq!(late, change(a, &alt_t, &alt, &fix_s)?);
            assert_eq!(late, change(a, &id_t, &literal, &fix_s)?);
            assert_eq!(f, compose(a, &early, &late)?);
            let plain = typed(std.clone(), r(PT, s.clone()), U);
            let other = typed(std.clone(), arrow(c.clone(), c.clone(), |_| U, PT), U);
            four.execute(a, &plain)?;
            five.execute(a, &other)?;
            let g = change(a, &pos, &plain, &specialize)?;
            assert_eq!(g, change(a, &alt, &other, &specialize)?);
            let composite = compose(a, &f, &g)?;
            let direct = [
                op(s.compile(a, &std, 2)?),
                op(c.compile(a, &std, 2)?),
                lam(Term::UnitType, Term::UnitType),
                Term::Unit,
            ];
            assert_eq!(composite, change(a, &m0, &plain, &direct)?);
            assert_eq!(composite, change(a, &f0, &other, &direct)?);
            compare_stock(a, &pos, &literal, false)?;
            compare_stock(a, &alt, &literal, false)?;
            log.push(
                json!({"images":f.images(),"input":f.digest(),"late":late.digest(),"composite":composite.digest(),
                "positive":pos,"alternative":alt,"plain":plain,"other":other}),
            );
            first.push((f, pos, plain));
            second.push((alt, other));
        }
        assert_ne!(first[0].0.images()[0], first[1].0.images()[0]);
        assert_eq!(first[0].0.images()[1..], first[1].0.images()[1..]);
        compare_stock(a, &first[0].1, &first[1].1, false)?;
        compare_stock(a, &second[0].0, &second[1].0, true)?;
        compare_stock(a, &second[0].1, &second[1].1, true)?;
        let tests = observe(a, four, &[first[0].2.clone(), first[1].2.clone()], false)?;
        let alt = arrows(a, &five, &std, c.clone(), &second[0].1)?;
        rows.push(
            json!({"endpoint":c,"first_T":early.digest(),"staged":[id_t,pos_t,alt_t],
            "paths":log,"positive_equal":false,"alternative_equal":true,
            "literal_matches_neither_in_stock":true,"separation":tests,"arrows":alt}),
        );
    }
    write(
        Path::new("two.json"),
        &json!({"indices":[left,right],"positive":m0,"alternative":f0,"rows":rows}),
    )?;
    println!(
        "Two independent premises: the endpoint pair agrees along both maps for each T. The two witness tests differ."
    );
    Ok(())
}
