//! Image test on the registered dependent Unit packet. Distinguish
//! equality of verified substitution records (images already normalized),
//! native conversion and CRP proofs.
use super::*;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, v};

fn var(i: usize) -> Expr {
    m(i, vec![])
}
fn fam(z: Expr) -> Expr {
    m(0, vec![z])
}
fn at0() -> Expr {
    fam(Expr::Unit)
}
fn run(b: Expr, x: Expr) -> Expr {
    ue(fam(local(0)), b, x)
}
fn step(b: Expr) -> Expr {
    run(b, Expr::Unit)
}
fn binder() -> MetaDecl {
    md(vec![Expr::UnitType], fam(local(0)))
}
fn term(a: &Authority, c: &[MetaDecl], e: Expr) -> Result<Term, String> {
    e.compile(a, c, 0)
}
fn packet(a: &Authority, w: &World, c: &[MetaDecl], b: Expr) -> Result<Value, String> {
    let beta = equation(c.to_vec(), step(b.clone()), b.clone(), at0());
    let proof = w.execute(a, &beta)?;
    assert_eq!(proof["executed_result"], json!(term(a, c, b)?));
    assert_eq!(proof["stock_kernel_accepts"], false);
    let tr = w.transport(a, &beta, &beta.transport()?)?;
    assert_eq!(tr["equation_proof"], proof);
    Ok(tr)
}

fn typed_sub(a: &Authority, src: &Schema, dst: &Schema, imgs: &[Term]) -> Result<Sub, String> {
    match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &src.context(a)?,
        &dst.context(a)?,
        imgs,
    ) {
        AuditDecision::Proven(q) => Ok(q),
        why => Err(format!("typed substitution unresolved: {why:?}")),
    }
}
fn then(a: &Authority, f: &Sub, g: &Sub) -> Result<Sub, String> {
    match compose_typed_substitutions_v1(a.b.kernel(), a.signature(), f, g) {
        AuditDecision::Proven(q) => Ok(q),
        why => Err(format!("typed composition unresolved: {why:?}")),
    }
}
fn lift(m: &[Term], n: u32) -> Vec<Term> {
    m.iter()
        .map(|t| pen_m1_open::shift(t, i64::from(n), 0))
        .chain((0..n).rev().map(v))
        .collect()
}
fn image(q: &Sub, t: &Term) -> Result<Term, String> {
    q.apply(t).ok_or("bad image".into())
}
fn receipt(q: &Sub) -> Value {
    json!({"from":q.source_context(),"to":q.target_context(),"images":q.images(),"digest":q.digest()})
}

// Inspect all substituted endpoints separately. Stock conversion of
// these bridges does not certify either original or target equation.
fn bridges(a: &Authority, src: &Schema, dst: &Schema, q: &Sub) -> Result<Value, String> {
    assert_eq!(q.source_context(), &src.context(a)?);
    let c = q.target_context();
    assert_eq!(c, &dst.context(a)?);
    let ty = term(a, &dst.metas, dst.ty.clone())?;
    let compare = |l: &Expr, r: &Expr, sort: Term| -> Result<Value, String> {
        let before = image(q, &term(a, &src.metas, l.clone())?)?;
        let after = term(a, &dst.metas, r.clone())?;
        if before == after {
            return Ok(json!({"literal":true,"value":before}));
        }
        let pair = upa::eq(c, before.clone(), after.clone(), sort);
        Ok(json!({"literal":before==after,"comparison":pair,"stock":a.check(&pair)?}))
    };
    let types = compare(&src.ty, &dst.ty, upa::u(0))?;
    let left = compare(&src.left, &dst.left, ty.clone())?;
    let right = match (&src.right, &dst.right) {
        (None, None) => Value::Null,
        (Some(l), Some(r)) => compare(l, r, ty)?,
        _ => return Err("wrong judgment kind".into()),
    };
    Ok(json!({"sub":receipt(q),"types":types,"left":left,"right":right}))
}

fn refused(a: &Authority, w: &World, s: &Schema, why: &str) -> Result<Value, String> {
    let denial = deny("outside direct comparison", w.execute(a, s));
    assert_eq!(denial["reason"], why);
    let native = a.check(&s.compile(a)?).unwrap_err();
    assert_eq!(native, "TypeMismatch");
    Ok(json!({"schema":s,"crp":denial,"stock":native}))
}

// Strict splitting in an enlarged context with a second seed c.
// The projection omits c and the section resets it to b. The use
// has x as a further binder, transport has its predicate and evidence.
fn duplicate(a: &Authority, w: &World) -> Result<Value, String> {
    let rules = schemas(Rule::UnitElimination);
    let (use_, beta) = (&rules[0].1, &rules[1].1);
    let c = md(vec![], at0());
    let mut big_use = use_.clone();
    big_use.metas.insert(2, c.clone());
    big_use.left = run(var(1), var(3));
    big_use.ty = fam(var(3));
    let mut big_beta = beta.clone();
    big_beta.metas.push(c);
    let checked = w.execute(a, &big_use)?;
    let kept = packet(a, w, &big_beta.metas, var(1))?;
    let crossed = packet(a, w, &big_beta.metas, var(2))?;
    assert_ne!(
        kept["equation_proof"]["executed_result"],
        crossed["equation_proof"]["executed_result"]
    );
    let mut results = vec![];
    for (small, big, n) in [
        (use_.clone(), big_use, 1),
        (beta.clone(), big_beta.clone(), 0),
        (beta.transport()?, big_beta.transport()?, 2),
    ] {
        let proj = typed_sub(a, &small, &big, &lift(&[v(2), v(1)], n))?;
        let fill = typed_sub(a, &big, &small, &lift(&[v(1), v(0), v(0)], n))?;
        let id = typed_sub(a, &small, &small, &lift(&[v(1), v(0)], n))?;
        let endo = typed_sub(a, &big, &big, &lift(&[v(2), v(1), v(1)], n))?;
        assert_eq!(then(a, &proj, &fill)?, id);
        assert_eq!(then(a, &fill, &proj)?, endo);
        assert_eq!(then(a, &endo, &endo)?, endo);
        let literal = |s: &Schema, t: &Schema, q: &Sub| -> Result<Value, String> {
            let r = bridges(a, s, t, q)?;
            for k in ["left", "right", "types"] {
                if !r[k].is_null() {
                    assert_eq!(r[k]["literal"], true);
                }
            }
            Ok(receipt(q))
        };
        results.push(
            json!({"projection":literal(&small,&big,&proj)?,"section":literal(&big,&small,&fill)?,
            "endomorphism":literal(&big,&big,&endo)?,"identity":receipt(&id)}),
        );
    }
    let changed = equation(big_beta.metas, var(1), var(2), at0());
    let unequal = refused(a, w, &changed, "TypeMismatch")?;
    Ok(json!({"triangles":results,"use":checked,"kept":kept,"other":crossed,"control":unequal}))
}

// The computation context is P,b,f with f(z):P(z). Treating f as a
// formal contextual declaration uses no public Functions rule. The
// substitution's backend image lambda z.r(P,b,z) is checked explicitly.
fn linked(a: &Authority, w: &World) -> Result<Value, String> {
    let rules = schemas(Rule::UnitElimination);
    let (use_, beta) = (&rules[0].1, &rules[1].1);
    let mut slots = beta.metas.clone();
    slots.push(binder());
    let old = equation(slots.clone(), m(2, vec![Expr::Unit]), var(1), at0());
    let before = refused(a, w, &old, "TypeMismatch")?;
    let answer = term(a, &beta.metas, l(Expr::UnitType, run(var(1), local(0))))?;
    let erase = typed_sub(a, &old, beta, &[v(1), v(0), answer])?;
    let weaken = typed_sub(a, beta, &old, &[v(2), v(1)])?;
    let idem = then(a, &erase, &weaken)?;
    let id = typed_sub(a, beta, beta, &[v(1), v(0)])?;
    assert_eq!(then(a, &weaken, &erase)?, id);
    assert_eq!(then(a, &idem, &idem)?, idem);

    let certified = packet(a, w, &beta.metas, var(1))?;
    let computation = bridges(a, &old, beta, &erase)?;
    assert_eq!(computation["left"]["literal"], false);
    let (from, to) = (old.transport()?, beta.transport()?);
    let evidence = typed_sub(a, &from, &to, &lift(erase.images(), 2))?;
    let action = bridges(a, &from, &to, &evidence)?;
    slots.push(md(vec![], Expr::UnitType));
    let read = typed(slots, m(2, vec![var(3)]), fam(var(3)));
    let client = w.execute(a, &read)?;
    let object = read.reify_family(2)?;
    assert_eq!(read.compile(a)?, object.compile(a)?);
    let denied = deny("object f", w.execute(a, &object));
    assert_eq!(denied["reason"], "unavailable public rules: [Functions]");
    let refer = typed_sub(a, &read, use_, &lift(erase.images(), 1))?;
    let result = bridges(a, &read, use_, &refer)?;
    let use_after = w.execute(a, use_)?;
    let arbitrary = equation(
        read.metas.clone(),
        read.left.clone(),
        run(var(1), var(3)),
        read.ty,
    );
    let no = refused(a, w, &arbitrary, "outside registered Unit equation profile")?;
    Ok(
        json!({"before":before,"section":receipt(&erase),"projection":receipt(&weaken),
            "idempotent":receipt(&idem),"identity":receipt(&id),"after":certified,"compute_image":computation,
            "action_image":action,"client":client,"use_image":result,"after_use":use_after,
            "object":denied,"arbitrary_section":no}),
    )
}

// Substituting b ↦ n(b) = r(P,b,*) twice. The three term packets are
// literally different. Only adjacent steps have direct CRP equations.
fn wrapped(a: &Authority, w: &World) -> Result<Value, String> {
    let rules = schemas(Rule::UnitElimination);
    let (u, b) = (&rules[0].1, &rules[1].1);
    let mut rows = vec![];
    let mut seed = var(1);
    for _ in 0..3 {
        let mut out = u.clone();
        out.left = run(seed.clone(), var(2));
        let rhs = equation(b.metas.clone(), step(seed.clone()), seed.clone(), at0());
        let images = [v(1), term(a, &b.metas, seed.clone())?];
        let endo = typed_sub(a, b, &rhs, &images)?;
        let use_map = typed_sub(a, u, &out, &lift(&images, 1))?;
        let action = typed_sub(a, &b.transport()?, &rhs.transport()?, &lift(&images, 2))?;
        let eq = bridges(a, b, &rhs, &endo)?;
        let call = bridges(a, u, &out, &use_map)?;
        let tr = bridges(a, &b.transport()?, &rhs.transport()?, &action)?;
        let proof = packet(a, w, &b.metas, seed.clone())?;
        let checked = w.execute(a, &out)?;
        rows.push((
            endo,
            json!({"equation":eq,"use":call,"transport":tr,"checked":checked,"proof":proof}),
        ));
        seed = step(seed);
    }
    assert_eq!(then(a, &rows[1].0, &rows[1].0)?, rows[2].0);
    for i in 0..2 {
        let p = &rows[i].1;
        let q = &rows[i + 1].1;
        assert_ne!(rows[i].0, rows[i + 1].0);
        assert_ne!(
            p["proof"]["equation_proof"]["executed_result"],
            q["proof"]["equation_proof"]["executed_result"]
        );
        assert_ne!(p["checked"]["backend"], q["checked"]["backend"]);
        assert_eq!(
            p["proof"]["equation_proof"]["backend"]["left"],
            q["proof"]["equation_proof"]["executed_result"]
        );
    }
    let skip = equation(b.metas.clone(), step(step(var(1))), var(1), at0());
    let no = refused(a, w, &skip, "TypeMismatch")?;
    Ok(json!({"cases":rows.into_iter().map(|(_,r)|r).collect::<Vec<_>>(),"skipped":no}))
}

// E evaluates at the constructor, R builds the specified section.
// In the P,f context compare the two reconstructed answers at fresh x
// via a specialized occurrence of the ORIGINAL P,f(*) seed equation.
fn section_image(a: &Authority, w: &World) -> Result<Value, String> {
    let b = unit_beta();
    let c = vec![b.metas[0].clone(), binder()];
    let at = m(1, vec![Expr::Unit]);
    let read = typed(c.clone(), at.clone(), at0());
    let earlier = w.execute(a, &read)?;
    let e = typed_sub(a, &b, &read, &[v(1), term(a, &c, at.clone())?])?;
    let r = typed_sub(
        a,
        &read,
        &b,
        &[
            v(1),
            term(a, &b.metas, l(Expr::UnitType, run(var(1), local(0))))?,
        ],
    )?;
    let er = then(a, &e, &r)?;
    let re = then(a, &r, &e)?;
    let twice = then(a, &re, &re)?;
    assert_ne!(re, twice);
    let raw_er = image(&r, &e.images()[1])?;
    assert_ne!(raw_er, er.images()[1]);
    assert_eq!(er.images()[1], term(a, &b.metas, step(var(1)))?);
    let prefix = b.context(a)?;
    let p0 = term(a, &b.metas, at0())?;
    let bridge = a.check(&upa::eq(
        &prefix,
        raw_er.clone(),
        er.images()[1].clone(),
        p0.clone(),
    ))?;
    let raw = a
        .check(&upa::eq(&prefix, er.images()[1].clone(), v(0), p0))
        .unwrap_err();
    assert_eq!(raw, "TypeMismatch");
    let first = packet(a, w, &b.metas, var(1))?;
    let second = packet(a, w, &c, at.clone())?;
    let mut x = c.clone();
    x.push(md(vec![], Expr::UnitType));
    let out = |d| run(d, var(2));
    let once = out(at.clone());
    let again = out(step(at.clone()));
    let ordinary = |f: &Sub, y: Expr| -> Result<Value, String> {
        let t = upa::app(pen_m1_open::shift(&f.images()[1], 1, 0), v(0));
        let goal = typed(x.clone(), y, fam(var(2)));
        let bridge = upa::eq(
            &goal.context(a)?,
            t,
            term(a, &x, goal.left.clone())?,
            term(a, &x, goal.ty.clone())?,
        );
        Ok(json!({"stock":a.check(&bridge)?,"bridge":bridge,"public":w.execute(a,&goal)?}))
    };
    let one = ordinary(&re, once.clone())?;
    let two = ordinary(&twice, again.clone())?;
    let arbitrary = equation(x.clone(), once.clone(), m(1, vec![var(2)]), fam(var(2)));
    let lost = refused(
        a,
        w,
        &arbitrary,
        "Unit beta scrutinee is not the constructor",
    )?;
    let goal = equation(x.clone(), again.clone(), once.clone(), fam(var(2)));
    let direct = refused(a, w, &goal, "Unit beta scrutinee is not the constructor")?;

    // At x specialize Q(y) := D(r(P,y,x)).  Given d:D(again),
    // transport reconstructs the same d at D(once). We check the map
    // and both stock bridges, without installing a CRP congruence rule.
    x.push(md(vec![fam(var(2))], s(0)));
    let d = |z| m(3, vec![z]);
    x.push(md(vec![], d(again.clone())));
    let actual = typed(x.clone(), var(4), d(again));
    let claim = typed(x.clone(), var(4), d(once));
    let input = w.execute(a, &actual)?;
    let stock = deny("unchanged evidence", w.execute(a, &claim));
    assert_eq!(stock["reason"], "TypeMismatch");
    let pred = term(a, &x, l(at0(), d(out(local(0)))))?;
    let eq = equation(c, step(at.clone()), at, at0());
    let tr = eq.transport()?;
    let sub = typed_sub(a, &tr, &claim, &[v(4), v(3), pred, v(0)])?;
    let target = bridges(a, &tr, &claim, &sub)?;
    let src = typed(
        tr.metas.clone(),
        tr.left.clone(),
        tr.metas[3].result.clone(),
    );
    let source = bridges(a, &src, &actual, &sub)?;
    Ok(
        json!({"evaluate":receipt(&e),"section":receipt(&r),"public_read":earlier,
      "ER_raw_seed":raw_er,"ER":receipt(&er),"stock_direct":raw,"stock_beta":bridge,"unit_beta":first,
      "RE":receipt(&re),"RE2":receipt(&twice),"open_once":one,"open_twice":two,
      "arbitrary":lost,"direct":direct,"action":second,"input":input,"stock_target":stock,
      "source_bridge":source,"target_bridge":target}),
    )
}

// A genuinely different motive, P(z) ↦ P(*). It factors through
// A:Sort0,b:A. Its section and projection compose to identity up to
// ordinary function beta at A. The registered family P is observable
// at x, so this cannot normalize the entire generic packet.
fn constant_family(a: &Authority, w: &World) -> Result<Value, String> {
    let g = unit_beta();
    let univ = vec![md(vec![], s(0)), md(vec![], var(0))];
    let s1 = equation(univ, ue(var(0), var(1), Expr::Unit), var(1), var(0));
    let s2 = equation(
        g.metas.clone(),
        ue(at0(), var(1), Expr::Unit),
        var(1),
        at0(),
    );
    let to = typed_sub(a, &g, &s1, &[upa::lam(Term::UnitType, v(2)), v(0)])?;
    let from = typed_sub(a, &s1, &g, &[term(a, &g.metas, at0())?, v(0)])?;
    let reducer = then(a, &to, &from)?;
    let square = then(a, &reducer, &reducer)?;
    let back = then(a, &from, &to)?;
    let back_id = typed_sub(a, &s1, &s1, &[v(1), v(0)])?;
    // Typed substitution records normalize their images. Also
    // inspect the unreduced composites before this normalization.
    assert_eq!(back, back_id);
    assert_eq!(square, reducer);
    let cmp = |f: &Sub, h: &Sub, normal: &Sub, ty: Term| -> Result<Value, String> {
        let raw = image(h, &f.images()[0])?;
        assert_ne!(raw, normal.images()[0]);
        assert_eq!(image(h, &f.images()[1])?, normal.images()[1]);
        let bridge = upa::eq(normal.target_context(), raw, normal.images()[0].clone(), ty);
        Ok(json!({"bridge":bridge,"stock":a.check(&bridge)?,"normalized":receipt(normal)}))
    };
    let identity = cmp(&from, &to, &back_id, upa::u(0))?;
    let idem = cmp(
        &reducer,
        &reducer,
        &reducer,
        upa::pi(Term::UnitType, upa::u(0)),
    )?;
    let factor = bridges(a, &g, &s1, &to)?;
    let rebuild = bridges(a, &s1, &s2, &from)?;
    let result = bridges(a, &g, &s2, &reducer)?;
    let mut open = g.metas.clone();
    open.push(md(vec![], Expr::UnitType));
    let orig = typed(open.clone(), run(var(1), var(2)), fam(var(2)));
    let altered = typed(open.clone(), ue(at0(), var(1), var(2)), at0());
    let query = typed_sub(a, &orig, &altered, &lift(reducer.images(), 1))?;
    let applies = bridges(a, &orig, &altered, &query)?;
    let mismatch = equation(open, fam(var(2)), at0(), s(0));
    let no = refused(a, w, &mismatch, "TypeMismatch")?;
    let narrow = w.transport(a, &s1, &s1.transport()?)?;
    let wide = w.transport(a, &s2, &s2.transport()?)?;
    let original = w.transport(a, &g, &g.transport()?)?;
    assert_eq!(
        wide["equation_proof"]["executed_result"],
        original["equation_proof"]["executed_result"]
    );
    assert_ne!(
        wide["equation_proof"]["backend"],
        original["equation_proof"]["backend"]
    );
    Ok(
        json!({"identity":identity,"idempotence":idem,"factor":factor,"rebuild":rebuild,
         "reindexed":result,"applies":applies,"original_use":w.execute(a,&orig)?,
         "altered_use":w.execute(a,&altered)?,"changed_type":no,
         "small":narrow,"constant":wide,"old":original}),
    )
}

// Another typed section with the same composite point law. Its actual
// point specialization and the two certified steps are checked separately.
fn trace(a: &Authority, w: &World) -> Result<Value, String> {
    let b = unit_beta();
    let mut slots = b.metas.clone();
    slots.push(md(vec![], Expr::UnitType));
    let inner = |t| ue(at0(), var(1), t);
    let other = |t: Expr| run(inner(t.clone()), t);
    let fresh = typed(slots.clone(), other(var(2)), fam(var(2)));
    let read = w.execute(a, &fresh)?;
    let point = typed(b.metas.clone(), other(Expr::Unit), at0());
    let specialize = typed_sub(a, &fresh, &point, &[v(1), v(0), Term::Unit])?;
    let to_point = bridges(a, &fresh, &point, &specialize)?;
    assert_eq!(to_point["left"]["literal"], true);
    let outer = packet(a, w, &b.metas, inner(Expr::Unit))?;
    let old = packet(a, w, &b.metas, var(1))?;
    let last = equation(b.metas.clone(), inner(Expr::Unit), var(1), at0());
    let finish = w.transport(a, &last, &last.transport()?)?;
    let first = &outer["equation_proof"];
    let second = &finish["equation_proof"];
    assert_eq!(first["executed_result"], second["backend"]["left"]);
    assert_eq!(
        second["executed_result"],
        old["equation_proof"]["executed_result"]
    );
    assert_ne!(
        first["backend"]["left"],
        old["equation_proof"]["backend"]["left"]
    );
    let composite = equation(b.metas.clone(), point.left, var(1), at0());
    let skipped = refused(a, w, &composite, "TypeMismatch")?;
    let open = equation(slots, fresh.left, run(var(1), var(2)), fam(var(2)));
    let direct = refused(a, w, &open, "Unit beta scrutinee is not the constructor")?;
    Ok(
        json!({"read":read,"point":to_point,"outer":outer,"inner":finish,
        "original":old,"skipped":skipped,"open":direct}),
    )
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let mut issued = World::empty();
    let origin = a.packet()?;
    for rule in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert_eq!(issued.publish(&a, &certify(&a, rule, &origin)?)?, 1);
    }
    let path = Path::new("image-boundary.json");
    write(path, &issued.wire())?;
    let w = World::reopen(&a, &load(path)?)?;
    assert_eq!(w.next(), vec![Rule::Functions, Rule::Sums]);
    let strict = duplicate(&a, &w).map_err(|e| format!("duplicate: {e}"))?;
    let actual = linked(&a, &w).map_err(|e| format!("linked: {e}"))?;
    let seed = wrapped(&a, &w).map_err(|e| format!("wrapped: {e}"))?;
    let sections = section_image(&a, &w).map_err(|e| format!("sections: {e}"))?;
    let family = constant_family(&a, &w).map_err(|e| format!("family: {e}"))?;
    let traced = trace(&a, &w).map_err(|e| format!("trace: {e}"))?;
    assert_eq!(issued.wire(), w.wire());
    write(
        Path::new("image.json"),
        &json!({"profile":"CRP-1/image","identity":identity(),"grants":w.grants,
      "keys":schemas(Rule::UnitElimination).into_iter().map(|(k,_)|k).collect::<Vec<_>>(),
      "duplicate":strict,"linked":actual,"seed":seed,"section_image":sections,"constant_family":family,"trace":traced}),
    )?;
    println!("Checked duplicate seed and linked section resets with exact substitution triangles.");
    println!(
        "Checked adjacent seed computations, section recovery, pointwise transport and a constant family split."
    );
    Ok(())
}
