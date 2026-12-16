//! One prior pair of UPA substitutions, two later images.
//! The common-origin check is a driver policy, separate from RCS-1.
use super::*;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    verify_typed_simultaneous_substitution_v1,
};
use std::collections::{BTreeMap, BTreeSet as Set};
use upa::{Authority, app, eq, lam, pi, u, v};

const U: Term = Term::UnitType;
const PT: Term = Term::Unit;
const UT: Expr = Expr::UnitType;
const C: Expr = Expr::Unit;

fn proven(s: AuditDecision<Sub>) -> Result<Sub, String> {
    match s {
        AuditDecision::Proven(f) => Ok(f),
        other => Err(format!("Unverified map: {other:?}")),
    }
}
fn map(
    a: &Authority,
    src: &DependentContext,
    dst: &DependentContext,
    images: &[Term],
) -> Result<Sub, String> {
    proven(verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        src,
        dst,
        images,
    ))
}
fn compose(a: &Authority, f: &Sub, g: &Sub) -> Result<Sub, String> {
    proven(compose_typed_substitutions_v1(
        a.b.kernel(),
        a.signature(),
        f,
        g,
    ))
}
fn subst(s: &Sub, t: &Term) -> Term {
    s.apply(t).expect("typed scope")
}
fn show(s: &Sub) -> Value {
    json!({"digest":s.digest(),"context":s.source_context(),"target":s.target_context(),"images":s.images()})
}
fn apply(s: &Sub, j: &OpenJudgment) -> OpenJudgment {
    let dst = s.target_context();
    match j {
        OpenJudgment::HasType { context, term, ty } => {
            assert_eq!(context, s.source_context());
            upa::typed(dst, subst(s, term), subst(s, ty))
        }
        OpenJudgment::DefinitionallyEqual {
            context,
            left,
            right,
            ty,
        } => {
            assert_eq!(context, s.source_context());
            eq(dst, subst(s, left), subst(s, right), subst(s, ty))
        }
        OpenJudgment::TypeFormation { context, term } => {
            assert_eq!(context, s.source_context());
            OpenJudgment::TypeFormation {
                context: dst.clone(),
                term: subst(s, term),
            }
        }
    }
}

const MAPS: [&str; 3] = ["constant", "dependent", "opaque"];
fn read(path: &str) -> Result<Value, String> {
    let data = fs::read(path).map_err(|e| e.to_string())?;
    serde_json::from_slice(&data).map_err(|e| e.to_string())
}
fn store(path: &str, record: &Value) {
    save(Path::new("."), path, record);
}
fn decode<T: serde::de::DeserializeOwned>(x: &Value) -> Result<T, String> {
    serde_json::from_value(x.clone()).map_err(|e| e.to_string())
}
fn motive(i: usize) -> Term {
    match i {
        0 => lam(U, app(v(2), PT)),
        1 => lam(U, app(v(2), v(0))),
        2 => v(1),
        _ => unreachable!(),
    }
}
fn assignment(a: &Authority, i: usize) -> Result<Sub, String> {
    let c = a.clause().context();
    map(a, c, c, &[motive(i), v(0)])
}
fn word(a: &Authority, n: usize) -> Result<[Sub; 2], String> {
    let c = a.clause().context();
    let inner = assignment(a, n % 3)?;
    Ok([
        map(a, c, c, &[motive(n / 3), subst(&inner, a.clause().left())])?,
        inner,
    ])
}
fn start(a: &Authority, steps: &[Sub; 2]) -> Term {
    subst(&steps[0], a.clause().left())
}
fn chain(a: &Authority, pkg: &upa::Package, steps: &[Sub; 2]) -> Result<Value, String> {
    let mut out = vec![];
    let ctx = steps[0].target_context();
    for f in steps {
        assert_eq!(f.target_context(), ctx);
        let issue = pkg.instantiate(ctx, f.images(), &apply(f, &a.beta()))?;
        let proof = issue.transport(a, &issue.transport_goal())?;
        assert_eq!(proof["beta_instance"], *issue.receipt());
        out.push(proof);
    }
    assert_eq!(
        out[0]["beta_instance"]["conclusion"]["right"],
        out[1]["beta_instance"]["conclusion"]["left"]
    );
    assert_eq!(
        out[1]["beta_instance"]["conclusion"]["right"],
        json!(steps[1].images()[1])
    );
    let boundary = |k: usize, field: &str| -> Result<OpenJudgment, String> {
        a.check(&OpenJudgment::TypeFormation {
            context: decode(&out[k]["predicate_context"])?,
            term: decode(&out[k][field])?,
        })
    };
    assert_eq!(
        boundary(0, "predicate_right")?,
        boundary(1, "predicate_left")?
    );
    // Independent stock observation of the start in its common type.
    let t = start(a, steps);
    let check = upa::typed(ctx, t.clone(), subst(&steps[0], a.clause().ty()));
    let OpenJudgment::HasType { term, .. } = a.check(&check)? else {
        unreachable!()
    };
    assert_eq!(term, t);
    Ok(json!(out))
}
fn issue(a: &Authority) -> Result<Value, String> {
    let packet = a.packet()?;
    let pkg = upa::Package::reconstruct(a, &packet)?;
    let mut records = vec![];
    for i in 0..9 {
        let w = word(a, i)?;
        records.push(
            json!({"index":i,"outer":show(&w[0]),"inner":show(&w[1]),"proof":chain(a,&pkg,&w)?}),
        );
    }
    Ok(json!({"authority":packet,"references":records}))
}
fn retrieve(a: &Authority, pkg: &upa::Package, r: &Value) -> Result<[Sub; 2], String> {
    let c = a.clause().context();
    let load = |k: &str| -> Result<Sub, String> {
        let images: Vec<Term> = decode(&r[k]["images"])?;
        let f = map(a, c, c, &images)?;
        if show(&f) != r[k] {
            return Err("source substitution changed".into());
        }
        Ok(f)
    };
    let w = [load("outer")?, load("inner")?];
    if chain(a, pkg, &w)? != r["proof"] {
        return Err("source proof changed".into());
    }
    Ok(w)
}
fn after(a: &Authority, w: &[Sub; 2], f: &Sub) -> Result<[Sub; 2], String> {
    Ok([compose(a, &w[0], f)?, compose(a, &w[1], f)?])
}
fn images(a: &Authority, prior: &Value, i: usize) -> Result<Value, String> {
    let pkg = upa::Package::reconstruct(a, &prior["authority"])?;
    let f = assignment(a, i)?;
    let mut rows = vec![];
    for n in 0..9 {
        let r = &prior["references"][n];
        let held = retrieve(a, &pkg, r)?;
        let target = after(a, &held, &f)?;
        let reply = chain(a, &pkg, &target)?;
        let t = subst(&f, &start(a, &held));
        a.check(&eq(
            a.clause().context(),
            t,
            start(a, &target),
            app(v(1), PT),
        ))?;
        // Independent reissue via the representative with those two
        // motives. No source pointer occurs inside either UPA reply.
        let code = 3 * (n / 3).min(i) + (n % 3).min(i);
        assert_eq!(reply, chain(a, &pkg, &word(a, code)?)?);
        rows.push(json!({"index":n,"code":code,"reply":reply}));
    }
    Ok(json!({"assignment":show(&f),"rows":rows}))
}
pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("issue") => store("fork-wire.json", &issue(&a)?),
        Some("image") => {
            let name = args.next().ok_or("missing map")?;
            let i = MAPS.iter().position(|x| x == &name).ok_or("unknown map")?;
            let old = read("fork-wire.json")?;
            store(&format!("{name}.json"), &images(&a, &old, i)?);
        }
        Some("replay") => store("fork.json", &replay(&a)?),
        _ => return Err("expected issue, image or replay".into()),
    }
    Ok(())
}

// Omit reference labels when comparing observations. A second image can
// fit some word consistent with the first yet violate a fixed prior word.
fn paired(a: &Authority, views: &[Value], p: usize, q: usize) -> Result<Value, String> {
    let first = assignment(a, p)?;
    let second = assignment(a, q)?;
    let composed = compose(a, &first, &second)?;
    assert_eq!(composed.digest(), assignment(a, p.min(q))?.digest());
    let code = |m: usize, i: usize| views[m]["rows"][i]["code"].as_u64().unwrap();
    let mut fibres: BTreeMap<(u64, u64), Vec<usize>> = BTreeMap::new();
    let mut independent = Set::new();
    for i in 0..9 {
        fibres.entry((code(p, i), code(q, i))).or_default().push(i);
        if p >= q {
            let projected = after(a, &word(a, code(p, i) as usize)?, &second)?;
            assert_eq!(
                start(a, &projected),
                start(a, &word(a, code(q, i) as usize)?)
            );
        }
    }
    let mut either = 0;
    let mut fixed = 0;
    let mut example = None;
    let mut counter = None;
    for i in 0..9 {
        for j in 0..9 {
            let key = (code(p, i), code(q, j));
            independent.insert(key);
            let some = fibres.contains_key(&key);
            let held = views[q]["rows"][i]["reply"] == views[q]["rows"][j]["reply"];
            assert_eq!(held, code(q, i) == code(q, j));
            assert!(!held || some);
            if held {
                fixed += 1;
            }
            if some {
                either += 1;
            }
            if some && !held && example.is_none() {
                example = Some(json!({"held":i,"other":j,"possible_sources":fibres[&key]}));
            }
            if !some && counter.is_none() {
                counter = Some(json!({"first":i,"second":j}));
            }
        }
    }
    let expected = [81, 25, 9];
    assert_eq!(either, expected[p.min(q)]);
    assert_eq!(fixed, expected[q]);
    assert_eq!(example.is_none(), p >= q);
    assert_eq!(independent.len(), (p + 1).pow(2) * (q + 1).pow(2));
    assert_eq!(fibres.len(), (p.max(q) + 1).pow(2));
    let groups: Vec<_> = fibres
        .iter()
        .map(|(pair, ids)| json!({"pair":pair,"words":ids}))
        .collect();
    Ok(
        json!({"first":MAPS[p],"second":MAPS[q],"independent":independent.len(),
        "joint":fibres.len(),"duplicate_words":9-fibres.len(),
        "forbidden":independent.len()-fibres.len(),"all_possible_origins":groups,
        "among_81":{"same_possible_origin":either,"same_fixed_origin":fixed},
        "possible_but_wrong_fixed":example,"no_common_source":counter,
        "second_factors":p>=q,"composite":show(&composed)}),
    )
}
fn crossing(a: &Authority, view: &Value) -> Result<Value, String> {
    let mut failures = 0;
    let mut classes = Set::new();
    for i in 0..9 {
        let row = &view["rows"][i];
        classes.insert(row["code"].as_u64().unwrap());
        let t: Term = decode(&row["reply"][0]["beta_instance"]["conclusion"]["left"])?;
        let ty = app(v(1), PT);
        let mut ctx = a.clause().context().clone();
        ctx.0.extend([
            pi(ty.clone(), u(0)),
            app(v(0), pen_m1_open::shift(&t, 1, 0)),
        ]);
        for j in 0..9 {
            let other = &view["rows"][j];
            let other_t: Term = decode(&other["reply"][0]["beta_instance"]["conclusion"]["left"])?;
            let same = row["code"] == other["code"];
            assert_eq!(same, row["reply"] == other["reply"]);
            assert_eq!(same, t == other_t);
            let cmp = eq(a.clause().context(), t.clone(), other_t.clone(), ty.clone());
            let evidence = upa::typed(&ctx, v(0), app(v(1), pen_m1_open::shift(&other_t, 2, 0)));
            if same {
                a.check(&cmp)?;
                a.check(&evidence)?;
            } else {
                assert_eq!(a.check(&cmp).unwrap_err(), "TypeMismatch");
                assert_eq!(a.check(&evidence).unwrap_err(), "TypeMismatch");
                failures += 1;
            }
        }
    }
    Ok(json!({"classes":classes,"crossed_failures":failures,"crossed_passes":81-failures}))
}
fn upa_archive(a: &Authority, prior: &Value) -> Result<Value, String> {
    let pkg = upa::Package::reconstruct(a, &prior["authority"])?;
    let archive = read("docs/open_s0/pen_unit_audit/result.json")?;
    let cases = archive["instances"].as_array().unwrap();
    assert_eq!(cases.len(), 8);
    let mut table = vec![];
    for (i, old) in cases.iter().enumerate() {
        let ctx: DependentContext = decode(&old["target_context"])?;
        let images: Vec<Term> = decode(&old["images"])?;
        let original = pkg.instantiate(&ctx, &images, &decode(&old["equation"])?)?;
        assert_eq!(*original.receipt(), old["beta_proof"]);
        assert_eq!(
            original.transport(a, &decode(&old["transport_goal"])?)?,
            old["transport_proof"]
        );
        let f = map(a, a.clause().context(), &ctx, &images)?;
        let g = assignment(a, 2)?;
        let w = assignment(a, 1)?;
        let old_g = apply(&f, &apply(&g, &a.beta()));
        let old_w = apply(&f, &apply(&w, &a.beta()));
        assert_ne!(old_g, old_w);
        let reduced = compose(a, &w, &f)?;
        assert_eq!(reduced.images()[0] == f.images()[0], i >= 2);
        let mut groups: Vec<Value> = vec![];
        let mut labels = vec![];
        for n in 0..9 {
            let steps = after(a, &word(a, n)?, &f)?;
            let proof = chain(a, &pkg, &steps)?;
            let k = groups
                .iter()
                .position(|x| x == &proof)
                .unwrap_or(groups.len());
            if k == groups.len() {
                groups.push(proof);
            }
            labels.push(k);
        }
        assert_eq!(groups.len(), [9, 9, 4, 1, 1, 1, 1, 4][i]);
        table.push(
            json!({"case":old["case"],"checked":show(&f),"classes":groups.len(),"labels":labels,
            "literal_distinct":true,"normalized_same":i>=2}),
        );
    }
    Ok(json!(table))
}

// Verify the actual archived programs. Their concrete cases were built
// independently. The following checked maps additionally relate them.
fn archived(a: &Authority) -> Result<Value, String> {
    let archive = read("docs/open_s0/pen_replacement_sharing/result.json")?;
    let grants = BTreeSet::from(RULES);
    let rows = archive["clients"].as_array().unwrap();
    assert_eq!(rows.len(), 9);
    let mut links = vec![];
    for (i, row) in rows.iter().enumerate() {
        let k = i % 3;
        let concrete = match i / 3 {
            0 => None,
            1 => Some(UT),
            _ => Some(p(UT, UT)),
        };
        let s = client(k, concrete);
        assert_eq!(json!(s), row["schema"]);
        for (name, shared) in [("shared", true), ("expanded", false)] {
            let prog: Program = decode(&row[name])?;
            assert_eq!(
                json!(program(&a.packet()?, std::slice::from_ref(&s), shared)),
                row[name]
            );
            assert_eq!(execute(a, &prog, &grants)?, row["outputs"]);
        }
        if i < 3 {
            continue;
        }
        let old = client(k, None);
        let map = map(
            a,
            &old.context(a)?,
            &s.context(a)?,
            &[if i < 6 { U } else { pi(U, U) }, v(0)],
        )?;
        assert_eq!(apply(&map, &old.compile(a)?), s.compile(a)?);
        let old_cont: Schema = decode(&rows[k]["outputs"][0]["continuation"]["equation"])?;
        let new_cont: Schema = decode(&row["outputs"][0]["continuation"]["equation"])?;
        assert_eq!(apply(&map, &old_cont.compile(a)?), new_cont.compile(a)?);
        links.push(json!({"kind":k,"concrete":row["substitution"],"projected":show(&map)}));
    }
    // Specialize the archived generic pair at x equal to each open
    // start. This operation on its continuation is supplied by the probe.
    let q: Schema = decode(&rows[1]["outputs"][0]["continuation"]["equation"])?;
    let mut carried = vec![];
    for n in 0..9 {
        let t = start(a, &word(a, n)?);
        let dst = a.clause().context();
        let f = map(a, &q.context(a)?, dst, &[app(v(1), PT), t.clone()])?;
        let checked = a.check(&apply(&f, &q.compile(a)?))?;
        assert_eq!(checked, eq(dst, t.clone(), t, app(v(1), PT)));
        carried.push(f.digest().clone());
    }
    let mut mixed: Program = decode(&rows[4]["shared"])?;
    let next: Program = decode(&rows[7]["shared"])?;
    mixed.steps.push(next.steps[0].clone());
    mixed.consumers[1] = next.consumers[1].clone();
    mixed.consumers[1].instance = 1;
    let ok = execute(a, &mixed, &grants)?;
    assert_eq!(ok[0], rows[4]["outputs"][0]);
    assert_eq!(ok[1], rows[7]["outputs"][1]);
    mixed.consumers[1].instance = 0;
    let denied = execute(a, &mixed, &grants).unwrap_err();
    assert_eq!(denied, "reference changed expected boundary");
    Ok(
        json!({"shared_and_expanded":rows.len(),"links":links,"pair_continuation":carried,"retarget":denied}),
    )
}

// A supplied RCS variant. The continuation still returns the final x,
// while the second component carries a choice between four wrapped starts.
fn variant(n: usize) -> Schema {
    let family = |x| m(0, vec![x]);
    let at = family(C);
    let metas = vec![
        md(vec![UT], s(0)),
        md(vec![], at.clone()),
        md(vec![], at.clone()),
    ];
    let motive = |j| family(if j == 0 { C } else { local(0) });
    let t = ue(motive(n / 3), ue(motive(n % 3), m(1, vec![]), C), C);
    let ty = sig(at.clone(), at);
    let b = Expr::Pair {
        sigma: Box::new(ty.clone()),
        first: Box::new(m(2, vec![])),
        second: Box::new(t),
    };
    Schema {
        metas,
        left: ue(ty.clone(), b.clone(), C),
        right: Some(b),
        ty,
    }
}
fn rcs_controls(a: &Authority) -> Result<Value, String> {
    let packet = a.packet()?;
    let grants = BTreeSet::from(RULES);
    let mut programs = vec![];
    let mut issued = vec![];
    for n in [0, 1, 3, 4] {
        let s = variant(n);
        let prog = program(&packet, &[s.clone()], true);
        let out = execute(a, &prog, &grants)?;
        let Some(Expr::Pair { second, .. }) = &s.right else {
            unreachable!()
        };
        assert_eq!(
            second.compile(a, &s.metas, 0)?,
            pen_m1_open::shift(&start(a, &word(a, n)?), 1, 0)
        );
        for key in ["checked_computation", "checked_transport"] {
            let fixed = &out[0]["continuation"][key];
            for last in &issued {
                let last: &Value = last;
                assert_eq!(*fixed, last[0]["continuation"][key]);
                assert_ne!(out[1]["normalized_target"], last[1]["normalized_target"]);
            }
        }
        programs.push(prog);
        issued.push(out);
    }
    let mut rejected = 0;
    for a0 in 0..4 {
        for a1 in 0..4 {
            let mut request = programs[a0].clone();
            request.consumers[1] = programs[a1].consumers[1].clone();
            let shared = execute(a, &request, &grants);
            if a0 == a1 {
                assert_eq!(shared?, issued[a0]);
            } else {
                assert_eq!(shared.unwrap_err(), "reference changed expected boundary");
                rejected += 1;
            }
            request.steps.push(programs[a1].steps[0].clone());
            request.consumers[1].instance = 1;
            let independent = execute(a, &request, &grants)?;
            assert_eq!(independent[0], issued[a0][0]);
            assert_eq!(independent[1], issued[a1][1]);
        }
    }
    assert_eq!(rejected, 12);
    Ok(
        json!({"shared_rejected":rejected,"separate_accepted":16,"examples":[variant(0),variant(4)],
        "same_continuation":issued[0][0]["continuation"]["checked_computation"]}),
    )
}

// This check has the original two substitutions and both requested
// maps. It authenticates the links afresh. It is not an RCS operation.
fn fixed_key(
    a: &Authority,
    prior: &Value,
    n: usize,
    clients: [(usize, &Value); 2],
) -> Result<(), String> {
    let pkg = upa::Package::reconstruct(a, &prior["authority"])?;
    let held = retrieve(a, &pkg, &prior["references"][n])?;
    for (index, reply) in clients {
        let target = after(a, &held, &assignment(a, index)?)?;
        if chain(a, &pkg, &target)? != *reply {
            return Err("reply disagrees with fixed word".into());
        }
    }
    Ok(())
}
fn challenge(a: &Authority, prior: &Value, views: &[Value]) -> Result<Value, String> {
    let reply = |p: usize, i: usize| &views[p]["rows"][i]["reply"];
    assert_eq!(reply(0, 8), reply(0, 0));
    assert_eq!(reply(1, 8), reply(1, 4));
    assert_ne!(reply(2, 8), reply(2, 4));
    // The constant and opaque answers fit word 4. Word 8 was fixed.
    let pair = [(0, reply(0, 8)), (2, reply(2, 4))];
    fixed_key(a, prior, 4, pair)?;
    let wrong = fixed_key(a, prior, 8, pair).unwrap_err();
    assert_eq!(wrong, "reply disagrees with fixed word");
    fixed_key(a, prior, 8, [(0, reply(0, 8)), (2, reply(2, 8))])?;
    // Identity of the actual response matters. Alternative presentations
    // of the same normalized proof do not change the requested answer.
    fixed_key(a, prior, 8, [(0, reply(0, 0)), (1, reply(1, 4))])?;
    let mut changed = prior.clone();
    changed["references"][8]["proof"] = prior["references"][4]["proof"].clone();
    let tamper = fixed_key(a, &changed, 8, pair).unwrap_err();
    assert_eq!(tamper, "source proof changed");
    Ok(json!({"held":8,"also_fits_first":4,"crossing":wrong,"changed_record":tamper}))
}

// Same partition on the nine words, with increasingly nested indices.
// Here each family assignment introduces the matching method afresh.
fn indexed(a: &Authority, prior: &Value) -> Result<Value, String> {
    let pkg = upa::Package::reconstruct(a, &prior["authority"])?;
    let r = |x, y| a.apply(lam(U, U), x, y);
    let t = |x| r(PT, x);
    let double = |x: Term| r(x.clone(), x);
    let index = |i, x| match i {
        0 => x,
        1 => t(x),
        2 => double(t(x)),
        _ => unreachable!(),
    };
    let mut assignments = vec![];
    let mut classes = vec![];
    for i in 0..3 {
        let dst = DependentContext(vec![pi(U, u(0)), app(v(0), index(i, PT))]);
        let p = lam(U, app(v(2), index(i, v(0))));
        let f = map(a, a.clause().context(), &dst, &[p, v(0)])?;
        let mut reps = vec![];
        let mut labels = vec![];
        for n in 0..9 {
            let proof = chain(a, &pkg, &after(a, &word(a, n)?, &f)?)?;
            let k = reps
                .iter()
                .position(|item| item == &proof)
                .unwrap_or(reps.len());
            if k == reps.len() {
                reps.push(proof);
            }
            labels.push(k);
        }
        assert_eq!(labels, vec![0, 1, 1, 2, 3, 3, 2, 3, 3]);
        classes.push(json!({"map":show(&f),"classes":labels}));
        assignments.push(f);
    }
    let mut links = vec![];
    for (i, op) in [t(v(0)), double(v(0))].into_iter().enumerate() {
        let first = &assignments[i];
        let next = &assignments[i + 1];
        let h = map(
            a,
            first.target_context(),
            next.target_context(),
            &[lam(U, app(v(2), op)), v(0)],
        )?;
        let both = compose(a, first, &h)?;
        assert_eq!(both.digest(), next.digest());
        assert_eq!(both.images(), next.images());
        for n in 0..9 {
            let w = word(a, n)?;
            let lhs = after(a, &after(a, &w, first)?, &h)?;
            let rhs = after(a, &w, next)?;
            for j in 0..2 {
                assert_eq!(lhs[j].digest(), rhs[j].digest());
            }
        }
        links.push(show(&h));
    }
    let attempt = upa::typed(assignments[0].target_context(), v(0), app(v(1), t(PT)));
    assert_eq!(a.check(&attempt).unwrap_err(), "TypeMismatch");
    Ok(json!({"assignments":classes,"forward":links,"unchanged_method_backwards":"TypeMismatch"}))
}

fn replay(a: &Authority) -> Result<Value, String> {
    let prior = read("fork-wire.json")?;
    assert_eq!(prior, issue(a)?);
    let mut views = vec![];
    let mut evidence = vec![];
    for (i, name) in MAPS.iter().enumerate() {
        let saved = read(&format!("{name}.json"))?;
        assert_eq!(saved, images(a, &prior, i)?);
        evidence.push(crossing(a, &saved)?);
        views.push(saved);
    }
    let mut pairs = vec![];
    for p in 0..3 {
        for q in 0..3 {
            pairs.push(paired(a, &views, p, q)?);
        }
    }
    let real = archived(a)?;
    let variants = rcs_controls(a)?;
    let archive = upa_archive(a, &prior)?;
    let pinned = challenge(a, &prior, &views)?;
    let extra = indexed(a, &prior)?;
    let anti = spines(a, &prior)?;
    store("alias.json", &alias(a)?);
    store("spines.json", &anti);
    println!("16 maps, 120 unequal motives and 2,304 retargeted starts checked.");
    println!("Three assignments and nine map pairs checked against one prior reference table.");
    Ok(
        json!({"names":MAPS,"evidence":evidence,"pairs":pairs,"rcs":real,"variants":variants,
        "upa_archive":archive,"shared_key":pinned,"indexed":extra}),
    )
}

// On a normal two-step start, inspect only the two outer motives.
// As in ForkViewActual.read-start, a lambda is frozen iff its body
// agrees with substitution of the point followed by weakening.
fn read_two(a: &Authority, term: &Term) -> Result<[bool; 2], String> {
    let peel = |t: &Term| -> Result<(bool, Term), String> {
        let Term::Apply {
            function: f,
            argument: z,
        } = t
        else {
            return Err("missing argument".into());
        };
        let Term::Apply {
            function: g,
            argument: b,
        } = f.as_ref()
        else {
            return Err("missing base".into());
        };
        let Term::Apply {
            function: h,
            argument: p,
        } = g.as_ref()
        else {
            return Err("missing motive".into());
        };
        if **h != a.head() || **z != PT {
            return Err("not a Unit step".into());
        }
        let Term::Lambda {
            parameter_type,
            body,
        } = p.as_ref()
        else {
            return Err("not a split profile".into());
        };
        assert_eq!(**parameter_type, U);
        let fixed = pen_m1_open::shift(&pen_m1_open::subst(body, 0, &PT), 1, 0);
        Ok((**body != fixed, (**b).clone()))
    };
    let (first, base) = peel(term)?;
    let (second, _) = peel(&base)?;
    Ok([first, second])
}

fn render_two(a: &Authority, target: &Sub, live: [bool; 2]) -> Term {
    let p = &target.images()[0];
    let Term::Lambda { body, .. } = p else {
        unreachable!()
    };
    let freeze = lam(
        U,
        pen_m1_open::shift(&pen_m1_open::subst(body, 0, &PT), 1, 0),
    );
    live.into_iter()
        .rev()
        .fold(target.images()[1].clone(), |base, flag| {
            a.apply(if flag { p.clone() } else { freeze.clone() }, base, PT)
        })
}

// Finite native test of the right spines of ForkAntichain. Pairwise
// nonfactorization requires the Agda proof, not a bounded map search.
fn spines(a: &Authority, prior: &Value) -> Result<Value, String> {
    const DEPTH: usize = 4;
    let pkg = upa::Package::reconstruct(a, &prior["authority"])?;
    let spine = |mask: usize, x: Term| {
        (0..DEPTH).fold(x.clone(), |tail, bit| {
            let leaf = if mask & (1 << bit) == 0 {
                PT
            } else {
                x.clone()
            };
            a.apply(lam(U, U), leaf, tail)
        })
    };
    let pinned = spine(0, PT);
    let dst = DependentContext(vec![pi(U, u(0)), app(v(0), pinned.clone())]);
    let method = app(v(1), pinned.clone());
    let mut maps: Vec<Sub> = vec![];
    let mut table = vec![];
    let mut rows = vec![];
    let mut pairs = 0;
    let mut all_starts = Set::new();
    for mask in 0..1 << DEPTH {
        assert_eq!(spine(mask, PT), pinned);
        let p = lam(U, app(v(2), spine(mask, v(0))));
        let f = map(a, a.clause().context(), &dst, &[p.clone(), v(0)])?;
        assert_eq!(f.target_context(), &dst);
        assert_eq!(f.images()[0], p);
        let domain = OpenJudgment::TypeFormation {
            context: dst.clone(),
            term: app(p.clone(), PT),
        };
        assert_eq!(
            a.check(&domain)?,
            OpenJudgment::TypeFormation {
                context: dst.clone(),
                term: method.clone()
            }
        );
        a.check(&upa::typed(&dst, v(0), method.clone()))?;
        for prev in &maps {
            let test = eq(&dst, p.clone(), prev.images()[0].clone(), pi(U, u(0)));
            assert_eq!(a.check(&test).unwrap_err(), "TypeMismatch");
            pairs += 1;
        }
        let mut starts = vec![];
        let mut proofs = vec![];
        let mut classes = vec![];
        for n in 0..9 {
            let steps = after(a, &word(a, n)?, &f)?;
            let proof = chain(a, &pkg, &steps)?;
            let t = start(a, &steps);
            let checked = upa::typed(&dst, t.clone(), method.clone());
            assert_eq!(a.check(&checked)?, checked);
            let label = proofs
                .iter()
                .position(|r| r == &proof)
                .unwrap_or(proofs.len());
            if label == proofs.len() {
                proofs.push(proof);
            }
            classes.push(label);
            assert_eq!(read_two(a, &t)?, [n / 3 != 0, n % 3 != 0]);
            all_starts.insert(serde_json::to_string(&t).unwrap());
            starts.push(t);
        }
        assert_eq!(classes, [0, 1, 1, 2, 3, 3, 2, 3, 3]);
        for i in 0..9 {
            for j in 0..9 {
                assert_eq!(starts[i] == starts[j], classes[i] == classes[j]);
            }
        }
        rows.push(
            json!({"bits":format!("{mask:04b}"),"family":p,"digest":f.digest(),"classes":classes}),
        );
        maps.push(f);
        table.push(starts);
    }
    assert_eq!(pairs, 120);
    assert_eq!(all_starts.len(), 49);
    let mut runs = 0;
    let mut identity_misses = 0;
    let mut frozen_misses = 0;
    let mut best_constant_misses = 0;
    for (x, source) in table.iter().enumerate() {
        for (y, target) in maps.iter().enumerate() {
            let mut frequencies = BTreeMap::new();
            for n in 0..9 {
                let expected = &table[y][n];
                // No x, y or n enters the reader. The renderer gets the
                // second assignment and the two bits alone.
                let decoded = read_two(a, &source[n])?;
                let answer = render_two(a, target, decoded);
                assert_eq!(&answer, expected);
                assert_eq!(source[n] == *expected, x == y || n == 0);
                identity_misses += usize::from(source[n] != *expected);
                frozen_misses += usize::from(render_two(a, target, [false, false]) != *expected);
                *frequencies
                    .entry(serde_json::to_string(expected).unwrap())
                    .or_insert(0) += 1;
                runs += 1;
            }
            best_constant_misses += 9 - frequencies.values().max().unwrap();
        }
    }
    assert_eq!(
        (runs, identity_misses, frozen_misses, best_constant_misses),
        (2304, 1920, 2048, 1280)
    );
    Ok(
        json!({"depth":DEPTH,"common_context":dst,"method_type":method,"maps":rows,
        "unequal_motives":pairs,"distinct_starts":all_starts.len(),"successful_retargetings":runs,
        "identity_failures":identity_misses,"all_frozen_failures":frozen_misses,
        "best_constant_failures":best_constant_misses}),
    )
}

// Same delivered query after two different maps on P,m,u. Only a
// verifier retaining the map can compute the requested image this way.
fn alias(a: &Authority) -> Result<Value, String> {
    let r = |x, y| a.apply(lam(U, U), x, y);
    let point = r(PT, PT);
    let base = vec![pi(U, u(0)), app(v(0), point.clone()), U];
    let src = DependentContext(base.clone());
    let t = app(v(2), r(PT, v(0)));
    let s = app(v(2), r(v(0), v(0)));
    let mut dst = src.clone();
    dst.0.push(t.clone());
    let keep = map(a, &src, &dst, &[v(3), v(2), v(1)])?;
    let fixed = lam(U, pen_m1_open::shift(&t, 2, 0));
    let freeze = map(a, &src, &dst, &[fixed, v(0), v(1)])?;
    assert_ne!(keep.digest(), freeze.digest());
    let normal = |f: &Sub, q: &Term| -> Result<Term, String> {
        let OpenJudgment::HasType { term, .. } =
            a.check(&upa::typed(f.target_context(), subst(f, q), u(0)))?
        else {
            unreachable!()
        };
        Ok(term)
    };
    let input = normal(&keep, &t)?;
    assert_eq!(input, normal(&freeze, &t)?);
    assert_ne!(subst(&keep, &t), subst(&freeze, &t));
    let left = normal(&keep, &s)?;
    let right = normal(&freeze, &s)?;
    assert_eq!(right, input);
    assert_eq!(
        a.check(&eq(&dst, left.clone(), right.clone(), u(0)))
            .unwrap_err(),
        "TypeMismatch"
    );
    a.check(&upa::typed(&dst, v(0), right.clone()))?;
    assert_eq!(
        a.check(&upa::typed(&dst, v(0), left.clone())).unwrap_err(),
        "TypeMismatch"
    );
    let mut rows = vec![];
    for (f, answer, other) in [(&keep, &left, &right), (&freeze, &right, &left)] {
        let raw = subst(f, &s);
        let yes = a.check(&eq(&dst, raw.clone(), answer.clone(), u(0)))?;
        assert_eq!(
            a.check(&eq(&dst, raw, other.clone(), u(0))).unwrap_err(),
            "TypeMismatch"
        );
        // D : Sort 0 -> Sort 0, d : D(answer).
        let mut ctx = dst.clone();
        ctx.0
            .extend([pi(u(0), u(0)), app(v(0), pen_m1_open::shift(answer, 1, 0))]);
        let hold = |ty: &Term| upa::typed(&ctx, v(0), app(v(1), pen_m1_open::shift(ty, 2, 0)));
        a.check(&hold(answer))?;
        assert_eq!(a.check(&hold(other)).unwrap_err(), "TypeMismatch");
        rows.push(json!({"map":show(f),"input":subst(f,&t),"checked":yes,"cross":"TypeMismatch"}));
    }
    let closed = DependentContext(vec![
        pi(U, u(0)),
        app(v(0), point.clone()),
        app(v(1), point.clone()),
    ]);
    let cut = map(a, &dst, &closed, &[v(2), v(1), PT, v(0)])?;
    let expected = app(v(2), point);
    for f in [&keep, &freeze] {
        let g = compose(a, f, &cut)?;
        assert_eq!(normal(&g, &t)?, expected);
        assert_eq!(normal(&g, &s)?, expected);
    }
    for ans in [&left, &right] {
        a.check(&upa::typed(&closed, v(0), subst(&cut, ans)))?;
    }
    Ok(
        json!({"open":rows,"same_normal_input":input,"keep_target":left,"freeze_target":right,
        "cut":show(&cut),"closed_common":expected}),
    )
}
