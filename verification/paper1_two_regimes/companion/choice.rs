//! Issue two client substitutions before the late argument is supplied.
//! Neither is an additional CRP-1 publication. The checker, schemas,
//! public state and guarded execution all come from the pinned parent.
use super::*;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    verify_typed_simultaneous_substitution_v1,
};
use serde::{Deserialize, Serialize};
use upa::{Authority, v};

fn world(a: &Authority) -> Result<World, String> {
    let mut w = World::empty();
    let packet = a.packet()?;
    for rule in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert_eq!(w.publish(a, &certify(a, rule, &packet)?)?, 1);
    }
    assert_eq!(w.next(), vec![Rule::Functions, Rule::Sums]);
    Ok(w)
}

type Packet = [Schema; 3];

fn generic() -> Result<Packet, String> {
    let rules = schemas(Rule::UnitElimination);
    let use_ = &rules[0].1;
    let beta = &rules[1].1;
    Ok([use_.clone(), beta.clone(), beta.transport()?])
}

fn keys() -> [String; 2] {
    let rules = schemas(Rule::UnitElimination);
    [rules[0].0.to_string(), rules[1].0.to_string()]
}

fn digest(v: &Value) -> Digest {
    Digest::of_domain_bytes("CRP-1/choice", &serde_json::to_vec(v).unwrap())
}

fn read<T: serde::de::DeserializeOwned>(name: &str) -> Result<T, String> {
    serde_json::from_value(load(Path::new(name))?).map_err(|e| e.to_string())
}

fn var(slot: usize) -> Expr {
    m(slot, vec![])
}

fn value(a: &Authority, c: &[MetaDecl], x: &Expr) -> Result<Term, String> {
    x.compile(a, c, 0)
}

fn unit() -> MetaDecl {
    md(vec![], Expr::UnitType)
}

// First context P,b,a,t,K with t formal. Later P,b,a,u,v,K.
// K(z):P(*) is an additional contextual consumer, common to both.
fn context(late: bool) -> Vec<MetaDecl> {
    let mut c = unit_beta().metas;
    c.extend([unit(), unit()]);
    if late {
        c.push(unit());
    }
    c.push(md(vec![Expr::UnitType], m(0, vec![Expr::Unit])));
    c
}

fn packet(c: &[MetaDecl], b: Expr, z: Expr) -> Result<Packet, String> {
    let family = |x| m(0, vec![x]);
    let call = |x| ue(family(local(0)), b.clone(), x);
    let use_ = typed(c.to_vec(), call(z.clone()), family(z));
    let beta = equation(c.to_vec(), call(Expr::Unit), b.clone(), family(Expr::Unit));
    let tr = beta.transport()?;
    Ok([use_, beta, tr])
}

fn execute(a: &Authority, w: &World, p: &Packet) -> Result<Value, String> {
    let [use_, beta, tr] = p;
    let u = w.execute(a, use_)?;
    let eq = w.execute(a, beta)?;
    let action = w.transport(a, beta, tr)?;
    assert_eq!(action["equation_proof"], eq);
    assert_eq!(
        action["proof"]["upa_transport"]["beta_instance"],
        eq["proof"]["instance"]
    );
    Ok(json!({"use":u,"beta":eq,"transport":action}))
}

fn typed_map(a: &Authority, src: &Schema, dst: &Schema, images: &[Term]) -> Result<Sub, String> {
    let x = src.context(a)?;
    let y = dst.context(a)?;
    match verify_typed_simultaneous_substitution_v1(a.b.kernel(), a.signature(), &x, &y, images) {
        AuditDecision::Proven(s) => Ok(s),
        reason => Err(format!("typed map unresolved {reason:?}")),
    }
}

fn image(a: &Authority, src: &Schema, dst: &Schema, images: &[Term]) -> Result<Sub, String> {
    let sub = typed_map(a, src, dst, images)?;
    let map = |t| sub.apply(t).ok_or("ill-scoped image");
    let target = dst.compile(a)?;
    let c = target.context();
    let actual = match &src.compile(a)? {
        OpenJudgment::HasType { term, ty, .. } => upa::typed(c, map(term)?, map(ty)?),
        OpenJudgment::DefinitionallyEqual {
            left, right, ty, ..
        } => upa::eq(c, map(left)?, map(right)?, map(ty)?),
        _ => return Err("outside contextual use".into()),
    };
    if target != actual {
        return Err("wrong image for this client".into());
    }
    Ok(sub)
}

fn lift(map: &[Term]) -> Vec<Term> {
    let mut lifted = map
        .iter()
        .map(|t| pen_m1_open::shift(t, 2, 0))
        .collect::<Vec<_>>();
    lifted.extend([v(1), v(0)]);
    lifted
}

fn instances(a: &Authority, dst: &Packet, assignment: &[Term; 3]) -> Result<[Sub; 3], String> {
    let g = generic()?;
    Ok([
        image(a, &g[0], &dst[0], assignment)?,
        image(a, &g[1], &dst[1], &assignment[..2])?,
        image(a, &g[2], &dst[2], &lift(&assignment[..2]))?,
    ])
}

fn triangle(a: &Authority, f: &Sub, g: &Sub, h: &Sub) -> Result<Value, String> {
    match compose_typed_substitutions_v1(a.b.kernel(), a.signature(), f, g) {
        AuditDecision::Proven(fg) => assert_eq!(&fg, h),
        reason => return Err(format!("unresolved composite {reason:?}")),
    };
    Ok(json!({"before":f.digest(),"after":g.digest(),"direct":h.digest()}))
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Commitment {
    ports: [String; 2],
    images: [Term; 3],
}

impl Commitment {
    fn issue(slot: usize) -> Self {
        Commitment {
            ports: keys(),
            images: [v(4), v(3), v(4 - slot as u32)],
        }
    }

    fn open(&self, a: &Authority, w: &World) -> Result<(usize, Packet, [Sub; 3]), String> {
        if self.ports != keys() {
            return Err("wrong premise keys".into());
        }
        let slot = match self.images[2] {
            ref t if *t == v(2) => 2,
            ref t if *t == v(1) => 3,
            _ => return Err("outside two projection templates".into()),
        };
        let c = context(false);
        let p = packet(&c, var(1), var(slot))?;
        let maps = instances(a, &p, &self.images)?;
        execute(a, w, &p)?;
        Ok((slot, p, maps))
    }
}

// This stage has no late assignment, only the bound argument t.
// The two choices are represented by typed images, with no extra tag.
fn issue() -> Result<(), String> {
    let a = Authority::load()?;
    let w = world(&a)?;
    let wire = w.wire();
    let cs = [Commitment::issue(2), Commitment::issue(3)];
    for c in &cs {
        let (slot, _, _) = c.open(&a, &w)?;
        execute(&a, &w, &constant(&context(false), var(slot), var(2))?)?;
        assert_eq!(wire, w.wire());
    }
    write(Path::new("choice-commitments.json"), &json!(cs))?;
    write(Path::new("choice-boundary.json"), &wire)
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Assignment {
    a: Expr,
    t: Expr,
}

// A new process supplies the assignment without reading either record.
// Include two fresh arguments, identification with a, and two point tests.
fn request() -> Result<(), String> {
    let mut cases = vec![];
    for t in [var(4), var(3), var(2), Expr::Unit] {
        cases.push(Assignment { a: var(2), t });
    }
    cases.push(Assignment {
        a: Expr::Unit,
        t: Expr::Unit,
    });
    write(Path::new("choice-late.json"), &json!(cases))
}

fn projection(a: &Authority, w: &World, c: &[MetaDecl], z: &Expr) -> Result<Value, String> {
    w.execute(a, &typed(c.to_vec(), z.clone(), Expr::UnitType))
}

// Both outputs have exactly the same public type. Only the chosen
// seed changes, and the registered computation returns that seed.
fn constant(c: &[MetaDecl], z: Expr, x: Expr) -> Result<Packet, String> {
    let call = |y| ue(Expr::UnitType, z.clone(), y);
    let use_ = typed(c.to_vec(), call(x), Expr::UnitType);
    let beta = equation(c.to_vec(), call(Expr::Unit), z, Expr::UnitType);
    Ok([use_, beta.clone(), beta.transport()?])
}

// For the second use the chosen projection is no longer a scrutinee.
// K(z):P(*) enters the method argument and hence both linked records.
fn seeded(a: &Authority, w: &World, c: &[MetaDecl], z: &Expr) -> Result<Value, String> {
    let b = m(c.len() - 1, vec![z.clone()]);
    let p = packet(c, b.clone(), var(4))?;
    let images = [v(5), value(a, c, &b)?, v(1)];
    instances(a, &p, &images)?;
    execute(a, w, &p)
}

fn run(
    a: &Authority,
    w: &World,
    commit: &Commitment,
    late: &[Assignment],
) -> Result<Value, String> {
    let (slot, prior, maps) = commit.open(a, w)?;
    let fixed = constant(&context(false), var(slot), var(2))?;
    let c = context(true);
    let mut rows = vec![];
    for q in late {
        let z = if slot == 2 { &q.a } else { &q.t };
        let p = packet(&c, var(1), z.clone())?;
        let direct = instances(a, &p, &[v(5), v(4), value(a, &c, z)?])?;
        let later = [v(5), v(4), value(a, &c, &q.a)?, value(a, &c, &q.t)?, v(0)];
        let specialized = constant(&c, z.clone(), q.a.clone())?;
        let mut triangles = vec![];
        for i in 0..3 {
            let step = if i == 2 { lift(&later) } else { later.to_vec() };
            let second = image(a, &prior[i], &p[i], &step)?;
            image(a, &fixed[i], &specialized[i], &step)?;
            triangles.push(triangle(a, &maps[i], &second, &direct[i])?);
        }
        rows.push(
            json!({"triangles":triangles,"projection":projection(a,w,&c,z)?,
            "use_panel":execute(a,w,&p)?,"seed_panel":seeded(a,w,&c,z)?,
            "constant_panel":execute(a,w,&specialized)?}),
        );
    }
    Ok(json!(rows))
}

fn receive() -> Result<(), String> {
    let a = Authority::load()?;
    let wire = load(Path::new("choice-boundary.json"))?;
    let w = World::reopen(&a, &wire)?;
    let late: Vec<Assignment> = read("choice-late.json")?;
    let cs: [Commitment; 2] = read("choice-commitments.json")?;
    let answers = cs
        .iter()
        .map(|c| run(&a, &w, c, &late))
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(w.wire(), wire);
    write(Path::new("choice-answers.json"), &json!(answers))
}

// A single hypothetical contextual parameter F(t):Unit handles the two
// substitutions. Reifying it as a public object preserves the backend
// judgment but alters permission. Backend lambda images are used here
// only for comparing the contextual instances after ordinary beta.
fn parameter(a: &Authority, w: &World) -> Result<Value, String> {
    let c = context(true);
    let mut params = c.clone();
    params.push(md(vec![Expr::UnitType], Expr::UnitType));
    let call = typed(params.clone(), m(6, vec![var(4)]), Expr::UnitType);
    let output = packet(&params, var(1), call.left.clone())?;
    let response = execute(a, w, &output)?;
    let object = output[0].reify_family(6)?;
    assert_eq!(object.compile(a)?, output[0].compile(a)?);
    let denied = w.execute(a, &object).unwrap_err();
    assert_eq!(denied, "unavailable public rules: [Functions]");
    let mut strong = World::reopen(a, &w.wire())?;
    assert_eq!(
        strong.publish(a, &certify(a, Rule::Functions, &a.packet()?)?)?,
        1
    );
    let enabled = strong.execute(a, &object)?;
    assert_eq!(enabled["backend"], response["use"]["backend"]);
    let mut comparisons = vec![];
    for (body, z) in [(v(4), var(2)), (v(0), var(4))] {
        let p = packet(&c, var(1), z)?;
        let images = [
            v(5),
            v(4),
            v(3),
            v(2),
            v(1),
            v(0),
            upa::lam(Term::UnitType, body),
        ];
        let map = typed_map(a, &output[0], &p[0], &images)?;
        let OpenJudgment::HasType { term, ty, .. } = output[0].compile(a)? else {
            unreachable!()
        };
        let OpenJudgment::HasType {
            context,
            term: t,
            ty: y,
        } = p[0].compile(a)?
        else {
            unreachable!()
        };
        let left = map.apply(&term).ok_or("missing projection body")?;
        let source_ty = map.apply(&ty).ok_or("missing motive")?;
        let type_eq = a.check(&upa::eq(&context, source_ty, y.clone(), upa::u(0)))?;
        let term_eq = a.check(&upa::eq(&context, left, t, y))?;
        image(a, &output[1], &p[1], &images)?;
        image(a, &output[2], &p[2], &lift(&images))?;
        comparisons.push(json!({"images":images,"term":term_eq,"type":type_eq}));
    }
    Ok(
        json!({"reads":w.execute(a,&call)?,"contextual":response,"comparisons":comparisons,
        "refused":denied,"object":enabled}),
    )
}

fn controls(a: &Authority, w: &World, cs: &[Commitment; 2]) -> Result<Value, String> {
    let mut result = vec![];
    let c = context(true);
    for (x, y) in [(2, 4), (4, 2)] {
        let mut crossed = constant(&c, var(x), var(2))?[1].clone();
        crossed.right = Some(var(y));
        let refusal = deny(
            "constant Unit beta with wrong output",
            w.execute(a, &crossed),
        );
        assert_eq!(refusal["reason"], "TypeMismatch");
        result.push(refusal);
        let mut bad = packet(&c, var(1), var(x))?[0].clone();
        bad.ty = m(0, vec![var(y)]);
        let err = w.execute(a, &bad).unwrap_err();
        assert_eq!(err, "TypeMismatch");
        result.push(json!({"crossed_result":bad,"reason":err}));
        let seed = |slot| m(5, vec![var(slot)]);
        let p = packet(&c, seed(x), var(4))?;
        let mut switched = p[1].clone();
        switched.right = Some(seed(y));
        let err = w.execute(a, &switched).unwrap_err();
        assert_eq!(err, "TypeMismatch");
        result.push(json!({"crossed_seed":switched,"reason":err}));
        let wrong = packet(&c, seed(y), var(4))?[2].clone();
        let err = w.transport(a, &p[1], &wrong).unwrap_err();
        assert_eq!(
            err,
            "transport claim is not the contextual equation consequence"
        );
        result.push(json!({"crossed_transport":wrong,"reason":err}));
    }
    let comparison = equation(c, var(2), var(4), Expr::UnitType);
    let err = w.execute(a, &comparison).unwrap_err();
    assert_eq!(err, "TypeMismatch");
    result.push(json!({"open_equality":comparison,"reason":err}));
    let mut broken = cs[0].clone();
    broken.ports.swap(0, 1);
    assert!(broken.open(a, w).is_err());
    let mut broken = cs[0].clone();
    broken.images[2] = Term::Unit;
    assert!(broken.open(a, w).is_err());
    let assigned = cs[0].open(a, w)?.1;
    let other = cs[1].open(a, w)?.1;
    // Even another legitimate typed map cannot certify this earlier
    // assignment. The public rule itself admits both as different uses.
    let g = generic()?;
    typed_map(a, &g[0], &assigned[0], &cs[1].images)?;
    assert_eq!(
        image(a, &g[0], &assigned[0], &cs[1].images)
            .err()
            .as_deref(),
        Some("wrong image for this client")
    );
    let swap = [v(4), v(3), v(1), v(2), v(0)];
    let iso = image(a, &assigned[0], &other[0], &swap)?;
    let inverse = image(a, &other[0], &assigned[0], &swap)?;
    let id = image(
        a,
        &assigned[0],
        &assigned[0],
        &[v(4), v(3), v(2), v(1), v(0)],
    )?;
    let exchange = triangle(a, &iso, &inverse, &id)?;
    Ok(json!({"checks":result,"exchange":exchange,
       "swapped_keys_rejected":true,"outside_scope_rejected":true,
       "crossed_typed_map_rejected":true}))
}

// Independent direct execution knows the original two assignments.
// It never reads a selected slot from the saved data.
fn compare() -> Result<(), String> {
    let a = Authority::load()?;
    let w = world(&a)?;
    let wire = load(Path::new("choice-boundary.json"))?;
    assert_eq!(wire, w.wire());
    let cs = [Commitment::issue(2), Commitment::issue(3)];
    assert_eq!(load(Path::new("choice-commitments.json"))?, json!(cs));
    assert_eq!(cs[0].ports, cs[1].ports);
    assert_eq!(cs[0].images[..2], cs[1].images[..2]);
    assert_ne!(cs[0].images[2], cs[1].images[2]);
    let late: Vec<Assignment> = read("choice-late.json")?;
    assert_eq!(late.len(), 5);
    let c = context(true);
    let answers = load(Path::new("choice-answers.json"))?;
    let mut results = vec![];
    for (j, q) in late.iter().enumerate() {
        let same = j == 2 || j == 4;
        assert_eq!(q.a == q.t, same);
        for (p, z) in [&q.a, &q.t].into_iter().enumerate() {
            let actual = &answers[p][j];
            let direct = packet(&c, var(1), z.clone())?;
            assert_eq!(actual["use_panel"], execute(&a, &w, &direct)?);
            assert_eq!(actual["projection"], projection(&a, &w, &c, z)?);
            assert_eq!(actual["seed_panel"], seeded(&a, &w, &c, z)?);
            assert_eq!(
                actual["constant_panel"],
                execute(&a, &w, &constant(&c, z.clone(), q.a.clone())?)?
            );
            assert_eq!(
                actual["constant_panel"]["beta"]["executed_result"],
                json!(value(&a, &c, z)?)
            );
        }
        let first = &answers[0][j];
        let second = &answers[1][j];
        assert_eq!(first["projection"] == second["projection"], same);
        assert_eq!(
            first["constant_panel"]["beta"]["schema"]["ty"],
            json!(Expr::UnitType)
        );
        assert_eq!(
            second["constant_panel"]["beta"]["schema"]["ty"],
            json!(Expr::UnitType)
        );
        assert_eq!(
            first["constant_panel"]["beta"]["executed_result"]
                == second["constant_panel"]["beta"]["executed_result"],
            same
        );
        assert_eq!(
            first["use_panel"]["use"] == second["use_panel"]["use"],
            same
        );
        for key in ["beta", "transport"] {
            assert_eq!(first["use_panel"][key], second["use_panel"][key]);
            assert_eq!(first["seed_panel"][key] == second["seed_panel"][key], same);
            assert_eq!(
                first["constant_panel"][key] == second["constant_panel"][key],
                same
            );
        }
        for k in 1..3 {
            assert_eq!(first["triangles"][k], second["triangles"][k]);
        }
        assert_eq!(
            first["triangles"][0]["direct"] == second["triangles"][0]["direct"],
            same
        );
        results.push(json!({"assignment":q,"same_response":same,
          "first":first["triangles"],"second":second["triangles"]}));
    }
    let checks = controls(&a, &w, &cs)?;
    let param = parameter(&a, &w)?;
    assert_eq!(w.wire(), wire);
    write(
        Path::new("choice.json"),
        &json!({
       "profile":"CRP-1/choice","identity":identity(),"grants":w.grants,
       "wire":digest(&wire),"client_substitutions":cs,"rows":results,
       "replayed_answers":digest(&answers),"shared_contextual_parameter":param,
       "controls":checks,"direct_evidence_agreement":true}),
    )?;
    println!(
        "Reopened two precommitted projection maps at five assignments. Checked 30 substitution triangles."
    );
    println!(
        "The projections differ on three assignments and agree on two. Beta and transport retain the distinction in both seed controls."
    );
    println!(
        "A contextual parameter accepts both typed images. Its object presentation requires Functions."
    );
    Ok(())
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
