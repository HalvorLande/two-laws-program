//! Two orders of evaluating w(a). CRP-1 authenticates individual steps.
//! This driver additionally tests explicit specialization and cut. No
//! serialized data are accepted as premises. The original checker and
//! the stock kernel never receive a new rule.
use super::*;
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub,
    verify_typed_simultaneous_substitution_v1,
};
use upa::{Authority, v};

fn slot(i: usize) -> Expr {
    m(i, vec![])
}
fn fiber() -> Expr {
    m(0, vec![Expr::Unit])
}
fn a() -> Expr {
    ue(fiber(), slot(1), Expr::Unit)
}
fn w(x: Expr) -> Expr {
    ue(m(0, vec![local(0)]), x, Expr::Unit)
}
fn d(x: Expr) -> Expr {
    m(2, vec![x])
}
fn beta(l: Expr, r: Expr) -> Schema {
    equation(unit_beta().metas, l, r, fiber())
}
fn proof_source(claim: &Schema) -> Schema {
    let mut source = claim.clone();
    source.ty = source.metas.last().unwrap().result.clone();
    source
}

fn substitution(k: &Authority, src: &Schema, dst: &Schema, imgs: &[Term]) -> Result<Sub, String> {
    match verify_typed_simultaneous_substitution_v1(
        k.b.kernel(),
        k.signature(),
        &src.context(k)?,
        &dst.context(k)?,
        imgs,
    ) {
        AuditDecision::Proven(sub) => Ok(sub),
        other => Err(format!("typed substitution unresolved: {other:?}")),
    }
}
fn receipt(s: &Sub) -> Value {
    json!({"images":s.images(),"digest":s.digest(),"from":s.source_context(),"to":s.target_context()})
}

// Check the two transported endpoint types by actual stock computation.
// Evidence must agree literally. These conversions only bridge the
// presentation at the given endpoint, never the two endpoints themselves.
fn bridge(k: &Authority, src: &Schema, dst: &Schema, sub: &Sub) -> Result<Value, String> {
    assert_eq!(sub.source_context(), &src.context(k)?);
    assert_eq!(sub.target_context(), &dst.context(k)?);
    let (
        OpenJudgment::HasType { term: u, ty: x, .. },
        OpenJudgment::HasType {
            term: v,
            ty: y,
            context: c,
        },
    ) = (src.compile(k)?, dst.compile(k)?)
    else {
        return Err("typing judgments required".into());
    };
    let ty = sub.apply(&x).ok_or("bad type image")?;
    let term = sub.apply(&u).ok_or("bad term image")?;
    assert_eq!(term, v);
    let eq = upa::eq(&c, ty.clone(), y.clone(), upa::u(0));
    Ok(json!({"evidence":term,"types_literal":ty==y,"bridge":eq,"stock":k.check(&eq)?}))
}

struct Step {
    from: Schema,
    to: Schema,
    record: Value,
}

// q is one authenticated equation over P,b. For a=b under w replace
// its predicate with Q(y)=D(w(y)). No primitive equality w(a)=w(b)
// is assumed. For every step the evidence parameter d is fresh.
fn step(k: &Authority, world: &World, q: &Schema, under: bool) -> Result<Step, String> {
    let expected = q.transport()?;
    let verified = world.transport(k, q, &expected)?;
    assert_eq!(verified["equation_proof"], world.execute(k, q)?);
    let proof = &verified["proof"]["upa_transport"];
    assert_eq!(
        proof["beta_instance"],
        verified["equation_proof"]["proof"]["instance"]
    );
    assert_eq!(proof["evidence"], json!(v(0)));
    let action = |y| if under { w(y) } else { y };
    let l = action(q.left.clone());
    let r = action(q.right.clone().ok_or("equation required")?);
    let mut ctx = q.metas.clone();
    ctx.push(md(vec![fiber()], s(0)));
    ctx.push(md(vec![], d(l.clone())));
    let from = typed(ctx.clone(), slot(3), d(l));
    let to = typed(ctx.clone(), slot(3), d(r));
    let source = world.execute(k, &from)?;
    let formation = world.execute(k, &typed(ctx.clone(), to.ty.clone(), s(0)))?;
    let stock = deny("same d retyped without transport", world.execute(k, &to));
    assert_eq!(stock["reason"], "TypeMismatch");

    let pred = if under { lambdaw(k, &ctx)? } else { v(1) };
    let sub = substitution(k, &expected, &to, &[v(3), v(2), pred, v(0)])?;
    let left = bridge(k, &proof_source(&expected), &from, &sub)?;
    let right = bridge(k, &expected, &to, &sub)?;
    assert_eq!(left["types_literal"], !under);
    assert_eq!(right["types_literal"], !under);
    let direct = if under {
        let failed = deny(
            "specialized predicate as generic claim",
            world.transport(k, q, &to),
        );
        assert_eq!(
            failed["reason"],
            "transport claim is not the contextual equation consequence"
        );
        failed
    } else {
        assert_eq!(expected, to);
        Value::Null
    };
    Ok(Step {
        record: json!({"transport":verified,"source":source,"formation":formation,
        "substitution":receipt(&sub),"left":left,"right":right,"raw":stock,"direct":direct}),
        from,
        to,
    })
}

fn lambdaw(k: &Authority, ctx: &[MetaDecl]) -> Result<Term, String> {
    // Backend image of a contextual parameter, never a new public grant.
    l(fiber(), d(w(local(0)))).compile(k, ctx, 0)
}

// Challenge the boundary with a direct conversion of the two middle
// types. Reifying D separately checks the absence of public Functions.
fn controls(k: &Authority, world: &World, outer: &Step, lift: &Step) -> Result<Value, String> {
    let middle = equation(
        outer.from.metas.clone(),
        outer.to.ty.clone(),
        lift.to.ty.clone(),
        s(0),
    );
    let stock = k.check(&middle.compile(k)?).unwrap_err();
    assert_eq!(stock, "TypeMismatch");
    let cmp = deny("middle types directly equal", world.execute(k, &middle));
    assert_eq!(cmp["reason"], "outside registered Unit equation profile");
    let object = outer.from.reify_family(2)?;
    assert_eq!(object.compile(k)?, outer.from.compile(k)?);
    let guard = deny("object predicate", world.execute(k, &object));
    assert_eq!(guard["reason"], "unavailable public rules: [Functions]");
    Ok(json!({"middle":middle,"stock":stock,"crp":cmp,"guard":guard}))
}

// Experimental cut for just two generated Steps. The new d in the
// second telescope must start at the exact type reached by the first
// action. All four endpoints are independent of this d by construction.
// This is an external check on verified data, not World::transport.
fn cut(first: &Step, second: &Step) -> Result<Schema, String> {
    let x = &first.to;
    let y = &second.from;
    if x.metas[..3] != y.metas[..3]
        || x.ty != y.ty
        || y.ty != y.metas[3].result
        || x.left != y.left
        || y.left != slot(3)
        || x.metas != first.from.metas
        || y.metas != second.to.metas
        || x.left != first.from.left
        || y.left != second.to.left
    {
        return Err("mismatched intermediate".into());
    }
    Ok(typed(
        first.from.metas.clone(),
        first.from.left.clone(),
        second.to.ty.clone(),
    ))
}

// The first result cannot fill the next input d by ordinary typing in
// the starting context. Test the exact missing premise, not an Unknown
// result from the higher-level typed-substitution API.
fn seam(k: &Authority, world: &World, x: &Step, y: &Step) -> Result<Value, String> {
    let result = cut(x, y)?;
    let middle = typed(
        x.from.metas.clone(),
        slot(3),
        y.from.metas[3].result.clone(),
    );
    assert_eq!(middle, x.to);
    let stock = k.check(&middle.compile(k)?).unwrap_err();
    assert_eq!(stock, "TypeMismatch");
    let crp = deny(
        "final consequence via ordinary use",
        world.execute(k, &result),
    );
    assert_eq!(crp["reason"], "TypeMismatch");
    let attempt = beta(w(a()), slot(1));
    assert_eq!(attempt.transport()?, result);
    let shortcut = deny(
        "shortcut via one transport",
        world.transport(k, &attempt, &result),
    );
    assert_eq!(shortcut["reason"], "TypeMismatch");
    Ok(
        json!({"middle":middle,"stock":stock,"proposed_output":result.compile(k)?,
        "ordinary":crp,"shortcut":shortcut}),
    )
}

// After D becomes constant Unit, the same open evidence z:Unit is
// stock-typable at every stage. All four local actions and the common
// proposed conclusion specialize to the very same public judgment.
fn constant(
    k: &Authority,
    world: &World,
    steps: [&Step; 4],
    result: &Schema,
) -> Result<Value, String> {
    let mut ctx = unit_beta().metas;
    ctx.push(md(vec![], Expr::UnitType));
    let dst = typed(ctx.clone(), slot(2), Expr::UnitType);
    let read = world.execute(k, &dst)?;
    let pred = l(fiber(), Expr::UnitType).compile(k, &ctx, 0)?;
    let mut rows = vec![];
    let mut maps = vec![];
    for st in steps {
        let sub = substitution(k, &st.from, &dst, &[v(2), v(1), pred.clone(), v(0)])?;
        let src = bridge(k, &st.from, &dst, &sub)?;
        let tgt = bridge(k, &st.to, &dst, &sub)?;
        rows.push(json!({"sub":receipt(&sub),"in":src,"out":tgt}));
        maps.push(sub);
    }
    let end = bridge(k, result, &dst, &maps[0])?;
    assert_eq!(maps[0], maps[2]);
    assert_eq!(end, rows[1]["out"]);
    assert_eq!(end, rows[3]["out"]);
    Ok(json!({"public":read,"actions":rows,"final":end}))
}

// Name the inner call by h:P(*) and then inline h:=a. Weakening the
// original context does not turn h into a definition. Only the actual
// substitution reproduces the equation and both transport endpoints.
fn named(k: &Authority, world: &World, first: &Step) -> Result<Value, String> {
    let mut c = unit_beta().metas;
    c.push(md(vec![], fiber()));
    let q = equation(c.clone(), w(slot(2)), slot(2), fiber());
    let goal = q.transport()?;
    let proof = world.transport(k, &q, &goal)?;
    let refuse = deny(
        "bare h equals b",
        world.execute(k, &equation(c, slot(2), slot(1), fiber())),
    );
    assert_eq!(refuse["reason"], "TypeMismatch");
    let dest = &first.to;
    let val = a().compile(k, &dest.metas, 0)?;
    let map = substitution(k, &goal, dest, &[v(3), v(2), val, v(1), v(0)])?;
    let source = bridge(k, &proof_source(&goal), &first.from, &map)?;
    let target = bridge(k, &goal, dest, &map)?;
    assert_eq!(source["types_literal"], true);
    assert_eq!(target["types_literal"], true);
    let inline = beta(w(a()), a());
    let sub = substitution(
        k,
        &q,
        &inline,
        &[v(1), v(0), a().compile(k, &inline.metas, 0)?],
    )?;
    let (
        OpenJudgment::DefinitionallyEqual {
            left: l,
            right: r,
            ty: t,
            ..
        },
        j,
    ) = (q.compile(k)?, inline.compile(k)?)
    else {
        unreachable!()
    };
    let apply = |term| sub.apply(&term).expect("scoped");
    assert_eq!(
        upa::eq(sub.target_context(), apply(l), apply(r), apply(t)),
        j
    );
    let before = &proof["proof"]["upa_transport"]["beta_instance"];
    let after = &first.record["transport"]["proof"]["upa_transport"]["beta_instance"];
    assert_ne!(before, after);
    assert_eq!(before["beta_digest"], after["beta_digest"]);
    assert_ne!(before["substitution_digest"], after["substitution_digest"]);
    Ok(json!({"named":proof,"denied":refuse,"inline":receipt(&sub),
        "lifted":receipt(&map),"source":source,"target":target}))
}

// Separate copy of the same boundary. The stock checks below verify the
// images and endpoint bridges, never a new native inverse rule.
fn reversal(k: &Authority, world: &World) -> Result<Value, String> {
    let eq = unit_beta();
    let action = eq.transport()?;
    let verified = world.transport(k, &eq, &action)?;
    let mut ctx = eq.metas.clone();
    ctx.push(md(vec![fiber()], s(0)));
    let a = d(w(slot(1)));
    let b = d(slot(1));
    let mut input = ctx.clone();
    input.push(md(vec![], b.clone()));
    let given = world.execute(k, &typed(input.clone(), slot(3), b.clone()))?;
    let rev = typed(input, slot(3), a.clone());
    let raw = deny("reverse variable", world.execute(k, &rev));
    assert_eq!(raw["reason"], "TypeMismatch");
    let wrong = deny("reverse claim", world.transport(k, &eq, &rev));
    assert_eq!(
        wrong["reason"],
        "transport claim is not the contextual equation consequence"
    );

    let id = l(a.clone(), local(0));
    let pred = l(fiber(), p(d(local(0)), a.clone()));
    let src = typed(ctx.clone(), id.clone(), p(a.clone(), a.clone()));
    let dst = typed(ctx.clone(), id.clone(), p(b, a));
    let guard = deny("identity before Functions", world.execute(k, &src));
    assert_eq!(guard["reason"], "unavailable public rules: [Functions]");
    let mut extended = World::reopen(k, &world.wire())?;
    extended.publish(k, &certify(k, Rule::Functions, &k.packet()?)?)?;
    let start = extended.execute(k, &src)?;
    let end = deny("identity without replacement", extended.execute(k, &dst));
    assert_eq!(end["reason"], "TypeMismatch");
    let images = [
        v(2),
        v(1),
        pred.compile(k, &ctx, 0)?,
        id.compile(k, &ctx, 0)?,
    ];
    let sub = substitution(k, &action, &dst, &images)?;
    let left = bridge(k, &proof_source(&action), &src, &sub)?;
    let right = bridge(k, &action, &dst, &sub)?;
    Ok(json!({"given":given,"raw":raw,"wrong":wrong,"guard":guard,
      "start":start,"end_without_action":end,"verified":verified,
      "images":receipt(&sub),"source":left,"target":right}))
}

pub(super) fn dispatch() -> Result<(), String> {
    let k = Authority::load()?;
    let mut issued = World::empty();
    let origin = k.packet()?;
    for rule in [
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ] {
        assert_eq!(issued.publish(&k, &certify(&k, rule, &origin)?)?, 1);
    }
    let path = Path::new("routes-boundary.json");
    write(path, &issued.wire())?;
    let world = World::reopen(&k, &load(path)?)?;
    assert_eq!(world.next(), vec![Rule::Functions, Rule::Sums]);

    let outer = step(&k, &world, &beta(w(a()), a()), false)?;
    let inner = beta(a(), slot(1));
    let finish = step(&k, &world, &inner, false)?;
    let lift = step(&k, &world, &inner, true)?;
    let last = step(&k, &world, &unit_beta(), false)?;
    let digests = [&outer, &finish, &lift, &last].map(|step| {
        step.record["transport"]["proof"]["upa_transport"]["beta_instance"]["substitution_digest"]
            .as_str()
            .expect("substitution digest")
    });
    assert_eq!(digests.into_iter().collect::<BTreeSet<_>>().len(), 3);
    assert_eq!(finish.record["transport"], lift.record["transport"]);
    assert_ne!(finish.record["substitution"], lift.record["substitution"]);
    assert_eq!(outer.from, lift.from);
    assert_ne!(outer.to.ty, lift.to.ty);
    assert_ne!(outer.record["transport"], lift.record["transport"]);
    let left = cut(&outer, &finish)?;
    let right = cut(&lift, &last)?;
    assert_eq!(left, right);
    assert_eq!(left.compile(&k)?, right.compile(&k)?);
    assert_eq!(left.ty, d(slot(1)));
    let crossed = deny("replace a by w(b) mid-route", cut(&outer, &last));
    let swapped = deny("replace w(b) by a mid-route", cut(&lift, &finish));
    let missed = deny(
        "congruence as direct Unit equation",
        world.execute(&k, &beta(w(a()), w(slot(1)))),
    );
    assert_eq!(missed["reason"], "TypeMismatch");
    let direct = seam(&k, &world, &outer, &finish)?;
    let lifted = seam(&k, &world, &lift, &last)?;
    assert_eq!(direct["proposed_output"], lifted["proposed_output"]);
    let restricted = constant(&k, &world, [&outer, &finish, &lift, &last], &left)?;
    let inline = named(&k, &world, &outer)?;
    let controls = controls(&k, &world, &outer, &lift)?;
    assert_eq!(issued.wire(), world.wire());
    write(
        Path::new("routes.json"),
        &json!({
            "profile":"CRP-1/routes","identity":identity(),"grants":world.grants,
            "outer_first":[outer.record,finish.record],"inner_first":[lift.record,last.record],
            "experimental_cut":{"outer":direct,"inner":lifted,"crossed":crossed,"swapped":swapped},
            "no_direct_congruence":missed,"constant":restricted,"named":inline,"controls":controls,
            "reversal":reversal(&k,&world)?
        }),
    )?;
    println!(
        "Checked two orders, three distinct beta instances, four local actions and both cut boundaries."
    );
    println!(
        "The experimental cuts agree. Stock typing refuses both open intermediate assignments."
    );
    Ok(())
}
