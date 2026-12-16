//! Delayed calls and the fresh-function comparison. No reader rule is installed.
use super::*;
use pen_m1_open::shift;

pub(crate) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let source = Path::new("source.json");
    match std::env::args().nth(1).as_deref() {
        Some("issue") => write(source, &archive(&a)?),
        Some("replay") => {
            let old = load(source)?;
            assert_eq!(old, archive(&a)?);
            let w = upa::World::reopen(&a, &old["UPA"])?;
            let four = World::reopen(&a, &old["CRP"])?;
            let mut extended = World::reopen(&a, &old["CRP"])?;
            let modules = load(Path::new("docs/open_s0/pen_contextual_rules/result.json"))?;
            let grant = &modules["modules"][4];
            assert_eq!(grant["rule"], json!(Rule::Functions));
            assert_eq!(extended.publish(&a, grant)?, 1);
            let five = World::reopen(&a, &extended.wire())?;
            let at_five = five.wire();
            let out = study(&a, &w, &four, &five)?;
            assert_eq!(w.wire(), old["UPA"]);
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(five.wire(), at_five);
            write(Path::new("behave.json"), &out)
        }
        _ => Err("expected issue or replay".into()),
    }
}

fn var(i: usize) -> Expr {
    m(i, vec![])
}
fn data() -> Expr {
    family(C)
}
fn base() -> Vec<MetaDecl> {
    vec![md(vec![UT], s(0)), md(vec![], data()), md(vec![], data())]
}

fn composite() -> Expr {
    ue(UT, C, C)
}
fn context(a: &Authority, ms: &[MetaDecl]) -> Result<DependentContext, String> {
    typed(ms.to_vec(), C, UT).context(a)
}
fn raw(a: &Authority, ms: &[MetaDecl], e: Expr) -> Result<Term, String> {
    e.compile(a, ms, 0)
}
fn inspect(
    a: &Authority,
    left: &OpenJudgment,
    right: &OpenJudgment,
    same: bool,
) -> Result<Value, String> {
    let OpenJudgment::HasType { context, term, ty } = left else {
        unreachable!()
    };
    let OpenJudgment::HasType {
        context: c,
        term: t,
        ty: u,
    } = right
    else {
        unreachable!()
    };
    assert_eq!(context, c);
    assert_eq!(ty, u);
    observer(a, context, ty.clone(), term, t, same)
}
fn norm(
    a: &Authority,
    w: &upa::World,
    five: &World,
    ms: &[MetaDecl],
    e: Expr,
    ty: Expr,
) -> Result<OpenJudgment, String> {
    let q = typed(ms.to_vec(), e, ty);
    let j = w.use_term(&q.compile(a)?)?;
    assert_eq!(five.execute(a, &q)?["proof"]["normalized"], json!(j));
    Ok(j)
}

const NO_FN: &str = "unavailable public rules: [Functions]";

const UNVERIFIED: &str = "Unverified map: Unknown(KernelCouldNotCertify)";

fn ids(c: &DependentContext) -> Vec<Term> {
    (0..c.0.len() as u32).rev().map(v).collect()
}
fn function() -> Expr {
    p(UT, data())
}
fn q(x: Expr) -> Expr {
    m(3, vec![x])
}
fn tag(x: Expr) -> Expr {
    m(4, vec![x])
}
// P,v,w,Q:[A]𝒰₀,k:[A]U,z:U. A=P(⋆).
fn common() -> Vec<MetaDecl> {
    let mut ms = base();
    ms.extend([md(vec![data()], s(0)), md(vec![data()], UT), md(vec![], UT)]);
    ms
}
// g:U→A,i:U, each an object slot.
fn generic() -> Vec<MetaDecl> {
    let mut ms = common();
    ms.extend([md(vec![], function()), md(vec![], UT)]);
    ms
}
// R:[U,A]A.
fn opaque() -> Vec<MetaDecl> {
    let mut ms = common();
    ms.push(md(vec![UT, data()], data()));
    ms
}
fn delayed(x: Expr) -> Expr {
    l(UT, m(6, vec![local(0), x]))
}
fn constant(x: Expr) -> Expr {
    l(UT, x)
}
fn by_unit(x: Expr) -> Expr {
    l(UT, ue(data(), x, local(0)))
}
fn indices() -> [(&'static str, Expr); 4] {
    [
        ("point", C),
        ("discard", ap(l(UT, C), var(5))),
        ("composite", composite()),
        ("free", var(5)),
    ]
}
fn fill(a: &Authority, ms: &[MetaDecl], g: Expr, i: Expr) -> Result<Sub, String> {
    let dst = context(a, ms)?;
    let mut images = ids(&dst);
    images.truncate(common().len());
    images.extend([raw(a, ms, g)?, raw(a, ms, i)?]);
    map(a, &context(a, &generic())?, &dst, &images)
}
// Retain only the selected old implementation in a new target.
fn implement(a: &Authority, r: Expr) -> Result<Sub, String> {
    let dst = context(a, &common())?;
    let mut images = ids(&dst);
    images.push(raw(a, &common(), r)?);
    map(a, &context(a, &opaque())?, &dst, &images)
}
fn identity() -> Expr {
    l(UT, l(data(), local(0)))
}
fn elimination() -> Expr {
    l(UT, l(data(), ue(data(), local(0), local(1))))
}

// Factor a simultaneous map through an open argument, then supply
// the index. Verify the resulting square beneath a dependent family.
fn lift_square(
    a: &Authority,
    g: Expr,
    i: Expr,
    delayed_map: &Sub,
    constant_map: &Sub,
    direct: &Sub,
) -> Result<Value, String> {
    let mut open = opaque();
    open.push(md(vec![], UT));
    let mut left = fill(a, &open, g, var(7))?;
    let dst = context(a, &opaque())?;
    let mut images = ids(&dst);
    images.push(raw(a, &opaque(), i)?);
    let mut right = map(a, &context(a, &open)?, &dst, &images)?;
    let mut both = delayed_map.clone();
    let mut other = constant_map.clone();
    let mut id = implement(a, identity())?;
    let mut old = direct.clone();
    let mut ext = generic();
    let t = q(ap(var(6), var(7)));
    ext.push(md(vec![], t.clone())); // e:Q(g(i))
    ext.push(md(vec![t], s(0))); // B:[Q(g(i))]𝒰₀
    ext.push(md(vec![], m(9, vec![var(8)]))); // b:B(e)
    let ctx = context(a, &ext)?;
    assert_eq!(show(&compose(a, &left, &right)?), show(&both));
    assert_eq!(show(&compose(a, &both, &id)?), show(&old));
    let mut lifts = vec![];
    for ty in &ctx.0[generic().len()..] {
        left = lift(a, &left, ty)?;
        right = lift(a, &right, left.target_context().0.last().unwrap())?;
        both = lift(a, &both, ty)?;
        other = lift(a, &other, ty)?;
        old = lift(a, &old, ty)?;
        id = lift(a, &id, both.target_context().0.last().unwrap())?;
        assert_eq!(show(&compose(a, &left, &right)?), show(&both));
        assert_eq!(show(&compose(a, &both, &id)?), show(&old));
        let x = both.target_context();
        let y = other.target_context();
        let cross = |x: &DependentContext, y: &DependentContext| {
            map(a, x, y, &ids(x))
                .err()
                .expect("identity crossed different fibres")
        };
        let refusal = cross(x, y);
        assert_eq!(refusal, cross(y, x));
        assert_eq!(refusal, UNVERIFIED);
        lifts.push(json!({"depth":lifts.len()+1,"both":show(&both),"old":show(&old),
            "function":show(&left),"argument":show(&right),"identity_reader":show(&id),"identity_across":refusal}));
    }
    let b = a.check(&typed(ext, var(10), m(9, vec![var(8)])).compile(a)?)?;
    let direct_j = a.check(&apply(&both, &b))?;
    assert_eq!(a.check(&apply(&right, &apply(&left, &b)))?, direct_j);
    assert_eq!(a.check(&apply(&id, &direct_j))?, a.check(&apply(&old, &b))?);
    Ok(json!({"source":b,"mixed":direct_j,"lifts":lifts}))
}

fn calls(a: &Authority, w: &upa::World, four: &World, five: &World) -> Result<Value, String> {
    let ms = opaque();
    let old = common();
    let source = norm(a, w, five, &generic(), ap(var(6), var(7)), data())?;
    let source_type = norm(a, w, five, &generic(), q(ap(var(6), var(7))), s(0))?;
    let id = implement(a, identity())?;
    let el = implement(a, elimination())?;
    let mut rows = vec![];
    for j in [1, 2] {
        let x = var(j);
        let y = var(3 - j);
        let f = delayed(x.clone());
        let k = constant(x.clone());
        // This beta step may also be taken under the binder before use.
        let expanded = l(UT, ap(l(data(), local(0)), m(6, vec![local(0), x.clone()])));
        assert_eq!(
            norm(a, w, five, &ms, expanded.clone(), function())?,
            norm(a, w, five, &ms, f.clone(), function())?
        );
        assert_eq!(
            four.execute(a, &typed(ms.clone(), f.clone(), function()))
                .unwrap_err(),
            NO_FN
        );
        let function_level = inspect(
            a,
            &norm(a, w, five, &ms, f.clone(), function())?,
            &norm(a, w, five, &ms, k.clone(), function())?,
            false,
        )?;
        let wrong = implement(a, l(UT, l(data(), y.clone())))?;
        let mut arguments = vec![];
        for (name, i) in indices() {
            let first = fill(a, &ms, f.clone(), i.clone())?;
            assert_eq!(
                show(&first),
                show(&fill(a, &ms, expanded.clone(), i.clone())?)
            );
            let second = fill(a, &ms, k.clone(), i.clone())?;
            let direct = fill(a, &old, k.clone(), i.clone())?;
            let elim = fill(a, &old, by_unit(x.clone()), i.clone())?;
            let opposite = fill(a, &old, constant(y.clone()), i.clone())?;
            assert_ne!(show(&first), show(&second));
            assert_eq!(show(&compose(a, &first, &id)?), show(&direct));
            assert_eq!(show(&compose(a, &first, &el)?), show(&elim));
            assert_eq!(show(&compose(a, &first, &wrong)?), show(&opposite));
            let lhs = norm(a, w, five, &ms, ap(f.clone(), i.clone()), data())?;
            assert_eq!(
                lhs,
                norm(a, w, five, &ms, ap(expanded.clone(), i.clone()), data())?
            );
            let rhs = norm(a, w, five, &ms, ap(k.clone(), i.clone()), data())?;
            let bare = typed(ms.clone(), m(6, vec![i.clone(), x.clone()]), data());
            assert_eq!(lhs, w.use_term(&bare.compile(a)?)?);
            if name != "discard" {
                assert_eq!(four.execute(a, &bare)?["proof"]["normalized"], json!(lhs));
            } else {
                assert_eq!(four.execute(a, &bare).unwrap_err(), NO_FN);
            }
            let lty = norm(a, w, five, &ms, q(ap(f.clone(), i.clone())), s(0))?;
            let rty = norm(a, w, five, &ms, q(x.clone()), s(0))?;
            requested(a, w, &source, &first, &lhs)?;
            requested(a, w, &source, &second, &rhs)?;
            requested(a, w, &source_type, &first, &lty)?;
            requested(a, w, &source_type, &second, &rty)?;
            let stock = inspect(a, &lhs, &rhs, false)?;
            let fibres = inspect(a, &lty, &rty, false)?;
            let answer = norm(a, w, five, &old, x.clone(), data())?;
            let chosen = w.use_term(&apply(&id, &lhs))?;
            let other = w.use_term(&apply(&wrong, &lhs))?;
            let transported = w.use_term(&apply(&el, &lhs))?;
            requested(a, w, &source, &direct, &answer)?;
            requested(a, w, &source, &elim, &transported)?;
            let identity_case = inspect(a, &chosen, &answer, true)?;
            let opposite_case = inspect(a, &other, &answer, false)?;
            let elim_case = inspect(a, &transported, &answer, false)?;
            let square = lift_square(a, f.clone(), i.clone(), &first, &second, &direct)?;
            arguments.push(
                json!({"index":name,"delayed":show(&first),"constant":show(&second),
                "stock":stock,"fibres":fibres,"identity":identity_case,"opposite":opposite_case,
                "eliminator":elim_case,"dependent":square}),
            );
        }
        // Beta discard and literal point normalize to the same assignment.
        assert_eq!(arguments[0]["delayed"], arguments[1]["delayed"]);
        assert_ne!(arguments[0]["delayed"], arguments[2]["delayed"]);
        rows.push(json!({"letter":j,"functions":function_level,"arguments":arguments}));
    }
    Ok(
        json!({"generic":source,"family":source_type,"identity":show(&id),"elimination":show(&el),"rows":rows}),
    )
}

// A registered edge may be instantiated at its own source evidence.
// Reconstruct the assignment and check its two endpoint types.
fn link(
    a: &Authority,
    four: &World,
    five: &World,
    ms: &[MetaDecl],
    rule: (Expr, Expr, Expr),
    body: Expr,
    left: Expr,
    right: Expr,
) -> Result<Value, String> {
    let (lhs, rhs, ty) = rule;

    let eqn = equation(ms.to_vec(), lhs, rhs, ty.clone());
    let certified = five.transport(a, &eqn, &eqn.transport()?)?;
    assert_eq!(four.transport(a, &eqn, &eqn.transport()?)?, certified);
    let (instance, _) = unit_instance(a, &five.unit(), &eqn)?;
    let proof = instance.transport(a, &instance.transport_goal())?;
    assert_eq!(proof, certified["proof"]["upa_transport"]);
    assert_eq!(certified["stock_kernel_accepts"], false);
    let ec: DependentContext = decode(&proof["evidence_context"])?;
    let pred = raw(a, ms, l(ty, q(body)))?;
    let mut ext = ms.to_vec();
    ext.push(md(vec![], q(left.clone())));
    let dest = context(a, &ext)?;
    let sigma = map(
        a,
        &ec,
        &dest,
        &[v(6), v(5), v(4), v(3), v(2), v(1), shift(&pred, 1, 0), v(0)],
    )?;
    let src = subst(&sigma, &decode(&proof["source_type"])?);
    let dst = subst(&sigma, &decode(&proof["target_type"])?);
    let evidence = subst(&sigma, &decode(&proof["evidence"])?);
    assert_eq!(evidence, v(0));
    let source = raw(a, &ext, q(left.clone()))?;
    let target = raw(a, &ext, q(right.clone()))?;
    a.check(&eq(&dest, src.clone(), source, u(0)))?;
    a.check(&eq(&dest, dst.clone(), target, u(0)))?;
    let accepted = a.check(&upa::typed(&dest, evidence.clone(), src))?;
    assert_eq!(
        a.check(&upa::typed(&dest, evidence, dst)).unwrap_err(),
        "TypeMismatch"
    );
    Ok(json!({"rule":eqn,"from":left,"to":right,"map":show(&sigma),
              "checked_source":accepted,"stock_target":"TypeMismatch"}))
}

fn registered_calls(a: &Authority, four: &World, five: &World) -> Result<Value, String> {
    let ms = common();
    let mut rows = vec![];
    for j in [1, 2] {
        let h = |i| ue(data(), var(j), i);
        let into_point = link(
            a,
            four,
            five,
            &ms,
            (composite(), C, UT),
            h(local(0)),
            h(composite()),
            h(C),
        )?;
        let at_point = link(
            a,
            four,
            five,
            &ms,
            (h(C), var(j), data()),
            local(0),
            h(C),
            var(j),
        )?;
        assert_eq!(into_point["to"], at_point["from"]);
        let mut refused = vec![];
        for i in [composite(), var(5)] {
            let ask = equation(ms.clone(), h(i), var(j), data());
            let failure = four.execute(a, &ask).unwrap_err();
            assert_eq!(failure, "Unit beta scrutinee is not the constructor");
            assert_eq!(five.execute(a, &ask).unwrap_err(), failure);
            refused.push(json!({"request":ask,"error":failure}));
        }
        rows.push(
            json!({"letter":j,"into_point":into_point,"at_point":at_point,"refused":refused}),
        );
    }
    Ok(json!(rows))
}
// Test the two function terms themselves. In addition to R at A, the
// enclosing test needs a separate reader at U and a free function tag.
fn tag_type() -> Expr {
    p(function(), UT)
}
fn test(t: Expr, u: Expr) -> Expr {
    let i = ap(local(0), t);
    let j = ap(local(0), u);
    let d = ap(ue(p(UT, UT), l(UT, C), j), C);
    let packet = ue(UT, C, d);
    l(tag_type(), m(7, vec![i, packet]))
}
fn probes(a: &Authority, w: &upa::World, five: &World) -> Result<Value, String> {
    let mut ms = opaque();
    ms.extend([md(vec![UT, UT], UT), md(vec![], tag_type())]);
    let ctx = context(a, &ms)?;
    let replace = |slot: usize, value: Expr| -> Result<Sub, String> {
        let mut images = ids(&ctx);
        images[slot] = raw(a, &ms, value)?;
        map(a, &ctx, &ctx, &images)
    };
    let inner = replace(6, identity())?;
    let outer = replace(7, l(UT, l(UT, C)))?;
    let mut cases = vec![
        ("bound", None),
        ("fresh", Some(var(8))),
        ("constant", Some(l(function(), C))),
    ];
    cases.extend(indices().map(|(label, i)| (label, Some(l(function(), tag(ap(local(0), i)))))));
    let mut rows = vec![];
    for j in [1, 2] {
        let t = delayed(var(j));
        let u = constant(var(j));
        let mut replies = vec![];
        for (name, f) in &cases {
            let at = |probe: Expr| match f {
                Some(tag) => norm(a, w, five, &ms, ap(probe, tag.clone()), UT),
                None => norm(a, w, five, &ms, probe, p(tag_type(), UT)),
            };
            let tt = at(test(t.clone(), t.clone()))?;
            let tu = at(test(t.clone(), u.clone()))?;
            let uu = at(test(u.clone(), u.clone()))?;
            let yes = at(l(tag_type(), C))?;
            // A free tag specialized after checking agrees with application.
            if let Some(f) = f {
                let sub = replace(8, f.clone())?;
                let free = norm(a, w, five, &ms, ap(test(t.clone(), u.clone()), var(8)), UT)?;
                requested(a, w, &free, &sub, &tu)?;
            }
            let lost = *name == "constant";
            let right = inspect(a, &tt, &tu, lost)?;
            let left = inspect(a, &tu, &uu, lost)?;
            let both = inspect(a, &tt, &uu, lost)?;
            let mut to_yes = vec![];
            for reply in [&tt, &tu, &uu] {
                to_yes.push(inspect(a, reply, &yes, false)?);
                requested(a, w, reply, &inner, &uu)?;
                requested(a, w, reply, &outer, &yes)?;
            }
            replies.push(json!({"tag":name,"first":left,"second":right,
                "both":both,"to_yes":to_yes}));
        }
        rows.push(json!({"letter":j,"replies":replies}));
    }
    Ok(json!({"rows":rows,"inner_identity":show(&inner),"outer_constant":show(&outer)}))
}

fn study(a: &Authority, w: &upa::World, four: &World, five: &World) -> Result<Value, String> {
    let calls = calls(a, w, four, five)?;
    let registered = registered_calls(a, four, five)?;
    let tests = probes(a, w, five)?;
    Ok(json!({"calls":calls,"registered":registered,"tests":tests}))
}
