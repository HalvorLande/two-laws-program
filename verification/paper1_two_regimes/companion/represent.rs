//! Mixed clients of a proposed reader. The archived checker treats R
//! as a contextual declaration. No reduction is added here.
use super::*;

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
            let sums = &modules["modules"][5];
            assert_eq!(sums["rule"], json!(Rule::Sums));
            assert_eq!(extended.publish(&a, sums)?, 1);
            let six = World::reopen(&a, &extended.wire())?;
            let out = study(&a, &w, &four, &five, &six)?;
            assert_eq!(w.wire(), old["UPA"]);
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(six.wire(), extended.wire());
            assert_eq!(five.wire(), at_five);
            write(Path::new("represent.json"), &out)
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
fn op_type() -> Expr {
    p(data(), UT)
}
fn method() -> Expr {
    l(data(), C)
}
fn op(i: Expr) -> Expr {
    ue(op_type(), method(), i)
}
fn read(i: Expr, y: Expr) -> Expr {
    ap(op(i), y)
}
fn outer(x: Expr, r: Expr) -> Expr {
    ue(data(), x, r)
}
fn choose(i: Expr, x: Expr, y: Expr) -> Expr {
    outer(x, read(i, y))
}
fn context(a: &Authority, ms: &[MetaDecl]) -> Result<DependentContext, String> {
    typed(ms.to_vec(), C, UT).context(a)
}
fn raw(a: &Authority, ms: &[MetaDecl], e: Expr) -> Result<Term, String> {
    e.compile(a, ms, 0)
}

// Shared P, v, w followed by Q : [A] U0, d : [a : A] Q(a) and h : [A,A] A.
fn q(x: Expr) -> Expr {
    m(3, vec![x])
}
fn d(x: Expr) -> Expr {
    m(4, vec![x])
}
fn h(x: Expr, y: Expr) -> Expr {
    m(5, vec![x, y])
}
fn shared() -> Vec<MetaDecl> {
    let mut ms = base();
    ms.extend([
        md(vec![data()], s(0)),
        md(vec![data()], q(local(0))),
        md(vec![data(), data()], data()),
    ]);
    ms
}
fn generic() -> Vec<MetaDecl> {
    let mut ms = shared();
    ms.push(md(vec![], data())); // X
    ms
}
fn old() -> Vec<MetaDecl> {
    let mut ms = shared();
    ms.push(md(vec![], UT)); // z
    ms
}
fn mixed() -> Vec<MetaDecl> {
    let mut ms = old();
    ms.push(md(vec![UT, data()], data())); // R
    ms
}
fn reader(i: Expr, x: Expr, y: Expr) -> Expr {
    m(7, vec![i.clone(), choose(i, x, y)])
}

fn pair(ty: Expr, x: Expr, y: Expr) -> Expr {
    Expr::Pair {
        sigma: Box::new(ty),
        first: Box::new(x),
        second: Box::new(y),
    }
}
fn fst(t: Expr) -> Expr {
    Expr::First { pair: Box::new(t) }
}
fn snd(t: Expr) -> Expr {
    Expr::Second { pair: Box::new(t) }
}
fn dependent(x: Expr) -> Expr {
    pair(sig(data(), q(local(0))), x.clone(), d(x))
}
fn ids(c: &DependentContext) -> Vec<Term> {
    (0..c.0.len() as u32).rev().map(v).collect()
}

// Check the image of X and every dependency in the telescope, in order.
fn fill(a: &Authority, dst: &[MetaDecl], x: Expr) -> Result<Sub, String> {
    let target = context(a, dst)?;
    let mut images = ids(&target);
    images.truncate(shared().len());
    images.push(raw(a, dst, x)?);
    map(a, &context(a, &generic())?, &target, &images)
}

// A constant assignment is a positive control for exactly one first letter.
fn specialize(a: &Authority, j: usize) -> Result<Sub, String> {
    let target = context(a, &old())?;
    let mut images = ids(&target);
    images.push(raw(a, &old(), l(UT, l(data(), var(j))))?);
    map(a, &context(a, &mixed())?, &target, &images)
}

struct Use {
    name: &'static str,
    body: Expr,
    ty: Expr,
    keeps: bool,
    dependent: bool,
    sums: bool,
}

fn clients(x: Expr) -> Vec<Use> {
    vec![
        Use {
            name: "beta_duplicate",
            body: ap(l(data(), h(local(0), local(0))), x.clone()),
            ty: data(),
            keeps: true,
            dependent: false,
            sums: false,
        },
        Use {
            name: "beta_discard",
            body: ap(l(data(), var(2)), x.clone()),
            ty: data(),
            keeps: false,
            dependent: false,
            sums: false,
        },
        Use {
            name: "first_dependent",
            body: fst(dependent(x.clone())),
            ty: data(),
            keeps: true,
            dependent: false,
            sums: true,
        },
        Use {
            name: "second_dependent",
            body: snd(dependent(x.clone())),
            ty: q(x.clone()),
            keeps: true,
            dependent: true,
            sums: true,
        },
        Use {
            name: "second_discard",
            body: snd(pair(sig(data(), data()), x.clone(), var(2))),
            ty: data(),
            keeps: false,
            dependent: false,
            sums: true,
        },
        Use {
            name: "binder_body",
            body: l(data(), d(h(local(0), x.clone()))),
            ty: p(data(), q(h(local(0), x.clone()))),
            keeps: true,
            dependent: true,
            sums: false,
        },
        Use {
            name: "binder_domain",
            body: l(q(x.clone()), var(2)),
            ty: p(q(x.clone()), data()),
            keeps: true,
            dependent: true,
            sums: false,
        },
        Use {
            name: "pair_under_binder",
            body: l(data(), snd(dependent(h(local(0), x.clone())))),
            ty: p(data(), q(h(local(0), x))),
            keeps: true,
            dependent: true,
            sums: true,
        },
    ]
}

fn checked(
    a: &Authority,
    w: &upa::World,
    five: &World,
    six: &World,
    ms: &[MetaDecl],
    c: &Use,
) -> Result<OpenJudgment, String> {
    let schema = typed(ms.to_vec(), c.body.clone(), c.ty.clone());
    let j = w.use_term(&schema.compile(a)?)?;
    let six_result = six.execute(a, &schema)?;
    assert_eq!(six_result["proof"]["normalized"], json!(j));
    if c.sums {
        assert_eq!(
            five.execute(a, &schema).unwrap_err(),
            "unavailable public rules: [Sums]"
        );
    } else {
        assert_eq!(five.execute(a, &schema)?, six_result);
    }
    Ok(j)
}

// Observe both outputs at a fresh predicate. If their result types differ,
// first compare types and try to check the evidence in the opposite fibre.
fn compare(
    a: &Authority,
    ctx: &DependentContext,
    actual: &OpenJudgment,
    expected: &OpenJudgment,
    same: bool,
    same_type: bool,
) -> Result<Value, String> {
    let (t, ty) = parts(actual);
    let (u, uy) = parts(expected);
    let types = observer(a, ctx, upa::u(0), ty, uy, same_type)?;
    let terms = if same_type {
        observer(a, ctx, ty.clone(), t, u, same)?
    } else {
        assert!(!same);
        for (value, other) in [(t, uy), (u, ty)] {
            assert_eq!(
                a.check(&upa::typed(ctx, value.clone(), other.clone()))
                    .unwrap_err(),
                "TypeMismatch"
            );
        }
        json!({"cross_type":"TypeMismatch"})
    };
    assert_eq!(actual == expected, same);
    Ok(json!({"same":same,"types":types,"terms":terms}))
}

// At the first new binder cut e : Q(X) back to d(X). Applying a
// substitution before or after this cut must give the same typed map.
fn cut(a: &Authority, ctx: &DependentContext, e: Term, ty: Term) -> Result<Sub, String> {
    let mut ext = ctx.clone();
    ext.0.push(ty);
    let mut images = ids(ctx);
    images.push(e);
    map(a, &ext, ctx, &images)
}
fn cut_square(a: &Authority, f: &Sub) -> Result<Value, String> {
    let evidence = raw(a, &generic(), d(var(6)))?;
    let ty = raw(a, &generic(), q(var(6)))?;
    let expanded = lift(a, f, &ty)?;
    let left = cut(a, f.source_context(), evidence.clone(), ty)?;
    let right = cut(
        a,
        f.target_context(),
        subst(f, &evidence),
        expanded.target_context().0.last().unwrap().clone(),
    )?;
    let first = compose(a, &left, f)?;
    let second = compose(a, &expanded, &right)?;
    assert_eq!(show(&first), show(&second));
    Ok(
        json!({"cut":show(&left),"lift":show(&expanded),"specialized_cut":show(&right),"both":show(&first)}),
    )
}

// The three extra declarations e:Q(X), B:[Q(X)] U0 and b:B(e)
// remain dependent on the original slot. Lift all four sides of
// the commuting square before comparing each pair of composites.
fn telescope(
    a: &Authority,
    f: &Sub,
    selected: &Sub,
    chosen: &Sub,
    direct: &Sub,
) -> Result<Value, String> {
    let mut ext = generic();
    ext.push(md(vec![], q(var(6))));
    ext.push(md(vec![q(var(6))], s(0)));
    ext.push(md(vec![], m(8, vec![var(7)])));
    let ctx = context(a, &ext)?;
    let mut f = f.clone();
    let mut selected = selected.clone();
    let mut chosen = chosen.clone();
    let mut direct = direct.clone();
    let mut steps = Vec::new();
    for ty in &ctx.0[generic().len()..] {
        f = lift(a, &f, ty)?;
        selected = lift(a, &selected, ty)?;
        chosen = lift(a, &chosen, f.target_context().0.last().unwrap())?;
        direct = lift(a, &direct, ty)?;
        let composite = compose(a, &f, &chosen)?;
        assert_eq!(show(&composite), show(&direct));
        // Reusing each image verbatim in the other dependent telescope fails.
        let src = f.target_context();
        let dst = selected.target_context();
        let cross = |src: &DependentContext, dst: &DependentContext| {
            map(a, src, dst, &ids(src))
                .err()
                .expect("identity crosses fibres")
        };
        let refusal = cross(src, dst);
        assert_eq!(refusal, cross(dst, src));
        assert_eq!(refusal, "Unverified map: Unknown(KernelCouldNotCertify)");
        steps.push(
            json!({"depth":steps.len()+1,"reader":show(&f),"selected":show(&selected),
             "specialize":show(&chosen),"both":show(&composite),"identity_across":refusal}),
        );
    }
    let j = a.check(&typed(ext, var(9), m(8, vec![var(7)])).compile(a)?)?;
    let mixed_j = a.check(&apply(&f, &j))?;
    let direct_j = a.check(&apply(&direct, &j))?;
    assert_eq!(a.check(&apply(&chosen, &mixed_j))?, direct_j);
    Ok(json!({"lifts":steps,"source":j,"mixed":mixed_j,"old":direct_j}))
}

fn study(
    a: &Authority,
    w: &upa::World,
    four: &World,
    five: &World,
    six: &World,
) -> Result<Value, String> {
    let ms = mixed();
    let ctx = context(a, &ms)?;
    let mut cases = Vec::new();
    for j in [1, 2] {
        let chosen = specialize(a, j)?;
        let other = specialize(a, 3 - j)?;
        let selected = fill(a, &ms, var(j))?;
        let direct = fill(a, &old(), var(j))?;
        let wrong = fill(a, &old(), var(3 - j))?;
        let beta = fill(a, &ms, ap(l(data(), local(0)), var(j)))?;
        let pair = fill(a, &ms, fst(dependent(var(j))))?;
        assert_eq!(show(&selected), show(&beta));
        assert_eq!(show(&selected), show(&pair));
        assert_eq!(show(&direct), show(&compose(a, &selected, &chosen)?));
        for (name, i) in [("free", var(6)), ("composite", composite()), ("point", C)] {
            let t = reader(i.clone(), var(j), var(3 - j));
            let request = typed(ms.clone(), t.clone(), data());
            assert_eq!(
                four.execute(a, &request).unwrap_err(),
                "unavailable public rules: [Functions]"
            );
            five.execute(a, &request)?;
            let f = fill(a, &ms, t.clone())?;
            let expanded = fill(
                a,
                &ms,
                reader(i, ap(l(data(), local(0)), var(j)), var(3 - j)),
            )?;
            assert_eq!(show(&f), show(&expanded));
            assert_ne!(show(&f), show(&selected));
            assert_eq!(show(&compose(a, &f, &chosen)?), show(&direct));
            assert_eq!(show(&compose(a, &f, &other)?), show(&wrong));
            let mut checks = Vec::new();
            for ((src, actual), rep) in clients(var(6))
                .iter()
                .zip(clients(t.clone()))
                .zip(clients(var(j)))
            {
                let source = typed(generic(), src.body.clone(), src.ty.clone()).compile(a)?;
                let normalized = checked(a, w, five, six, &generic(), src)?;
                let open = checked(a, w, five, six, &ms, &actual)?;
                let old_answer = checked(a, w, five, six, &ms, &rep)?;
                for (s, k) in [(&f, &open), (&selected, &old_answer)] {
                    requested(a, w, &source, s, k)?;
                    requested(a, w, &normalized, s, k)?;
                }
                let stock = compare(a, &ctx, &open, &old_answer, !src.keeps, !src.dependent)?;
                let target = w.use_term(&apply(&direct, &source))?;
                requested(a, w, &open, &chosen, &target)?;
                requested(a, w, &old_answer, &chosen, &target)?;
                let missed = w.use_term(&apply(&other, &open))?;
                let negative = compare(
                    a,
                    direct.target_context(),
                    &missed,
                    &target,
                    !src.keeps,
                    !src.dependent,
                )?;
                checks.push(
                    json!({"name":src.name,"sums":src.sums,"source":source,"mixed":open,
                    "selected":old_answer,"stock":stock,"specialized":target,"opposite":negative}),
                );
            }
            cases.push(json!({"index":name,"first":j,"reader":show(&f),"selected":show(&selected),
                "chosen":show(&chosen),"other":show(&other),"direct":show(&direct),
                "clients":checks,"cut":cut_square(a,&f)?,"dependent":telescope(a,&f,&selected,&chosen,&direct)?}));
        }
    }
    println!(
        "Checked 48 mixed uses, 6 dependent cuts and 18 dependent lifts with stock and opposite-letter controls."
    );
    Ok(json!({"cases":cases}))
}
