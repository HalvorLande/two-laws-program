//! Function-valued Unit elimination. Keep stock normalization, the public
//! grant check, and the exact registered transport obligations separate.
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
            let sums = &modules["modules"][5];
            assert_eq!(sums["rule"], json!(Rule::Sums));
            assert_eq!(extended.publish(&a, sums)?, 1);
            let six = World::reopen(&a, &extended.wire())?;
            let out = study(&a, &w, &four, &five, &six)?;
            assert_eq!(w.wire(), old["UPA"]);
            assert_eq!(four.wire(), old["CRP"]);
            assert_eq!(six.wire(), extended.wire());
            assert_eq!(five.wire(), at_five);
            write(Path::new("fun-index.json"), &out)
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
fn pair_template(i: Expr) -> Expr {
    l(data(), l(data(), choose(i, local(1), local(0))))
}

// Necessary shape tests on the stock normal form. A compiler-produced
// occurrence of a contextual variable already has its declared arguments.
// Additional ordinary applications are allowed. Only the tested programs
// are claimed to have public representatives, and those are recompiled.
fn shape(ms: &[MetaDecl], t: &Term) -> Value {
    use Term::*;
    fn go(ms: &[MetaDecl], t: &Term, depth: u32, args: usize, counts: &mut [usize; 3]) {
        match t {
            Var { index } if *index >= depth => {
                let k = (*index - depth) as usize;
                let arity = ms.iter().rev().nth(k).unwrap().parameters.len();
                counts[0] += usize::from(args < arity);
            }
            Apply { function, argument } => {
                go(ms, function, depth, args + 1, counts);
                go(ms, argument, depth, 0, counts);
            }
            Lambda {
                parameter_type: parameter,
                body,
            }
            | Pi { parameter, body }
            | Sigma { parameter, body } => {
                counts[1] += usize::from(matches!(t, Pi { .. }));
                counts[2] += usize::from(matches!(t, Sigma { .. }));
                go(ms, parameter, depth, 0, counts);
                go(ms, body, depth + 1, 0, counts);
            }
            Pair {
                sigma_type,
                first,
                second,
            } => {
                counts[2] += 1;
                for x in [sigma_type, first, second] {
                    go(ms, x, depth, 0, counts)
                }
            }
            First { pair } | Second { pair } => {
                counts[2] += 1;
                go(ms, pair, depth, 0, counts)
            }
            Sort { .. } | Unit | UnitType | Var { .. } | Global { .. } => {}
        }
    }
    let mut c = [0; 3];
    go(ms, t, 0, 0, &mut c);
    json!({"short_heads":c[0],"pi":c[1],"sum_nodes":c[2]})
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
    a.check(&eq(context, ty.clone(), u.clone(), upa::u(0)))?;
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
const NO_ARITY: &str = "wrong contextual metavariable arity";
const NOT_PT: &str = "Unit beta scrutinee is not the constructor";

fn index_case(
    a: &Authority,
    w: &upa::World,
    four: &World,
    five: &World,
    ms: &[MetaDecl],
    i: Expr,
) -> Result<Value, String> {
    let ms = ms.to_vec();
    let mut shapes = vec![];
    for (e, t) in [
        (op(i.clone()), op_type()),
        (read(i.clone(), var(2)), UT),
        (choose(i.clone(), var(1), var(2)), data()),
    ] {
        let q = typed(ms.clone(), e, t);
        assert_eq!(four.execute(a, &q).unwrap_err(), NO_FN);
        let j = q.compile(a)?;
        let k = w.use_term(&j)?;
        assert_eq!(k, j);
        assert_eq!(five.execute(a, &q)?["proof"]["normalized"], json!(j));
        let form = shape(&ms, parts(&k).0);
        assert_eq!(form, json!({"short_heads":0,"pi":1,"sum_nodes":0}));
        shapes.push(json!({"schema":q,"four":NO_FN,"stock_and_five":k,"shape":form}));
    }
    let op_eq = equation(ms.clone(), op(i.clone()), method(), op_type());
    let status = if i == C {
        let q = five.execute(a, &op_eq)?;
        assert_eq!(q["stock_kernel_accepts"], false);
        q
    } else {
        assert_eq!(five.execute(a, &op_eq).unwrap_err(), NOT_PT);
        json!(NOT_PT)
    };
    // A free index and a composite are good terms, neither is the
    // literal constructor required at the head of a registered step.
    let call = read(i.clone(), var(2));
    let claimed = equation(ms.clone(), call.clone(), C, UT);
    let err = five.execute(a, &claimed).unwrap_err();
    assert_eq!(err, "outside registered Unit equation profile");
    let cq = equation(ms.clone(), outer(var(1), call), var(1), data());
    assert_eq!(five.execute(a, &cq).unwrap_err(), NOT_PT);
    let n = |e, t| norm(a, w, five, &ms, e, t);
    let d = |b| n(read(i.clone(), var(b)), UT);
    let select = |x, y| n(choose(i.clone(), var(x), var(y)), data());
    let du = inspect(a, &d(2)?, &n(C, UT)?, false)?;
    let dy = inspect(a, &d(2)?, &d(1)?, false)?;
    let cx = inspect(a, &select(1, 2)?, &select(2, 2)?, false)?;
    let cy = inspect(a, &select(1, 2)?, &select(1, 1)?, false)?;
    let first = inspect(a, &select(1, 2)?, &n(var(1), data())?, false)?;
    let eq = inspect(a, &n(ap(method(), var(2)), UT)?, &n(C, UT)?, true)?;
    let beta = typed(ms.clone(), ap(method(), var(2)), UT);
    assert_eq!(four.execute(a, &beta).unwrap_err(), NO_FN);
    assert_eq!(
        four.execute(a, &typed(ms.clone(), C, UT))?["proof"]["normalized"],
        json!(n(C, UT)?)
    );
    Ok(
        json!({"programs":shapes,"head":status,"direct_readout":err,"direct_selector":NOT_PT,
        "readout_vs_point":du,"change_y_readout":dy,"change_x":cx,"change_y":cy,
        "selector_vs_first":first,"after_replacing_head":eq}),
    )
}

// The common selector parameter has contextual arity two before the
// substitution. The free compiler parameter j is appended afterwards.
fn assign(a: &Authority, ms: &[MetaDecl], i: Expr) -> Result<(Vec<MetaDecl>, Sub), String> {
    let mut old = base();
    old.push(md(vec![data(), data()], data()));
    let h = (ms.len() - 3) as u32;
    let image = raw(a, ms, pair_template(i))?;
    let f = map(
        a,
        &context(a, &old)?,
        &context(a, ms)?,
        &[v(h + 2), v(h + 1), v(h), image],
    )?;
    Ok((old, f))
}

fn arity(
    a: &Authority,
    w: &upa::World,
    four: &World,
    five: &World,
    ms: &[MetaDecl],
    i: Expr,
    f: &Sub,
    old: &[MetaDecl],
    partial: bool,
) -> Result<Value, String> {
    let args = if partial { vec![var(1)] } else { vec![] };
    let short = m(3, args);
    let ty = if partial {
        p(data(), data())
    } else {
        p(data(), p(data(), data()))
    };
    let eta = if partial {
        l(data(), m(3, vec![var(1), local(0)]))
    } else {
        l(data(), l(data(), m(3, vec![local(1), local(0)])))
    };
    let explicit = if partial {
        l(data(), choose(i.clone(), var(1), local(0)))
    } else {
        pair_template(i)
    };
    let mut records = vec![];
    for enclosed in [false, true] {
        let mut src = old.to_vec();
        let mut dst = ms.to_vec();
        let sub = if enclosed {
            src.push(md(vec![], UT));
            dst.push(md(vec![], UT));
            lift(a, f, &U)?
        } else {
            f.clone()
        };
        let wrap = |e: Expr, j: usize| {
            if !enclosed {
                return e;
            }
            let h = ue(ty.clone(), e, var(j));
            if partial {
                ap(h, var(2))
            } else {
                ap(ap(h, var(1)), var(2))
            }
        };
        let target = if enclosed { data() } else { ty.clone() };
        let bad = typed(src.clone(), wrap(short.clone(), old.len()), target.clone());
        assert_eq!(five.execute(a, &bad).unwrap_err(), NO_ARITY);
        let obj = bad.reify_family(3)?;
        assert_eq!(bad.context(a)?, obj.context(a)?);
        assert_eq!(four.execute(a, &obj).unwrap_err(), NO_FN);
        let left = norm(a, w, five, &obj.metas, obj.left.clone(), target.clone())?;
        let right = norm(
            a,
            w,
            five,
            &src,
            wrap(eta.clone(), old.len()),
            target.clone(),
        )?;
        let old_shape = shape(&src, parts(&left).0);
        let new_shape = shape(&obj.metas, parts(&left).0);
        assert_eq!(old_shape["short_heads"], 1);
        assert_eq!(new_shape["short_heads"], 0);
        assert_eq!(shape(&src, parts(&right).0)["short_heads"], 0);
        let before = inspect(a, &left, &right, false)?;
        let x = w.use_term(&apply(&sub, &left))?;
        let y = w.use_term(&apply(&sub, &right))?;
        let e = wrap(explicit.clone(), ms.len());
        let answer = norm(a, w, five, &dst, e.clone(), target.clone())?;
        assert_eq!(x, answer);
        assert_eq!(y, answer);
        assert_eq!(shape(&dst, parts(&x).0)["short_heads"], 0);
        let after = inspect(a, &x, &y, true)?;
        records.push(
            json!({"enclosed":enclosed,"contextual":bad,"error":NO_ARITY,"reified":obj,
            "old_shape":old_shape,"reified_shape":new_shape,"before":before,"after":after,
            "public_after":typed(dst,e,target)}),
        );
    }
    Ok(json!({"partial":partial,"observations":records}))
}

fn hidden(j: Expr) -> Expr {
    let ty = sig(data(), data());
    let pair = Expr::Pair {
        sigma: Box::new(ty.clone()),
        first: Box::new(var(1)),
        second: Box::new(var(2)),
    };
    Expr::First {
        pair: Box::new(ue(ty, pair, j)),
    }
}
fn wrap(s: impl Fn(Expr, Expr) -> Expr, e: Expr) -> Expr {
    s(var(1), s(e, var(2)))
}

// A second free j prevents even a constructor choice for the selector
// from making the independent Sigma control a constructor expression.
fn nested(
    a: &Authority,
    w: &upa::World,
    five: &World,
    six: &World,
    ms: &[MetaDecl],
    i: Expr,
    f: &Sub,
    old: &[MetaDecl],
) -> Result<Value, String> {
    let mut src = old.to_vec();
    src.push(md(vec![], UT));
    let mut dst = ms.to_vec();
    dst.push(md(vec![], UT));
    let sub = lift(a, f, &U)?;
    let h = (ms.len() - 3) as u32;
    let proj = raw(a, ms, l(data(), l(data(), local(1))))?;
    let ctrl = map(
        a,
        f.source_context(),
        f.target_context(),
        &[v(h + 2), v(h + 1), v(h), proj],
    )?;
    let drop = lift(a, &ctrl, &U)?;
    let mut results = vec![];
    let mut normalized = vec![];
    for bad in [false, true] {
        let leaf = |j| if bad { hidden(var(j)) } else { var(1) };
        let old_body = wrap(|x, y| m(3, vec![x, y]), leaf(old.len()));
        let new_body = wrap(|x, y| choose(i.clone(), x, y), leaf(ms.len()));
        let mut checks = vec![];
        let mut terms = vec![];
        for (ctx, e) in [(&src, old_body), (&dst, new_body)] {
            let q = typed(ctx.clone(), e, data());
            let stock = w.use_term(&q.compile(a)?)?;
            let six_proof = six.execute(a, &q)?;
            assert_eq!(six_proof["proof"]["normalized"], json!(stock));
            let grant = if bad {
                let refusal = five.execute(a, &q).unwrap_err();
                assert_eq!(refusal, "unavailable public rules: [Sums]");
                json!(refusal)
            } else {
                assert_eq!(five.execute(a, &q)?, six_proof);
                json!("checked")
            };
            let profile = shape(ctx, parts(&stock).0);
            assert_eq!(profile["sum_nodes"].as_u64().unwrap() > 0, bad);
            checks.push(json!({"schema":q,"five":grant,"stock_and_six":stock,"shape":profile}));
            terms.push(stock);
        }
        assert_eq!(w.use_term(&apply(&sub, &terms[0]))?, terms[1]);
        let erasure = w.use_term(&apply(&drop, &terms[0]))?;
        assert_eq!(erasure, norm(a, w, five, &dst, var(1), data())?);
        normalized.push(terms[1].clone());
        results.push(json!({"hidden":bad,"checks":checks,"projection":erasure}));
    }
    let distinct = inspect(a, &normalized[0], &normalized[1], false)?;
    Ok(json!({"rows":results,"comparison":distinct,"projection_map":show(&ctrl)}))
}

// Each predicate is checked by a typed map from the actual evidence
// telescope. Adjacent obligations line up at stock-convertible types.
// Each has its own q. No public cut of the preceding conclusion is assumed.
fn chain(a: &Authority, w: &upa::World, four: &World, five: &World) -> Result<Value, String> {
    let mut ms = base();
    ms.push(md(vec![data()], s(0))); // Q
    let ctx = context(a, &ms)?;
    let q = |b| m(3, vec![b]);
    let x = var(1);
    let y = var(2);
    let first = choose(composite(), x.clone(), y.clone());
    let stages = [
        first.clone(),
        choose(C, x.clone(), y.clone()),
        outer(x.clone(), C),
        x.clone(),
    ];
    let links = [
        (
            composite(),
            C,
            UT,
            q(choose(local(0), x.clone(), y.clone())),
        ),
        (
            op(C),
            method(),
            op_type(),
            q(outer(x.clone(), ap(local(0), y.clone()))),
        ),
        (outer(x.clone(), C), x.clone(), data(), q(local(0))),
    ];
    let mut result = vec![];
    for (k, (left, right, ty, body)) in links.into_iter().enumerate() {
        let base = equation(ms.clone(), left, right, ty.clone());
        let certified = five.transport(a, &base, &base.transport()?)?;
        let at_four = if k == 1 {
            let msg = four.execute(a, &base).unwrap_err();
            assert_eq!(msg, NO_FN);
            json!(msg)
        } else {
            assert_eq!(four.transport(a, &base, &base.transport()?)?, certified);
            json!("checked")
        };
        let (instance, _) = unit_instance(a, &five.unit(), &base)?;
        let proof = instance.transport(a, &instance.transport_goal())?;
        assert_eq!(proof, certified["proof"]["upa_transport"]);
        assert_eq!(certified["stock_kernel_accepts"], false);
        let ec: DependentContext = decode(&proof["evidence_context"])?;
        let pred = raw(a, &ms, l(ty, body))?;
        let mut ext = ms.clone();
        ext.push(md(vec![], q(stages[k].clone())));
        let dest = context(a, &ext)?;
        assert_eq!(dest.0[..4], ctx.0);
        let sigma = map(
            a,
            &ec,
            &dest,
            &[v(4), v(3), v(2), v(1), shift(&pred, 1, 0), v(0)],
        )?;
        let src = subst(&sigma, &decode(&proof["source_type"])?);
        let dst = subst(&sigma, &decode(&proof["target_type"])?);
        let d = subst(&sigma, &decode(&proof["evidence"])?);
        assert_eq!(d, v(0));
        let source = raw(a, &ext, q(stages[k].clone()))?;
        let target = raw(a, &ext, q(stages[k + 1].clone()))?;
        a.check(&eq(&dest, src.clone(), source, u(0)))?;
        a.check(&eq(&dest, dst.clone(), target, u(0)))?;
        let ok = w.use_term(&upa::typed(&dest, d.clone(), src))?;
        let claim = upa::typed(&dest, d, dst);
        assert_eq!(a.check(&claim).unwrap_err(), "TypeMismatch");
        let denied = instance.transport(a, &claim).unwrap_err();
        assert_eq!(denied, "transport is not the checked instance consequence");
        let specialized = typed(ext, var(4), q(stages[k + 1].clone()));
        let crp = five.transport(a, &base, &specialized).unwrap_err();
        assert_eq!(
            crp,
            "transport claim is not the contextual equation consequence"
        );
        let reuse = if k == 0 {
            Value::Null
        } else {
            let mut earlier = ctx.clone();
            earlier.0.push(raw(a, &ms, q(first.clone()))?);
            let err = map(
                a,
                &ec,
                &earlier,
                &[v(4), v(3), v(2), v(1), shift(&pred, 1, 0), v(0)],
            )
            .err()
            .ok_or("stock cut succeeded")?;
            assert_eq!(err, "Unverified map: Unknown(KernelCouldNotCertify)");
            json!(err)
        };
        result.push(
            json!({"step":k,"four":at_four,"record":certified,"map":show(&sigma),
            "checked_source":ok,"target":claim,"UPA_refusal":denied,"CRP_refusal":crp,
            "reuse_original_evidence":reuse}),
        );
    }
    Ok(json!({"positions":stages,"links":result}))
}

fn study(
    a: &Authority,
    w: &upa::World,
    four: &World,
    five: &World,
    six: &World,
) -> Result<Value, String> {
    let mut free = base();
    free.push(md(vec![], UT));
    let (_, open) = assign(a, &free, var(3))?;
    let mut cases = vec![];
    for (label, i, ms) in [
        ("point", C, base()),
        ("composite", composite(), base()),
        ("free", var(3), free.clone()),
    ] {
        let (old, f) = assign(a, &ms, i.clone())?;
        let h = (ms.len() - 3) as u32;
        let set = map(
            a,
            open.target_context(),
            f.target_context(),
            &[v(h + 2), v(h + 1), v(h), raw(a, &ms, i.clone())?],
        )?;
        let composed = compose(a, &open, &set)?;
        assert_eq!(show(&composed), show(&f));
        let simple = index_case(a, w, four, five, &ms, i.clone())?;
        let mut arities = vec![];
        for partial in [false, true] {
            arities.push(arity(a, w, four, five, &ms, i.clone(), &f, &old, partial)?);
        }
        let control = nested(a, w, five, six, &ms, i, &f, &old)?;
        println!(
            "{label}: stock retains x and y. Both arity defects disappear. The sum obstruction remains."
        );
        cases.push(
            json!({"index":label,"substitution":show(&set),"assignment":show(&f),
            "simple":simple,"arity":arities,"sums":control}),
        );
    }
    let links = chain(a, w, four, five)?;
    println!("Verified three registered steps, with fresh predicate evidence at each step.");
    Ok(json!({"cases":cases,"chain":links}))
}
