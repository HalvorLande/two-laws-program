//! RCS-1 shared-step replay. All consumers run in the pinned interpreter.
//! Only client(2, Some(UnitType)) is the registered client in this panel.
use super::*;
use pen_semantic_audit::{AuditDecision, verify_typed_simultaneous_substitution_v1};
use upa::{Authority, v};

fn run(a: &Authority, p: &Program) -> Result<Value, String> {
    execute(a, p, &BTreeSet::from(RULES))
}

fn just_transport(a: &Authority, p: &Program) -> Result<Value, String> {
    let mut t = p.clone();
    t.consumers.retain(|c| c.transport);
    assert_eq!(t.consumers.len(), 1);
    Ok(run(a, &t)?[0].clone())
}

fn spell(original: &Schema, b: Expr) -> Schema {
    let mut s = original.clone();
    s.left = ue(s.ty.clone(), b.clone(), Expr::Unit);
    s.right = Some(b);
    s
}

// A convertible presentation of b as (lambda t.t) b. Change the
// displayed right side alone, or both the eliminator base and the right.
fn wrapped(s: &Schema, both: bool) -> Schema {
    let b = ap(l(s.ty.clone(), local(0)), s.right.clone().unwrap());
    if both {
        return spell(s, b);
    }
    let mut t = s.clone();
    t.right = Some(b);
    t
}

// Normalize corresponding sides separately. The opaque constructor rule
// itself still needs its authenticated instance.
fn normal_sides(a: &Authority, s: &Schema) -> Result<Value, String> {
    let j = s.compile(a)?;
    assert_eq!(a.check(&j).unwrap_err(), "TypeMismatch");
    let OpenJudgment::DefinitionallyEqual {
        context,
        left,
        right,
        ty,
    } = j
    else {
        return Err("Expected a constructor equation".into());
    };
    let l = a.check(&upa::typed(&context, left, ty.clone()))?;
    let r = a.check(&upa::typed(&context, right, ty))?;
    Ok(json!([l, r]))
}

fn stage(a: &Authority, s: &Schema) -> Result<Program, String> {
    Ok(program(&a.packet()?, std::slice::from_ref(s), true))
}

fn representative(a: &Authority, p: &Program, original: &Value) -> Result<Value, String> {
    let s = &p.steps[0];
    let rhs = wrapped(s, false);
    let both = wrapped(s, true);
    let normals = normal_sides(a, s)?;
    let mut refusals = vec![];
    for alt in [&rhs, &both] {
        assert_eq!(s.support(), alt.support());
        assert_eq!(normal_sides(a, alt)?, normals);
        for i in 0..2 {
            let mut crossed = p.clone();
            crossed.consumers[i].expected = alt.clone();
            let reason = run(a, &crossed).unwrap_err();
            assert_eq!(reason, "reference changed expected boundary");
            refusals.push(json!({"consumer":i,"reason":reason}));
        }
    }
    let out = run(a, &stage(a, &rhs)?)?;
    assert_ne!(
        out[0]["continuation"]["equation"],
        original[0]["continuation"]["equation"]
    );
    for field in ["checked_computation", "checked_transport"] {
        assert_eq!(
            out[0]["continuation"][field],
            original[0]["continuation"][field]
        );
    }
    assert_eq!(
        out[1]["normalized_target"],
        original[1]["normalized_target"]
    );
    assert_eq!(original[0]["instance"], out[0]["instance"]);
    let rejected = run(a, &stage(a, &both)?).unwrap_err();
    assert_eq!(rejected, "equation is not the authenticated beta instance");

    // The lower-level package normalizes supplied images, but compares
    // the claim literally. Keep those images, change only the claim.
    let package = upa::Package::reconstruct(a, &p.authority)?;
    let i = instance(a, &package, s)?;
    let canonical: OpenJudgment =
        serde_json::from_value(i.receipt()["conclusion"].clone()).map_err(|e| e.to_string())?;
    let mut images: Vec<Term> =
        serde_json::from_value(i.receipt()["images"].clone()).map_err(|e| e.to_string())?;
    images[1] = both.right.as_ref().unwrap().compile(a, &both.metas, 0)?;
    let j = package.instantiate(&s.context(a)?, &images, &canonical)?;
    let mut adjusted = i.receipt().clone();
    adjusted["images"] = json!(images);
    assert_ne!(i.receipt(), j.receipt());
    assert_eq!(adjusted, *j.receipt());
    assert_eq!(i.transport_goal(), j.transport_goal());
    assert_eq!(j.right(), i.right());
    let replay = j.transport(a, &i.transport_goal())?;
    let continued = continue_computation(a, s, &j)?;
    assert_eq!(continued, original[0]["continuation"]);
    // Both transport types normalize identically. The UPA entry point
    // checks the raw claim before attempting any normalizations.
    let mut other = i.transport_goal();
    let OpenJudgment::HasType { context, ty, .. } = &mut other else {
        unreachable!()
    };
    let normalize = |t: Term| {
        a.check(&OpenJudgment::TypeFormation {
            context: context.clone(),
            term: t,
        })
    };
    let normal = normalize(ty.clone())?;
    *ty = upa::app(upa::lam(upa::u(1), v(0)), ty.clone());
    assert_eq!(normalize(ty.clone())?, normal);
    let exact = i.transport(a, &other).unwrap_err();
    assert_eq!(exact, "transport is not the checked instance consequence");
    Ok(
        json!({"normalized_sides":normals,"display_only":out,"expanded_base":both,
        "raw_refusal":rejected,"reference_refusals":refusals,
        "canonical_replay":replay,"canonical_continuation":continued,
        "alternate_goal":other,"normal_goal_type":normal,"goal_refusal":exact}),
    )
}

// Test the branch on the syntax of the right side using a diagnostic
// client whose second component returns the point regardless of input.
fn constant(a: &Authority, s: &Schema) -> Result<Value, String> {
    let mut b = s.right.clone().unwrap();
    let Expr::Pair { second, .. } = &mut b else {
        unreachable!()
    };
    *second = Box::new(l(Expr::UnitType, Expr::Unit));
    let plain = spell(s, b);
    let alt = wrapped(&plain, false);
    assert_eq!(plain.support(), alt.support());
    assert_eq!(normal_sides(a, &plain)?, normal_sides(a, &alt)?);
    let p = stage(a, &plain)?;
    let transport = just_transport(a, &p)?;
    let refusal = run(a, &p).unwrap_err();
    assert_eq!(refusal, "TypeMismatch");
    let accepted = run(a, &stage(a, &alt)?)?;
    assert_eq!(
        transport["evidence"]["beta_instance"],
        accepted[0]["instance"]
    );
    assert_eq!(
        transport["normalized_target"],
        accepted[1]["normalized_target"]
    );
    Ok(json!({"unregistered_variant":plain,"transport":transport,
        "plain_refusal":refusal,"wrapped_success":accepted}))
}

// The driver supplies z := w and, for predicate transport, the unchanged
// predicate and evidence. Check the actual context map, including binders.
fn image(
    a: &Authority,
    src: &Schema,
    dst: &Schema,
    w: &Expr,
    lifted: bool,
) -> Result<Value, String> {
    let binding = w.compile(a, &dst.metas, 0)?;
    let mut images = vec![if lifted {
        pen_m1_open::shift(&binding, 2, 0)
    } else {
        binding
    }];
    let (src, dst) = if lifted {
        images.extend([v(1), v(0)]);
        (src.transport()?, dst.transport()?)
    } else {
        (src.clone(), dst.clone())
    };
    let target = dst.context(a)?;
    let m = match verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &src.context(a)?,
        &target,
        &images,
    ) {
        AuditDecision::Proven(s) => s,
        other => return Err(format!("Unverified substitution: {other:?}")),
    };
    let apply = |t: &Term| m.apply(t).ok_or("Bad term image");
    let actual = match src.compile(a)? {
        OpenJudgment::DefinitionallyEqual {
            left, right, ty, ..
        } => upa::eq(&target, apply(&left)?, apply(&right)?, apply(&ty)?),
        OpenJudgment::HasType { term, ty, .. } => upa::typed(&target, apply(&term)?, apply(&ty)?),
        _ => unreachable!(),
    };
    assert_eq!(actual, dst.compile(a)?);
    // An opaque equation may fail stock equality. Check each term at
    // its own type before and after specialization instead.
    let mut squares = vec![];
    if let OpenJudgment::DefinitionallyEqual {
        context,
        left,
        right,
        ty,
    } = src.compile(a)?
    {
        for t in [left, right] {
            let normal = a.check(&upa::typed(&context, t.clone(), ty.clone()))?;
            let OpenJudgment::HasType { term, ty: nty, .. } = normal else {
                unreachable!()
            };
            let early = upa::typed(&target, apply(&term)?, apply(&nty)?);
            let late = a.check(&upa::typed(&target, apply(&t)?, apply(&ty)?))?;
            assert_eq!(early, late);
            squares.push(late)
        }
    }
    Ok(json!({"map":m.digest(),"images":images,"image":actual,"normalization_squares":squares}))
}

// Directly test w = z at the registered Unit equation entry point.
// If authenticated, also try the lower transport bridge on the mixed
// continuation, whose left side computes to w by stock conversion.
fn endpoint(a: &Authority, w: &Expr, retarget: &Schema) -> Result<Value, String> {
    let goal = Schema {
        metas: retarget.metas.clone(),
        left: w.clone(),
        right: retarget.right.clone(),
        ty: Expr::UnitType,
    };
    let refused = a.check(&goal.compile(a)?).unwrap_err();
    assert_eq!(refused, "TypeMismatch");
    let mut q = stage(a, &goal)?;
    q.consumers.retain(|c| c.transport);
    let four = BTreeSet::from([
        Rule::Universe,
        Rule::UnitFormation,
        Rule::UnitIntroduction,
        Rule::UnitElimination,
    ]);
    let direct = execute(a, &q, &four);
    let Expr::UnitElim { scrutinee, .. } = w else {
        unreachable!()
    };
    if **scrutinee != Expr::Unit {
        let reason = direct.unwrap_err();
        assert_eq!(reason, "wrong constructor boundary");
        return Ok(json!({"goal":goal,"stock":refused,"entry_refusal":reason}));
    }
    let proof = direct?;
    let package = upa::Package::reconstruct(a, &q.authority)?;
    let i = instance(a, &package, &goal)?;
    assert_eq!(proof[0]["evidence"]["beta_instance"], *i.receipt());
    let bridge = transport(a, &i, retarget)?;
    assert_eq!(bridge["normalized_target"], proof[0]["normalized_target"]);
    // Submitting the retarget itself as a fresh Unit constructor
    // equation still fails. Its outermost syntax is an application.
    let reentry = just_transport(a, &stage(a, retarget)?).unwrap_err();
    assert_eq!(reentry, "not Unit beta");
    Ok(
        json!({"goal":goal,"stock":refused,"four_grant_transport":proof,
        "manual_bridge":bridge,"retarget_entry_refusal":reentry}),
    )
}

fn substitution_cases(a: &Authority, s: &Schema, original: &Value) -> Result<Value, String> {
    let orig: Schema = serde_json::from_value(original[0]["continuation"]["equation"].clone())
        .map_err(|e| e.to_string())?;
    let mut cases = vec![];
    let z = m(0, vec![]);
    for (name, w) in [
        ("closed", Expr::Unit),
        ("weakened", Expr::Unit),
        ("neutral", ue(Expr::UnitType, Expr::Unit, z.clone())),
        ("constructor", ue(Expr::UnitType, z, Expr::Unit)),
    ] {
        let mut b = s.right.clone().unwrap();
        let Expr::Pair { first, .. } = &mut b else {
            unreachable!()
        };
        *first = Box::new(w.clone());
        let mut step = spell(s, b.clone());
        if name == "closed" {
            step.metas.clear();
        }
        let prog = stage(a, &step)?;
        let out = just_transport(a, &prog)?;
        let continuation = Schema {
            metas: step.metas.clone(),
            left: ap(
                Expr::Second {
                    pair: Box::new(b.clone()),
                },
                Expr::First {
                    pair: Box::new(b.clone()),
                },
            ),
            right: Some(w.clone()),
            ty: Expr::UnitType,
        };
        let equation = a.check(&continuation.compile(a)?)?;
        let evidence = a.check(&continuation.transport()?.compile(a)?)?;
        // RCS-1 expects a final input variable. Never run that consumer
        // on an empty telescope. In other cases it picks the last slot.
        let reissue = if !step.metas.is_empty() {
            let reason = run(a, &prog).unwrap_err();
            assert_eq!(reason, "TypeMismatch");
            let mut retarget = continuation.clone();
            retarget.right = Some(m(0, vec![]));
            assert_eq!(a.check(&retarget.compile(a)?).unwrap_err(), reason);
            let transport_refusal = a.check(&retarget.transport()?.compile(a)?).unwrap_err();
            assert_eq!(transport_refusal, "TypeMismatch");
            let test = if matches!(w, Expr::UnitElim { .. }) {
                endpoint(a, &w, &retarget)?
            } else {
                Value::Null
            };
            json!({"retargeted":retarget,"refusal":reason,
                "stock_transport_refusal":transport_refusal,"endpoint":test})
        } else {
            Value::Null
        };
        cases.push(json!({"case":name,"step_transport":out,
            "step_image":image(a,s,&step,&w,false)?,"step_transport_image":image(a,s,&step,&w,true)?,
            "continuation_image":image(a,&orig,&continuation,&w,false)?,
            "continuation_transport_image":image(a,&orig,&continuation,&w,true)?,
            "computation":equation,"evidence":evidence,"reissue":reissue}));
    }
    Ok(json!(cases))
}

pub(super) fn dispatch() -> Result<(), String> {
    let a = Authority::load()?;
    let original = client(2, Some(Expr::UnitType));
    let mode = std::env::args().nth(1).ok_or("Expected issue or replay")?;
    let file = "downstream-wire.json";
    if mode == "issue" {
        let shared = stage(&a, &original)?;
        let duplicate = program(&shared.authority, &[original], false);
        assert_eq!(run(&a, &shared)?, run(&a, &duplicate)?);
        save(Path::new("."), file, &json!(shared));
        return Ok(());
    }
    if mode != "replay" {
        return Err("Expected issue or replay".into());
    }
    let p: Program = serde_json::from_slice(&fs::read(file).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    assert_eq!(json!(&p), json!(stage(&a, &original)?));
    let registered = run(&a, &p)?;
    assert_eq!(
        registered[0]["instance"],
        registered[1]["evidence"]["beta_instance"]
    );
    let raw = registered[0]["instance"].clone();
    assert!(serde_json::from_value::<Program>(raw.clone()).is_err());
    let mut extra = json!(&p);
    extra["earlier_receipt"] = raw;
    assert!(serde_json::from_value::<Program>(extra).is_err());
    let mut weak = BTreeSet::from(RULES);
    weak.remove(&Rule::Functions);
    weak.remove(&Rule::Sums);
    let incomplete = execute(&a, &p, &weak).unwrap_err();
    assert_eq!(incomplete, "unavailable instance rules");
    let variants = representative(&a, &p, &registered)?;
    let diagnostic = constant(&a, &original)?;
    let cases = substitution_cases(&a, &original, &registered)?;
    save(
        Path::new("."),
        "downstream.json",
        &json!({
            "registered":registered,"four_grant_refusal":incomplete,"alternatives":variants,
            "constant_function_control":diagnostic,"substitution_cases":cases
        }),
    );
    println!(
        "Replayed the registered mixed Unit client. Four changed references and an alternate goal rejected."
    );
    println!(
        "One convertible variant switches acceptance. Closing and weakening preserve computed images. Reissuing picks a fresh slot."
    );
    println!(
        "Both open substitutions preserve the original evidence. Only the constructor case supplies the tested extra transport."
    );
    Ok(())
}
