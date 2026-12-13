//! Receiver-only replay of an open Unit beta use. This checks a pair of
//! typed maps, without sampling decoders. The factorization argument is
//! external to Rust. TypeMismatch tests conversion, never internal negation.
mod proof;

use pen_kernel::{DependentContext, OpenJudgment, Term};
use pen_semantic_audit::{
    AuditDecision, TypedSimultaneousSubstitutionV1 as Sub, compose_typed_substitutions_v1,
    verify_typed_simultaneous_substitution_v1,
};
use proof::*;
use serde_json::{Value, json};

fn proven(result: AuditDecision<Sub>) -> Sub {
    match result {
        AuditDecision::Proven(s) => s,
        other => panic!("uncertified substitution {other:?}"),
    }
}

// The audit API writes substitutions in the direction of term action.
// Check the entire map at B3 and at the extended signature.
fn sub(a: &Authority, from: &DependentContext, to: &DependentContext, images: &[Term]) -> Sub {
    let check = |sig| {
        proven(verify_typed_simultaneous_substitution_v1(
            a.b.kernel(),
            sig,
            from,
            to,
            images,
        ))
    };
    let s = check(a.b.boundary());
    assert_eq!(s, check(a.signature()));
    s
}

fn then(a: &Authority, first: &Sub, second: &Sub) -> Sub {
    let check = |sig| {
        proven(compose_typed_substitutions_v1(
            a.b.kernel(),
            sig,
            first,
            second,
        ))
    };
    let s = check(a.b.boundary());
    assert_eq!(s, check(a.signature()));
    s
}

// From the actual beta telescope (P,b) to a telescope (A; variables of A).
fn use_seed(a: &Authority, ctx: &DependentContext, index: u32) -> Sub {
    let p = lam(Term::UnitType, v(ctx.0.len() as u32));
    sub(a, a.clause().context(), ctx, &[p, v(index)])
}

fn mismatch(result: Result<OpenJudgment, String>) {
    assert_eq!(result.unwrap_err(), "TypeMismatch");
}

// Execute with just P and a dependent section f. Only the subsequent
// audit knows which section was delivered and which answer was owed.
fn dependent(a: &Authority, public: &World) -> Result<Value, String> {
    let receiver = DependentContext(vec![
        pi(Term::UnitType, u(0)),
        pi(Term::UnitType, app(v(1), v(0))),
    ]);
    let eval = app(v(0), Term::Unit);
    let target = app(v(1), Term::Unit);
    let read = typed(&receiver, eval.clone(), target.clone());
    let local = kernel_check(&a.b, a.b.boundary(), &read)?;
    assert_eq!(local, public.use_term(&read)?);

    // Pull back f(*) to the full source (P,b) along f := head(P,b).
    // Only substitutions mentioning the fresh head need the new signature.
    let src = a.clause().context();
    let evaluation = sub(a, src, &receiver, &[v(1), eval.clone()]);
    let section = app(app(a.head(), v(1)), v(0));
    let deliver = proven(verify_typed_simultaneous_substitution_v1(
        a.b.kernel(),
        a.signature(),
        &receiver,
        src,
        &[v(1), section],
    ));
    let composite = proven(compose_typed_substitutions_v1(
        a.b.kernel(),
        a.signature(),
        &evaluation,
        &deliver,
    ));
    let pulled = deliver.apply(&eval).unwrap();
    assert_eq!(composite.images(), &[v(1), pulled.clone()]);
    let beta = eq(src, pulled, v(0), deliver.apply(&target).unwrap());
    assert_eq!(beta, a.beta());
    mismatch(a.check(&beta));
    let verified = public.instance(src, &[v(1), v(0)], &beta)?;
    let goal = verified.transport_goal();
    mismatch(a.check(&goal));
    let transport = verified.transport(a, &goal)?;
    Ok(json!({"read":local, "delivery":deliver.images(),
        "composite":composite.images(), "beta":verified.receipt(), "transport":transport}))
}

fn execute(
    a: &Authority,
    public: &World,
    call: &Sub,
    crossed: Option<Term>,
) -> Result<Value, String> {
    let ctx = call.target_context();
    let clause = a.clause();
    assert_eq!(call.source_context(), clause.context());
    let left = call.apply(clause.left()).unwrap();
    let answer = call.apply(clause.right()).unwrap();
    let ty = call.apply(clause.ty()).unwrap();
    assert_eq!(answer, call.images()[1]);
    let beta = eq(ctx, left.clone(), answer.clone(), ty.clone());
    mismatch(a.check(&beta));
    let witness = public.instance(ctx, call.images(), &beta)?;
    assert_eq!(
        witness.receipt()["substitution_digest"],
        json!(call.digest())
    );
    assert_eq!(witness.right(), &answer);
    public.use_term(&typed(ctx, answer.clone(), witness.ty().clone()))?;
    let goal = witness.transport_goal();
    mismatch(a.check(&goal));
    let transport = witness.transport(a, &goal)?;

    // Independent B3 constant return on the same seed.
    let old = |j: &OpenJudgment| kernel_check(&a.b, a.b.boundary(), j);
    let native = call
        .apply(&app(lam(Term::UnitType, v(1)), Term::Unit))
        .unwrap();
    let carrier = v(ctx.0.len() as u32 - 1);
    let checked = old(&eq(ctx, native.clone(), answer.clone(), carrier.clone()))?;
    if let Some(other) = crossed {
        old(&typed(ctx, other.clone(), carrier.clone()))?;
        mismatch(old(&eq(
            ctx,
            answer.clone(),
            other.clone(),
            carrier.clone(),
        )));
        mismatch(a.check(&eq(ctx, answer.clone(), other.clone(), ty.clone())));
        mismatch(old(&eq(ctx, native, other.clone(), carrier)));
        let cross = eq(ctx, left, other, ty);
        assert_eq!(
            public.instance(ctx, call.images(), &cross).err().as_deref(),
            Some("equation is not the authenticated beta instance")
        );
    }
    Ok(
        json!({"answer":answer, "native":checked, "beta":witness.receipt(),
        "transport":transport}),
    )
}

fn run() -> Result<Value, String> {
    let a = Authority::load()?;
    let packet: Value = serde_json::from_str(include_str!("../package.json")).unwrap();
    let mut published = World::empty();
    assert_eq!(published.publish(&a, &packet)?, 1);
    let wire = published.wire();
    let public = World::reopen(&a, &wire)?;
    let section = dependent(&a, &public)?;

    // V = (A;y,z), Gamma = (A;x,y,z), Delta = (A;x0,x1,y,z).
    // Images run oldest first. Variable indices run newest first.
    let v_ctx = DependentContext(vec![u(0), v(0), v(1)]);
    let gamma = DependentContext(vec![u(0), v(0), v(1), v(2)]);
    let delta = DependentContext(vec![u(0), v(0), v(1), v(2), v(3)]);
    let forget = sub(&a, &v_ctx, &gamma, &[v(3), v(1), v(0)]);
    let visible = sub(&a, &v_ctx, &delta, &[v(4), v(1), v(0)]);
    let request = use_seed(&a, &gamma, 2);
    let original = execute(&a, &public, &request, None)?;
    let mut trials = Vec::new();
    for (x, other) in [(3, 2), (2, 3)] {
        let trial = sub(&a, &gamma, &delta, &[v(4), v(x), v(1), v(0)]);
        // Equality of typed substitutions includes every visible image,
        // both contexts and the digest. It holds before choosing a decoder.
        let view = then(&a, &forget, &trial);
        assert_eq!(view, visible);
        let call = then(&a, &request, &trial);
        assert_eq!(call, use_seed(&a, &delta, x));
        let result = execute(&a, &public, &call, Some(v(other)))?;
        assert_eq!(public.wire(), wire);

        // Retaining the instance inputs is a strictly richer interface.
        // Recover them from the serialized receipt, recheck the map and
        // regenerate the conclusions with a fresh, reopened World.
        let images: Vec<Term> = serde_json::from_value(result["beta"]["images"].clone()).unwrap();
        let replay = sub(&a, a.clause().context(), &delta, &images);
        let reopened = World::reopen(&a, &wire)?;
        assert_eq!(execute(&a, &reopened, &replay, None)?, result);
        trials.push(json!({"images":trial.images(), "visible":view.images(),
            "visible_digest":view.digest(), "result":result}));
    }
    assert_ne!(trials[0]["result"]["answer"], trials[1]["result"]["answer"]);

    // Positive controls. Check exact factorization of the entire typed
    // beta substitution, then regenerate the complete receipts.
    let alias = sub(&a, &gamma, &v_ctx, &[v(2), v(0), v(1), v(0)]);
    assert_eq!(
        then(&a, &forget, &alias),
        sub(&a, &v_ctx, &v_ctx, &[v(2), v(1), v(0)])
    );
    let mut controls = Vec::new();
    for (name, view, expected) in [
        (
            "carry-x-as-second",
            sub(&a, &v_ctx, &gamma, &[v(3), v(1), v(2)]),
            request.clone(),
        ),
        (
            "retain-extra-x",
            sub(&a, &gamma, &gamma, &[v(3), v(1), v(0), v(2)]),
            request.clone(),
        ),
        (
            "alias-x-to-z",
            then(&a, &forget, &alias),
            then(&a, &request, &alias),
        ),
    ] {
        let read_last = use_seed(&a, view.source_context(), 0);
        let local = execute(&a, &public, &read_last, None)?;
        let factored = then(&a, &read_last, &view);
        assert_eq!(factored, expected);
        let replay = execute(&a, &public, &factored, None)?;
        assert_eq!(replay, execute(&a, &public, &expected, None)?);
        controls.push(json!({"control":name, "view":view.images(),
            "local":local, "replay":replay}));
    }
    assert_eq!(public.wire(), wire);
    Ok(
        json!({"base":packet["base_boundary"], "equation":packet["admission"],
        "receiver":v_ctx,"source":gamma,"comparison":delta,"forget":forget.images(),
        "original":original,"trials":trials,"alias":alias.images(),"controls":controls,
        "dependent_section":section}),
    )
}

fn main() -> Result<(), String> {
    let report = run()?;
    std::fs::write("receiver.json", serde_json::to_vec_pretty(&report).unwrap())
        .map_err(|e| e.to_string())?;
    println!("Two typed trials agree on the receiver and public package.");
    println!("Different open answers. Both crossed returns rejected at B3 and UPA-1.");
    println!("Replayed both retained instances. Carry, extra field and alias controls passed.");
    println!(
        "Checked f(*) with just (P,f) at B3. Audited the pullback by UPA-1 beta and transport."
    );
    Ok(())
}
