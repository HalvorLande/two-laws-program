//! Two open inputs to the existing Unit contract. Companion to the
//! unmodified UPA-1 proof module. No changes to kernel conversion.
mod proof;

use pen_kernel::{DependentContext, OpenJudgment, Term};
use pen_m1_open::pretty_judgment;
use pen_semantic_audit::{AuditDecision, verify_typed_simultaneous_substitution_v1};
use proof::*;
use serde_json::{Value, json};
use std::collections::BTreeSet;

fn mismatch(answer: Result<OpenJudgment, String>) {
    // Unknown and resource exhaustion are not negative evidence.
    assert_eq!(answer.unwrap_err(), "TypeMismatch");
}

fn run() -> Result<Value, String> {
    let a = Authority::load()?;
    let packet: Value = serde_json::from_str(include_str!("../package.json")).unwrap();
    assert_eq!(
        packet["base_boundary"],
        "blake3:4ca5ab35cee3dd5b4773370648fdf5b02fb65a697ac7dee2603ad2ac3c4705d4"
    );
    // publish reconstructs the packet and replays the GF2/BR-1 origin.
    let unpublished = World::empty();
    let mut published = World::empty();
    assert_eq!(published.publish(&a, &packet)?, 1);
    assert_eq!(published.publish(&a, &packet)?, 0);
    let public = World::reopen(&a, &published.wire())?;
    let old = |j: &OpenJudgment| kernel_check(&a.b, a.b.boundary(), j);

    // Gamma = A : Sort0, b : A, c : A. In Gamma the two seeds are
    // v(1),v(0), and under an extra Unit binder the type A is v(3).
    let gamma = DependentContext(vec![u(0), v(0), v(1)]);
    // Delta = A : Sort0, b : A, c : A, d : A. The six maps choose
    // two distinct variables, in both orders, from this ONE context.
    let delta = DependentContext(vec![u(0), v(0), v(1), v(2)]);
    let motive = lam(Term::UnitType, v(3));
    let lhs = |b: Term| a.apply(motive.clone(), b, Term::Unit);
    mismatch(old(&eq(&gamma, v(1), v(0), v(2))));
    let mut rows = Vec::new();
    let mut charts = Vec::new();
    let mut orientations = BTreeSet::new();
    let mut digests = Vec::new();
    for (name, target, images) in [
        ("identity", gamma.clone(), vec![v(2), v(1), v(0)]),
        ("exchange", gamma.clone(), vec![v(2), v(0), v(1)]),
        ("duplicate-b", gamma.clone(), vec![v(2), v(1), v(1)]),
        ("duplicate-c", gamma.clone(), vec![v(2), v(0), v(0)]),
        (
            "close-at-unit",
            DependentContext::default(),
            vec![Term::UnitType, Term::Unit, Term::Unit],
        ),
        ("bc", delta.clone(), vec![v(3), v(2), v(1)]),
        ("cb", delta.clone(), vec![v(3), v(1), v(2)]),
        ("bd", delta.clone(), vec![v(3), v(2), v(0)]),
        ("db", delta.clone(), vec![v(3), v(0), v(2)]),
        ("cd", delta.clone(), vec![v(3), v(1), v(0)]),
        ("dc", delta.clone(), vec![v(3), v(0), v(1)]),
    ] {
        let check_sub = |sig| match verify_typed_simultaneous_substitution_v1(
            a.b.kernel(),
            sig,
            &gamma,
            &target,
            &images,
        ) {
            AuditDecision::Proven(s) => s,
            verdict => panic!("Uncertified substitution: {verdict:?}"),
        };
        let at_b3 = check_sub(a.b.boundary());
        let at_h4 = check_sub(a.signature());
        let p = at_b3.apply(&motive).unwrap();
        assert_eq!(at_h4.apply(&motive).unwrap(), p);
        if target == delta {
            let idx = |t: &Term| match t {
                Term::Var { index: i } if *i < 3 => *i,
                _ => panic!("Expected a Delta coordinate"),
            };
            assert_eq!(p, lam(Term::UnitType, v(4)));
            assert_ne!(images[1], images[2]);
            assert!(orientations.insert((idx(&images[1]), idx(&images[2]))));
        }
        let ty = app(p.clone(), Term::Unit);
        let mut calls = Vec::new();
        for (position, index) in [(1usize, 1u32), (2, 0)] {
            let seed = images[position].clone();
            assert_eq!(at_b3.apply(&v(index)), Some(seed.clone()));
            let native = app(lam(Term::UnitType, v(index + 1)), Term::Unit);
            let native_eq = eq(
                &target,
                at_b3.apply(&native).unwrap(),
                seed.clone(),
                images[0].clone(),
            );
            let native_checked = old(&native_eq)?;
            let head = at_h4.apply(&lhs(v(index))).unwrap();
            assert_eq!(head, a.apply(p.clone(), seed.clone(), Term::Unit));
            let claim = eq(&target, head.clone(), seed.clone(), ty.clone());
            let args = [p.clone(), seed.clone()];
            assert_eq!(
                unpublished
                    .instance(&target, &args, &claim)
                    .err()
                    .as_deref(),
                Some("no public complete Unit package")
            );
            mismatch(a.check(&claim));
            let witness = public.instance(&target, &args, &claim)?;
            assert_eq!(witness.right(), &seed);
            public.use_term(&typed(&target, seed.clone(), witness.ty().clone()))?;
            let goal = witness.transport_goal();
            mismatch(a.check(&goal));
            let transport = witness.transport(&a, &goal)?;
            let wrong = images[3 - position].clone();
            let native_cross = eq(
                &target,
                at_b3.apply(&native).unwrap(),
                wrong.clone(),
                images[0].clone(),
            );
            let cross = eq(&target, head, wrong, ty.clone());
            let opposite = public.instance(&target, &args, &cross);
            if images[1] == images[2] {
                old(&native_cross)?;
                opposite?;
            } else {
                mismatch(old(&native_cross));
                assert_eq!(
                    opposite.err().as_deref(),
                    Some("equation is not the authenticated beta instance")
                );
            }
            let digest = &witness.receipt()["substitution_digest"];
            assert!(digest.is_string());
            digests.push(digest.clone());
            calls.push(json!({
                "native": pretty_judgment(&native_eq, &a.b.names()),
                "native_checked": native_checked,
                "upa1": pretty_judgment(&claim, &a.b.names()),
                "beta": witness.receipt(), "transport": transport,
                "cross_accepted": images[1] == images[2]
            }));
        }
        let row = json!({"substitution":name,"images":images,"calls":calls});
        if target == delta {
            charts.push(row);
        } else {
            rows.push(row);
        }
    }
    assert_ne!(digests[0], digests[1]);
    assert_eq!(digests[0], digests[3]);
    assert_eq!(digests[1], digests[2]);
    for i in [4, 6, 8] {
        assert_eq!(digests[i], digests[i + 1]);
    }
    assert_eq!(orientations.len(), 6);
    for i in 0..3 {
        for j in 0..i {
            assert!(orientations.contains(&(i, j)) && orientations.contains(&(j, i)));
            mismatch(old(&eq(&delta, v(i), v(j), v(3))));
        }
    }
    // For every pair of occurrences compare the complete call receipts
    // (native judgment, beta and transport). Reversal and overlap are
    // checked independently of labels or a chosen orientation.
    let occurrence = |i: usize| {
        let chart = &charts[i / 2];
        (&chart["images"][1 + i % 2], &chart["calls"][i % 2])
    };
    let mut shared = 0;
    let mut different = 0;
    for i in 0..12 {
        let (a, read_a) = occurrence(i);
        for j in 0..i {
            let (b, read_b) = occurrence(j);
            if a == b {
                assert_eq!(read_a, read_b);
                shared += 1;
            } else {
                assert_ne!(read_a["native_checked"], read_b["native_checked"]);
                assert_ne!(read_a["beta"]["conclusion"], read_b["beta"]["conclusion"]);
                assert_ne!(
                    read_a["transport"]["conclusion"],
                    read_b["transport"]["conclusion"]
                );
                different += 1;
            }
        }
    }
    assert_eq!((shared, different), (18, 48));
    Ok(json!({
        "base":packet["base_boundary"], "equation":packet["admission"],
        "open_context": gamma, "rows":rows,
        "triangle":{"context":delta,"charts":charts,"same_coordinate":shared,
            "different_coordinates":different}
    }))
}

fn main() -> Result<(), String> {
    let result = run()?;
    std::fs::write(
        "open-seeds.json",
        serde_json::to_vec_pretty(&result).unwrap(),
    )
    .map_err(|e| e.to_string())?;
    println!(
        "Checked 5 typed substitutions, 10 B3 constant returns and 10 UPA-1 beta/transport pairs."
    );
    println!("Also checked 6 ordered charts, 12 B3 returns and 12 UPA-1 beta/transport pairs.");
    println!("Triangle readings agree on 18 same-coordinate pairs and differ on 48 other pairs.");
    println!("Total: 11 substitutions, 22 B3 returns and 22 UPA-1 beta/transport pairs.");
    println!("Per checker: 16 crossed claims rejected on variables, 6 accepted after collapse.");
    Ok(())
}
