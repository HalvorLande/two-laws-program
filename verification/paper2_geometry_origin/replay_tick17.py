"""Independent replay of the 86 entry points in blueprint v1 (Tick 17).
Run from the repository root. Only hash-checked temporary Agda copies are compiled.
All imports of these modules are built-ins. Python bytecode generation is disabled.
"""
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
A_AGDA = """
OperationalSigns WarpedPorts ClosedExchange CornerGate LocalBrick LiveTape
FiberReply GaussStep FiniteReturn CopyAccess CompassOrbit TraceRigidity
ActuatorMemory ObligationRepair AxiomAblation ThreeLabels
""".split()
A_PY = """
operational_bits slab_modes box_inventory warped_ports exchange_response
torus_lens six_loads corner_floor stationary_intervals local_brick relay_seal
cq_response live_tape frame_cost carrier_ladder charge_branches primitive_charges
rotation_floor gate_clock gauss_step staggered_adm frontier copy_access compass
metric_bracket matter_cones lapse local_lapse_change actuator_memory retention_budget
obligation_repair axiom_ablation three_labels bridge_controls
""".split()
B_AGDA = """
SelectionDepth/UncommittedCoherence SelectionDepth/PRBillingAndGHZ
SelectionDepth/ClockEquivalence SelectionDepth/Spin2Polarization
SelectionDepth/FairClockAndTypicality SelectionDepth/ObjectiveSealing
Wall1/OpaqueTransportAndFirstCut SelectionDepth/CarrierCommutationAndCharges
SelectionDepth/ContinuityCostBridge SelectionDepth/GravityConstraintStep
SelectionDepth/TwoRunResetTest SelectionDepth/CompassAndCopyReset
SelectionDepth/TiltedSliceCommutator SelectionDepth/DBIConeAndLapseNonlocality
SelectionDepth/BandwidthCutAndRetention SelectionDepth/LocalScrubAndStaleAck
SelectionDepth/DyadAblationAndBridgeDAG SelectionDepth/LocalCertification
""".split()
B_PY = """
gpt_bloch_and_entanglement_probe pr_box_billing_and_ghz_probe
lapse_clock_and_backreaction_probe spin2_polarization_and_3d_vacuum_probe
fair_clock_and_tie_typicality_probe objective_sealing_and_gisin_probe
opaque_transport_and_first_cut_probe sm_carrier_and_singlet_probe
continuity_solovay_kitaev_and_flag_audit adm_gravity_constraint_probe
two_run_reset_and_freshness_probe compass_rank3_and_readable_reset_probe
tilted_slice_and_hkt_control_probe dbi_lagrangian_and_direct_trace_probe
narrow_bandwidth_and_retention_probe peer_cut_scrub_and_stale_ack_probe
surjection_pullback_and_dag_audit two_label_burnside_and_batch_audit
""".split()


def inventory():
    assert list(map(len, (A_AGDA, A_PY, B_AGDA, B_PY))) == [16, 34, 18, 18]
    return ([f"proofs/agda/RecordGeometry/{s}.agda" for s in A_AGDA]
            + [f"verification/paper2_geometry_origin/verify_{s}.py" for s in A_PY]
            + [f"proofs/agda/{s}.agda" for s in B_AGDA]
            + [f"verification/probes_b/{s}.py" for s in B_PY])


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run():
    if not __debug__ or not sys.flags.dont_write_bytecode:
        raise SystemExit("Run with python -B and assertions enabled")
    paths = inventory()
    before = {p: digest(ROOT / p) for p in paths}
    assert len(before) == len(paths) == 86
    print("Python", sys.version, flush=True)
    subprocess.run(["agda", "--version"], check=True, cwd=ROOT)
    (ROOT / "collab").mkdir(exist_ok=True)  # git-ignored, so absent in a fresh clone
    with TemporaryDirectory(dir=ROOT / "collab", prefix="a24-check-") as tmp:
        for i, p in enumerate(paths, 1):
            if p.endswith(".agda"):
                dst = Path(tmp) / p.removeprefix("proofs/agda/")
                dst.parent.mkdir(exist_ok=True)
                dst.write_bytes((ROOT / p).read_bytes())
                assert digest(dst) == before[p]
                cmd = ["agda", "--transliterate", "--ignore-interfaces", "--safe",
                       "--without-K", "--no-libraries", "-i", tmp, str(dst)]
            else:
                cmd = [sys.executable, "-B", "-X", "utf8", p]
            proc = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            if proc.returncode or b"warning" in proc.stdout.lower():
                print(proc.stdout.decode("utf-8", errors="replace"), flush=True)
            proc.check_returncode()
            print(i, "EXIT 0", p, flush=True)
    assert all(digest(ROOT / p) == before[p] for p in paths)
    manifest = "".join(f"{before[p]}  {p}\n" for p in sorted(before))
    print("86/86 | entry-point manifest SHA256", hashlib.sha256(manifest.encode()).hexdigest())


if __name__ == "__main__":
    run()
