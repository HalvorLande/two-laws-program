"""Where the scripts of Sprint 3 find the pages they read: in the working folder, or in the archive under docs."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def first(*places):
    return next((ROOT / p for p in places if (ROOT / p).is_dir()), ROOT / places[0])


SPRINT1 = ROOT / "docs/toe_sprint_2026_12/frozen"
SPRINT2 = first("collab/from_opus/frozen_s2", "docs/toe_sprint2_2026_12/frozen_s2")
SPRINT3 = first("collab/from_opus/frozen_s3", "docs/toe_sprint3_2026_12/frozen_s3")

# Which page holds the proofs of which turn.
PROOFS = {1: "2_whole_room.md", 3: "3_empty_room.md", 5: "4_no_bags.md", 7: "5_big_questions.md", 9: "6_no_pieces.md", 11: "7_ring_of_light.md",
          13: "8_one_world.md", 15: "9_two_edges.md", 17: "10_small_conditions.md", 19: "11_one_geometry.md", 21: "12_out_of_reach.md", 23: "13_hard_questions.md"}
OLD_CHAIN = SPRINT3 / "older/chain_turn21.md"
