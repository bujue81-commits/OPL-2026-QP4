"""Check a finite support model of the T71 trace-packet deletion argument."""

from argparse import ArgumentParser
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
import json
from operator import and_, or_
from pathlib import Path


def is_subset(left, right):
    return left & right == left


def support_antichains(rows):
    # Only inclusion-minimal supports affect replayability or common support.
    masks = range(1 << rows)
    for size in range(1, len(masks) + 1):
        for family in combinations(masks, size):
            if not any(
                is_subset(left, right) or is_subset(right, left)
                for left, right in combinations(family, 2)
            ):
                yield family


def as_rows(mask, rows):
    return [row for row in range(rows) if mask & (1 << row)]


def as_packet(packet, rows):
    return [[as_rows(support, rows) for support in family] for family in packet]


def check_packets(rows, tag_limit):
    families = list(support_antichains(rows))
    masks = range(1 << rows)
    counts = {
        "support_families": len(families),
        "packets": 0,
        "block_checks": 0,
        "replayable_blocks": 0,
        "anchored_packet_checks": 0,
        "mandatory_anchor_cases": 0,
        "one_anchor_per_packet_checks": 0,
    }
    block_counterexample = None
    for size in range(1, tag_limit + 1):
        for packet in combinations_with_replacement(families, size):
            counts["packets"] += 1
            unions = {
                reduce(or_, choices, 0)
                for choices in product(*packet)
            }
            cores = tuple(reduce(and_, family) for family in packet)
            mandatory = reduce(and_, unions)
            assert mandatory == reduce(or_, cores, 0)

            for block in masks:
                counts["block_checks"] += 1
                explicit_replay = any(union & block == 0 for union in unions)
                blockers = [
                    index for index, family in enumerate(packet)
                    if all(support & block for support in family)
                ]
                assert explicit_replay == (not blockers)
                if explicit_replay:
                    counts["replayable_blocks"] += 1
                elif (
                    block_counterexample is None
                    and len(packet) == 1
                    and mandatory & block == 0
                ):
                    block_counterexample = {
                        "supports_by_tag": as_packet(packet, rows),
                        "deleted_block": as_rows(block, rows),
                        "common_support": as_rows(mandatory, rows),
                    }

            anchored = {
                row for row in range(rows)
                if all(any(is_subset(support, 1 << row) for support in family)
                       for family in packet)
            }
            for row in anchored:
                counts["anchored_packet_checks"] += 1
                anchor = 1 << row
                if not any(union & anchor == 0 for union in unions):
                    counts["mandatory_anchor_cases"] += 1
                    assert any(core == anchor for core in cores)
                    for other in range(rows):
                        if row != other:
                            counts["one_anchor_per_packet_checks"] += 1
                            assert other not in anchored

    return {
        "schema_version": 1,
        "even_rows": rows,
        "max_distinct_tags": tag_limit,
        "scope": "finite support model, with the odd anchor reservoir suppressed",
        "checks": counts,
        "nonreplayable_block_with_empty_common_support": block_counterexample,
    }


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, choices=range(1, 5), default=3)
    parser.add_argument("--tags", type=int, choices=range(1, 4), default=3)
    parser.add_argument("--check", action="store_true",
                        help="Recalculate and compare the saved certificate.")
    args = parser.parse_args()
    if args.rows == 4 and args.tags == 3:
        parser.error("Use at most two tags for the four-row model.")
    data = check_packets(args.rows, args.tags)
    encoded = json.dumps(data, ensure_ascii=True, indent=2) + "\n"
    path = Path(__file__).with_name(f"anchored_packets_{args.rows}x{args.tags}.json")
    if args.check:
        if path.read_bytes() != encoded.encode("ascii"):
            raise ValueError(f"certificate differs: {path}")
    else:
        path.write_bytes(encoded.encode("ascii"))
    print(encoded, end="")


if __name__ == "__main__":
    main()
