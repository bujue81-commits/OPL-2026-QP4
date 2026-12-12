#!/usr/bin/env python3
"""Render kernel-checkable Lean proofs from the terminal level-four certificate."""

from argparse import ArgumentParser
import json
from pathlib import Path


OUTPUTS = Path(__file__).resolve().parent
CERTIFICATE = OUTPUTS / "certificates" / "terminal_level4.json"
LEAN_FILE = OUTPUTS / "FiniteCover.lean"
BEGIN = "-- BEGIN GENERATED CERTIFICATES\n"
END = "-- END GENERATED CERTIFICATES\n"
SOURCE_RULE = {
    ("2.24", "AE"): "kihara224",
    ("2.25", "E"): "kihara225",
    ("4.2(2)", "EEI"): "kihara422a",
    ("4.2(2)", "EIE"): "kihara422b",
    ("4.2(3)", "FI"): "kihara423",
    ("4.2(4)", "AEA"): "kihara424",
    ("4.2(5)", "IF"): "kihara425",
    ("4.3", "EAE"): "kihara43",
    ("4.6", "AFA"): "kihara46",
    ("4.7", "AF"): "kihara47",
}
GROUPS = (
    ("m", "Sigma4", "sigma_many", "sigmaMany", "sigma"),
    ("m", "Pi4", "pi_many", "piMany", "pi"),
    ("dm", "Sigma4", "sigma_di", "sigmaDi", "sigma"),
)
MODE = {"m": ".many", "dm": ".di"}


def word(pattern):
    return "[" + ", ".join(f".{letter.lower()}" for letter in pattern) + "]"


def edge_term(edge):
    """Translate the edge's rule and context to a Lean proof expression."""
    source, _, _, rule = edge
    name, *args = rule
    if name == "expand":
        index, = args
        primitive = f"diStep (.expand{source[index]} {word(source[index + 1:])})"
        lift = f"Derives.prefix {word(source[:index])} ({primitive})"
    elif name == "insert":
        index, letter = args
        primitive = f"diStep (.insert .{letter.lower()} {word(source[index:])})"
        lift = f"Derives.prefix {word(source[:index])} ({primitive})"
    elif name == "duplicate-then-insert":
        index, letter = args
        old = source[index].lower()
        primitive = f"insertInside (q := .{old}) (r := .{letter.lower()}) {word(source[index + 1:])}"
        lift = f"Derives.prefix {word(source[:index])} ({primitive})"
    elif name.startswith("source"):
        reference, prefix, base, _ = args
        primitive = f"Derives.primitive (.{SOURCE_RULE[reference, base]})"
        if name == "source-dual":
            primitive = f"Derives.dual ({primitive})"
        lift = f"Derives.prefix {word(prefix)} ({primitive})"
    elif name == "row-repetition":
        index, left, right = args
        primitive = (
            f"repeatAt Primitive.repeat{source[index]} {str(left).lower()} "
            f"{str(right).lower()} {word(source[index + 1:])}"
        )
        lift = f"Derives.prefix {word(source[:index])} ({primitive})"
    elif name == "finite-conjunction":
        prefix, suffix = args
        primitive = f"Derives.primitive (.finiteConjunction {word(suffix)} (by decide))"
        lift = f"Derives.prefix {word(prefix)} ({primitive})"
    elif name in ("prefix-test", "prefix-test-dual"):
        prefix, = args
        primitive = "Derives.primitive .terminalA"
        if name == "prefix-test-dual":
            primitive = f"Derives.dual ({primitive})"
        lift = f"Derives.prefix {word(prefix)} ({primitive})"
    else:
        raise ValueError(f"unsupported edge rule {name}")
    return f"normalized ({lift})"


def edge_declaration(index, edge, name_prefix="coverEdge"):
    source, target, relation, _ = edge
    return (
        f"private theorem {name_prefix}{index} : Derives {MODE[relation]} "
        f"{word(source)} {word(target)} :=\n"
        f"  {edge_term(edge)}"
    )


def path_term(edges, path, relation, source, name_prefix="coverEdge"):
    """Compose named edge proofs; all endpoint checks are replayed in Lean."""
    if not path:
        return f"Derives.refl {MODE[relation]} {word(source)}"
    terms = []
    for index in path:
        term = f"{name_prefix}{index}"
        if relation == "m" and edges[index][2] == "dm":
            term = f"(Derives.relax {term})"
        terms.append(term)
    result = terms[-1]
    for term in reversed(terms[:-1]):
        result = f"(Derives.trans {term} {result})"
    return result


def emit_group(edges, groups, relation, prefix, stem, side):
    reps = [group["representative"] for group in groups]
    result = [
        f"def {stem}Reps : List Pattern :=\n  [" + ",\n   ".join(map(word, reps)) + "]",
        f"theorem {prefix}_reps_count : {stem}Reps.length = {len(reps)} := by decide",
        f"theorem {prefix}_reps_distinct : {stem}Reps.Nodup := by decide",
        f"set_option maxRecDepth 4096 in\n"
        f"theorem {prefix}_reps_in_forms (r : Pattern) (hr : r ∈ {stem}Reps) :\n"
        f"    r ∈ forms .{side} := by\n"
        f"  have h : {stem}Reps.all (fun p => (forms .{side}).contains p) = true := by decide\n"
        f"  exact List.contains_iff_mem.mp (List.all_eq_true.mp h r hr)",
        f"private def {stem}Entries : List (Entry {MODE[relation]}) :=\n  [",
    ]
    rows = []
    for group in groups:
        rep = group["representative"]
        for pattern, paths in group["members"].items():
            forward = path_term(edges, paths["to_representative"], relation, pattern)
            backward = path_term(edges, paths["from_representative"], relation, rep)
            rows.append(f"    ⟨{word(pattern)}, {word(rep)},\n      {forward},\n      {backward}⟩")
    result.append(",\n".join(rows) + "\n  ]")
    result.append(
        f"set_option maxRecDepth 4096 in\nset_option maxHeartbeats 2000000 in\n"
        f"theorem {prefix}_cover (p : Pattern) (h : p ∈ forms .{side}) :\n"
        f"    ∃ r ∈ {stem}Reps, Derives {MODE[relation]} p r ∧ Derives {MODE[relation]} r p :=\n"
        f"  cover_of_entries {MODE[relation]} .{side} {stem}Reps {stem}Entries "
        f"(by decide) (by decide) p h"
    )
    result.append(
        f"theorem {prefix}_cover_full (p : Pattern) (hl : level p = 4) "
        f"(hs : side p = some .{side}) :\n"
        f"    ∃ r ∈ {stem}Reps, Derives {MODE[relation]} p r ∧ Derives {MODE[relation]} r p :=\n"
        f"  cover_full {prefix}_cover p hl hs"
    )
    return "\n\n".join(result)


def emit(certificate):
    edges = certificate["edges"]
    groups = certificate["groups"]
    used = {
        index
        for relation, section, *_ in GROUPS
        for group in groups[relation][section]
        for paths in group["members"].values()
        for path in paths.values()
        for index in path
    }
    blocks = [edge_declaration(index, edges[index]) for index in sorted(used)]
    blocks.extend(
        emit_group(edges, groups[relation][section], relation, prefix, stem, side)
        for relation, section, prefix, stem, side in GROUPS
    )
    return "\n\n".join(blocks) + "\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Compare the generated region without writing.")
    args = parser.parse_args()
    certificate = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    source = LEAN_FILE.read_text(encoding="utf-8")
    before, rest = source.split(BEGIN)
    _, after = rest.split(END)
    generated = before + BEGIN + emit(certificate) + END + after
    if args.check:
        if generated != source:
            raise SystemExit(f"stale generated certificate region in {LEAN_FILE}")
    else:
        LEAN_FILE.write_text(generated, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
