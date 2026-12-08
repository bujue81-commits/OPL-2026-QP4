#!/usr/bin/env python3
"""Enumerate quantifier patterns and certify positive reduction paths."""

from argparse import ArgumentParser
from collections import deque
from itertools import product
import json
from pathlib import Path


# E = exists, A = forall, I = infinitely many, F = cofinitely many.
TOKENS = "EAIF"
ORDINARY = "EA"
EXPANSION = {"E": "E", "A": "A", "I": "AE", "F": "EA"}
INFINITE = {"E": "I", "A": "F"}
DUAL = str.maketrans("EAIF", "AEFI")
PROFILES = ("source", "repetition", "conjunction", "terminal", "delayed")

# Rule name, relation, source, target. Every rule can be prefixed,
# and every di-reduction can also be applied to the duals.
SOURCE_RULES = (
    ("2.24", "m", "AE", "I"),
    ("2.25", "dm", "E", "I"),
    ("4.2(2)", "m", "EEI", "EAE"),
    ("4.2(2)", "m", "EIE", "EAE"),
    ("4.2(3)", "m", "FI", "FAE"),
    ("4.2(4)", "m", "AEA", "IEA"),
    ("4.2(5)", "m", "IF", "IA"),
    ("4.3", "dm", "EAE", "EFE"),
    ("4.6", "m", "AFA", "IFA"),
    ("4.7", "m", "AF", "IF"),
)


def normalize(pattern):
    """Collapse adjacent equal ordinary quantifiers."""
    letters = []
    for letter in pattern:
        if not letters or letters[-1] != letter or letter not in ORDINARY:
            letters.append(letter)
    return "".join(letters)


def arithmetical_class(pattern):
    """Return the initial ordinary sign and the number of alternating blocks."""
    expanded = "".join(EXPANSION[letter] for letter in pattern)
    return expanded[:1], len(normalize(expanded))


def recursive_class(pattern):
    """Independent implementation of Kihara's Definition 2.6."""
    sign, level = "", 0
    for letter in reversed(pattern):
        expansion = EXPANSION[letter]
        level += len(expansion) - (expansion[-1] == sign)
        sign = expansion[0]
    return sign, level


def words_of_length(length, alphabet):
    return ("".join(letters) for letters in product(alphabet, repeat=length))


def independent_enumeration(max_level):
    """Enumerate disjoint descriptions by occupied boundaries and run tokens."""
    patterns = {""}
    for level in range(1, max_level + 1):
        for initial in ORDINARY:
            alternating = (initial + initial.translate(DUAL)) * level
            runs = alternating[:level]
            for crossings in product((False, True), repeat=level - 1):
                boundaries = (False,) + crossings + (False,)
                possible_presence = [
                    (False, True) if boundaries[i] or boundaries[i + 1] else (True,)
                    for i in range(level)
                ]
                for presence in product(*possible_presence):
                    pattern = "".join(
                        (run if presence[i] else "")
                        + (INFINITE[run.translate(DUAL)] if boundaries[i + 1] else "")
                        for i, run in enumerate(runs)
                    )
                    require(pattern not in patterns, ("duplicate boundary code", pattern))
                    require(recursive_class(pattern) == (initial, level), pattern)
                    patterns.add(pattern)
    return patterns


def enumerate_patterns(max_level):
    """Exhaust all normalized patterns through the proven length bound."""
    patterns = {""}
    for length in range(1, 2 * max_level):
        for pattern in words_of_length(length, TOKENS):
            classification = arithmetical_class(pattern)
            require(classification == recursive_class(pattern), pattern)
            if normalize(pattern) == pattern and classification[1] <= max_level:
                patterns.add(pattern)
    require(patterns == independent_enumeration(max_level), "enumeration mismatch")
    return patterns


def add_edge(edges, patterns, source, target, relation, rule):
    source, target = normalize(source), normalize(target)
    if source in patterns and target in patterns and source != target:
        edges.add((source, target, relation, rule))


def absorption_edges(patterns):
    edges = set()
    for pattern in sorted(patterns):
        for index, letter in enumerate(pattern):
            if letter in "IF":
                expanded = pattern[:index] + EXPANSION[letter] + pattern[index + 1 :]
                add_edge(edges, patterns, pattern, expanded, "dm", ("expand", index))
        for index in range(len(pattern) + 1):
            for letter in TOKENS:
                inserted = pattern[:index] + letter + pattern[index:]
                add_edge(edges, patterns, pattern, inserted, "dm", ("insert", index, letter))
        for index, ordinary in enumerate(pattern):
            if ordinary in ORDINARY:
                for letter in TOKENS:
                    inserted = pattern[:index] + ordinary + letter + pattern[index:]
                    add_edge(
                        edges, patterns, pattern, inserted, "dm",
                        ("duplicate-then-insert", index, letter),
                    )
    return edges


def sourced_edges(patterns):
    edges = absorption_edges(patterns)
    for reference, relation, source, target in SOURCE_RULES:
        for prefix in sorted(patterns):
            add_edge(
                edges, patterns, prefix + source, prefix + target, relation,
                ("source", reference, prefix, source, target),
            )
            if relation == "dm":
                add_edge(
                    edges, patterns, prefix + source.translate(DUAL),
                    prefix + target.translate(DUAL), relation,
                    ("source-dual", reference, prefix, source, target),
                )
    return edges


def repetition_edges(patterns):
    edges = set()
    for pattern in sorted(patterns):
        for index, letter in enumerate(pattern):
            if letter in ORDINARY:
                for retain_left, retain_right in product((False, True), repeat=2):
                    block = letter * retain_left + INFINITE[letter] + letter * retain_right
                    target = pattern[:index] + block + pattern[index + 1 :]
                    add_edge(
                        edges, patterns, pattern, target, "dm",
                        ("row-repetition", index, retain_left, retain_right),
                    )
    return edges


def conjunction_edges(patterns):
    """Lift the general finite-conjunction reduction by a normalized prefix."""
    edges = set()
    for prefix in sorted(patterns):
        for suffix in sorted(patterns):
            if "I" not in suffix:
                add_edge(
                    edges, patterns, prefix + "A" + suffix, prefix + "I" + suffix, "m",
                    ("finite-conjunction", prefix, suffix),
                )
    return edges


def terminal_edges(patterns):
    """Lift the prefix-test di-reduction and its dual."""
    edges = set()
    for prefix in sorted(patterns):
        add_edge(edges, patterns, prefix + "A", prefix + "I", "dm", ("prefix-test", prefix))
        add_edge(edges, patterns, prefix + "E", prefix + "F", "dm", ("prefix-test-dual", prefix))
    return edges


def graph_reachability(vertices, edges, relation):
    """Return a BFS tree from each vertex, including a certificate edge index."""
    outgoing = {vertex: [] for vertex in vertices}
    for edge_index, (source, target, edge_relation, _) in enumerate(edges):
        if relation == "m" or edge_relation == "dm":
            outgoing[source].append((target, edge_index))

    trees = {}
    for start in vertices:
        tree = {start: None}
        queue = deque([start])
        while queue:
            source = queue.popleft()
            for target, edge_index in outgoing[source]:
                if target not in tree:
                    tree[target] = (source, edge_index)
                    queue.append(target)
        trees[start] = tree
    return trees


def path_to(tree, target):
    path = []
    while tree[target] is not None:
        target, edge_index = tree[target]
        path.append(edge_index)
    return path[::-1]


def components_for_class(vertices, trees):
    remaining = set(vertices)
    components = []
    while remaining:
        representative = min(remaining, key=lambda pattern: (len(pattern), pattern))
        members = sorted(
            pattern for pattern in remaining
            if pattern in trees[representative] and representative in trees[pattern]
        )
        remaining.difference_update(members)
        components.append({
            "representative": representative,
            "members": {
                member: {
                    "from_representative": path_to(trees[representative], member),
                    "to_representative": path_to(trees[member], representative),
                }
                for member in members
            },
        })
    return components


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def validate_paths(edges, groups):
    for relation, classes in groups.items():
        for components in classes.values():
            for component in components:
                representative = component["representative"]
                for member, paths in component["members"].items():
                    verify_path(edges, relation, representative, member, paths["from_representative"])
                    verify_path(edges, relation, member, representative, paths["to_representative"])


def verify_path(edges, relation, start, end, path):
    current = start
    for index in path:
        source, target, edge_relation, _ = edges[index]
        require(source == current, ("path discontinuity", start, end, index))
        require(relation == "m" or edge_relation == "dm", ("invalid relation", index))
        current = target
    require(current == end, ("invalid path endpoint", start, end, current))


def representative_reductions(edges, components, trees, relation):
    representatives = [component["representative"] for component in components]
    reductions = {}
    for source in representatives:
        reductions[source] = {}
        for target in representatives:
            if source != target and target in trees[source]:
                path = path_to(trees[source], target)
                verify_path(edges, relation, source, target, path)
                reductions[source][target] = path
    return reductions


def certificate(patterns, all_edges, profile, max_level):
    edges = sorted(all_edges)
    vertices = sorted(patterns)
    groups = {}
    reductions = {}
    for relation in ("m", "dm"):
        trees = graph_reachability(vertices, edges, relation)
        classes = {}
        reductions[relation] = {}
        for level in range(1, max_level + 1):
            for sign, name in (("E", "Sigma"), ("A", "Pi")):
                section = [pattern for pattern in vertices if arithmetical_class(pattern) == (sign, level)]
                name = f"{name}{level}"
                classes[name] = components_for_class(section, trees)
                reductions[relation][name] = representative_reductions(
                    edges, classes[name], trees, relation,
                )
        groups[relation] = classes
    validate_paths(edges, groups)
    validate_benchmarks(groups, max_level)
    return {
        "format_version": 1,
        "profile": profile,
        "max_level": max_level,
        "encoding": {"E": "exists", "A": "forall", "I": "exists_infinity", "F": "forall_infinity"},
        "edge_schema": ["source", "target", "relation", "rule"],
        "vertices": vertices,
        "edges": edges,
        "groups": groups,
        "representative_reductions": reductions,
    }


def validate_benchmarks(groups, max_level):
    """Check published lower-level classifications and the length-four census."""
    known = {
        "m": {"Sigma2": 3, "Pi2": 1, "Sigma3": 3, "Pi3": 5},
        "dm": {"Sigma3": 7, "Pi3": 7},
    }
    for relation, classes in known.items():
        for name, count in classes.items():
            if int(name[-1]) <= max_level:
                require(len(groups[relation][name]) == count, ("benchmark mismatch", relation, name))
    if max_level >= 4:
        for relation, classes in groups.items():
            for name in ("Sigma4", "Pi4"):
                covered = sum(len(component["members"]) for component in classes[name])
                require(covered == 61, ("fourth-level census mismatch", relation, name))
    for level in range(1, max_level + 1):
        sigma_groups = groups["dm"][f"Sigma{level}"]
        pi_groups = groups["dm"][f"Pi{level}"]
        dual_sigma = {frozenset(p.translate(DUAL) for p in c["members"]) for c in sigma_groups}
        native_pi = {frozenset(c["members"]) for c in pi_groups}
        require(dual_sigma == native_pi, ("dual partition mismatch", level))


def certificate_text(data):
    return json.dumps(data, ensure_ascii=True, separators=(",", ":")) + "\n"


def write_or_check(directory, data, check_only):
    path = directory / f"{data['profile']}_level{data['max_level']}.json"
    content = certificate_text(data)
    if check_only:
        require(path.read_bytes() == content.encode("ascii"), f"certificate differs: {path}")
    else:
        directory.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content.encode("ascii"))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-level", type=int, choices=range(1, 6), default=4)
    parser.add_argument("--profile", choices=("all", *PROFILES), default="all")
    parser.add_argument("--directory", type=Path, default=Path(__file__).with_name("certificates"))
    parser.add_argument("--check", action="store_true", help="Regenerate and compare without writing.")
    args = parser.parse_args()

    patterns = enumerate_patterns(args.max_level)
    edges = sourced_edges(patterns)
    print(f"{len(patterns)} normalized patterns, including the empty pattern")
    for profile in PROFILES:
        if profile == "repetition":
            edges.update(repetition_edges(patterns))
        if profile == "conjunction":
            edges.update(conjunction_edges(patterns))
        if profile == "terminal":
            edges.update(terminal_edges(patterns))
        if profile == "delayed":
            for prefix in patterns:
                add_edge(edges, patterns, prefix + "AFE", prefix + "II", "m",
                         ("delayed-positive", prefix))
        if args.profile not in ("all", profile):
            continue
        data = certificate(patterns, edges, profile, args.max_level)
        write_or_check(args.directory, data, args.check)
        counts = {
            relation: {section: len(components) for section, components in classes.items()}
            for relation, classes in data["groups"].items()
        }
        print(f"{profile}: {len(edges)} labeled edges, {json.dumps(counts)}")


if __name__ == "__main__":
    main()
