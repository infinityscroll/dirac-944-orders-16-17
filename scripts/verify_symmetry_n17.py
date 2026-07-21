#!/usr/bin/env python3
"""Independent audit of generic root-partition generator lex leaders.

This verifier does not import ``add_symmetry_n17.py``. It reconstructs the
edge coordinates, residual group, generator actions, comparator encoding, and
augmented DIMACS from the group specification.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path


def parse_partition(text: str) -> tuple[int, int, int]:
    values = tuple(int(field) for field in text.split(","))
    if len(values) != 3 or tuple(sorted(values, reverse=True)) != values:
        raise ValueError("partition must have three nonincreasing entries")
    return values  # type: ignore[return-value]


def root_classes(order: int, sizes: tuple[int, int, int]) -> tuple[tuple[int, ...], ...]:
    pairs = ((1, 2), (3, 4), (5, 6))
    following = 7
    result: list[tuple[int, ...]] = []
    for pair, size in zip(pairs, sizes):
        tail = tuple(range(following, following + size - 2))
        following += size - 2
        result.append(pair + tail)
    if following != order:
        raise ValueError("partition does not sum to order-1")
    return tuple(result)


def edge_map(order: int) -> dict[tuple[int, int], int]:
    result: dict[tuple[int, int], int] = {}
    following = 1
    for high in range(1, order):
        for low in range(high):
            result[(low, high)] = following
            following += 1
    if following - 1 != order * (order - 1) // 2:
        raise AssertionError("edge allocation mismatch")
    return result


def class_block_images(classes: tuple[tuple[int, ...], ...]) -> list[tuple[int, ...]]:
    by_size: dict[int, list[int]] = defaultdict(list)
    for index, cls in enumerate(classes):
        by_size[len(cls)].append(index)
    blocks = list(by_size.values())
    result: list[tuple[int, ...]] = []
    for block_permutations in itertools.product(
        *(tuple(itertools.permutations(range(len(block)))) for block in blocks)
    ):
        image = list(range(3))
        for block, permutation in zip(blocks, block_permutations):
            for source_position, target_position in enumerate(permutation):
                image[block[source_position]] = block[target_position]
        result.append(tuple(image))
    return result


def make_action(
    order: int,
    classes: tuple[tuple[int, ...], ...],
    class_image: tuple[int, ...],
    pair_images: tuple[tuple[int, int], ...],
    tail_images: tuple[tuple[int, ...], ...],
) -> tuple[int, ...]:
    action = list(range(order))
    for source_index, source_class in enumerate(classes):
        target_class = classes[class_image[source_index]]
        for source_position, target_position in enumerate(pair_images[source_index]):
            action[source_class[source_position]] = target_class[target_position]
        for source_position, target_position in enumerate(tail_images[source_index]):
            action[source_class[source_position + 2]] = target_class[target_position + 2]
    if sorted(action) != list(range(order)):
        raise AssertionError("action construction did not produce a permutation")
    return tuple(action)


def full_group(
    order: int, classes: tuple[tuple[int, ...], ...]
) -> set[tuple[int, ...]]:
    pair_group = tuple(itertools.permutations(range(2)))
    local_groups = [
        tuple(
            (pair_image, tail_image)
            for pair_image in pair_group
            for tail_image in itertools.permutations(range(len(cls) - 2))
        )
        for cls in classes
    ]
    result: set[tuple[int, ...]] = set()
    for class_image in class_block_images(classes):
        for local_actions in itertools.product(*local_groups):
            result.add(
                make_action(
                    order,
                    classes,
                    class_image,
                    tuple(item[0] for item in local_actions),
                    tuple(item[1] for item in local_actions),
                )
            )
    expected_order = math.prod(
        2 * math.factorial(len(cls) - 2) for cls in classes
    )
    multiplicities = Counter(map(len, classes))
    expected_order *= math.prod(math.factorial(value) for value in multiplicities.values())
    if len(result) != expected_order:
        raise AssertionError(
            f"full group has {len(result)} actions, expected {expected_order}"
        )
    return result


def transposition(order: int, left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    if len(left) != len(right):
        raise ValueError("supports have unequal size")
    action = list(range(order))
    for a, b in zip(left, right):
        action[a], action[b] = b, a
    if sorted(action) != list(range(order)):
        raise AssertionError("transposition action is not a permutation")
    return tuple(action)


def generator_actions(
    order: int, classes: tuple[tuple[int, ...], ...]
) -> list[tuple[int, ...]]:
    # Independent standard generators: one transposition for each neighbour
    # pair, adjacent transpositions in each tail, and adjacent equal-class swaps.
    result: list[tuple[int, ...]] = []
    for cls in classes:
        result.append(transposition(order, (cls[0],), (cls[1],)))
        tail = cls[2:]
        for position in range(len(tail) - 1):
            result.append(
                transposition(order, (tail[position],), (tail[position + 1],))
            )
    for index in range(2):
        if len(classes[index]) == len(classes[index + 1]):
            result.append(transposition(order, classes[index], classes[index + 1]))
    if len(set(result)) != len(result) or tuple(range(order)) in result:
        raise AssertionError("generator action list is not unique/nonidentity")
    return result


def generated_closure(
    order: int, generators: list[tuple[int, ...]]
) -> set[tuple[int, ...]]:
    identity = tuple(range(order))
    result = {identity}
    frontier = [identity]
    while frontier:
        current = frontier.pop()
        for generator in generators:
            # generator after current
            product = tuple(generator[current[vertex]] for vertex in range(order))
            if product not in result:
                result.add(product)
                frontier.append(product)
    return result


def comparator_pairs(
    coordinates: tuple[tuple[int, int], ...],
    action: tuple[int, ...],
    edges: dict[tuple[int, int], int],
) -> list[tuple[int, int]]:
    result: list[tuple[int, int]] = []
    for a, b in coordinates:
        left = edges[(a, b)]
        right = edges[tuple(sorted((action[a], action[b])))]
        if left != right:
            result.append((left, right))
    if not result:
        raise AssertionError("nonidentity generator fixes every free coordinate")
    return result


def encode_comparator(
    pairs: list[tuple[int, int]], following: int
) -> tuple[list[tuple[int, ...]], int]:
    clauses: list[tuple[int, ...]] = []
    equal_prefix: int | None = None
    for position, (left, right) in enumerate(pairs):
        clauses.append(
            (-left, right)
            if equal_prefix is None
            else (-equal_prefix, -left, right)
        )
        if position == len(pairs) - 1:
            continue
        new_prefix = following
        following += 1
        if equal_prefix is None:
            clauses.extend(
                [
                    (-new_prefix, -left, right),
                    (-new_prefix, left, -right),
                    (new_prefix, left, right),
                    (new_prefix, -left, -right),
                ]
            )
        else:
            clauses.extend(
                [
                    (-new_prefix, equal_prefix),
                    (-new_prefix, -left, right),
                    (-new_prefix, left, -right),
                    (-equal_prefix, left, right, new_prefix),
                    (-equal_prefix, -left, -right, new_prefix),
                ]
            )
        equal_prefix = new_prefix
    return clauses, following


def clause_holds(clause: tuple[int, ...], assignment: dict[int, bool]) -> bool:
    return any(assignment[abs(literal)] == (literal > 0) for literal in clause)


def truth_table_audit() -> int:
    first_gate = (
        (-5, -1, 2),
        (-5, 1, -2),
        (5, 1, 2),
        (5, -1, -2),
    )
    for left, right, output in itertools.product((False, True), repeat=3):
        assignment = {1: left, 2: right, 5: output}
        sat = all(clause_holds(clause, assignment) for clause in first_gate)
        if sat != (output == (left == right)):
            raise AssertionError("first prefix gate truth table failed")
    later_gate = (
        (-6, 5),
        (-6, -1, 2),
        (-6, 1, -2),
        (-5, 1, 2, 6),
        (-5, -1, -2, 6),
    )
    for prefix, left, right, output in itertools.product((False, True), repeat=4):
        assignment = {1: left, 2: right, 5: prefix, 6: output}
        sat = all(clause_holds(clause, assignment) for clause in later_gate)
        if sat != (output == (prefix and left == right)):
            raise AssertionError("later prefix gate truth table failed")

    checked = 0
    for width in range(1, 6):
        pairs = [(index + 1, width + index + 1) for index in range(width)]
        clauses, following = encode_comparator(pairs, 2 * width + 1)
        auxiliary = list(range(2 * width + 1, following))
        for bits in itertools.product((False, True), repeat=2 * width):
            assignment = {index + 1: value for index, value in enumerate(bits)}
            expected = bits[:width] <= bits[width:]
            extendable = False
            for extension in itertools.product((False, True), repeat=len(auxiliary)):
                candidate = dict(assignment)
                candidate.update(zip(auxiliary, extension))
                if all(clause_holds(clause, candidate) for clause in clauses):
                    extendable = True
                    break
            checked += 1
            if extendable != expected:
                raise AssertionError("complete comparator truth table failed")
    return checked


def read_dimacs(path: Path) -> tuple[int, int, list[tuple[int, ...]], int]:
    variables = declared_count = None
    header_count = 0
    clauses: list[tuple[int, ...]] = []
    with path.open() as stream:
        for line_number, raw_line in enumerate(stream, 1):
            line = raw_line.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("p"):
                fields = line.split()
                if len(fields) != 4 or fields[:2] != ["p", "cnf"]:
                    raise ValueError(f"{path}:{line_number}: malformed header")
                variables, declared_count = map(int, fields[2:])
                header_count += 1
                continue
            fields = [int(field) for field in line.split()]
            if not fields or fields[-1] != 0 or 0 in fields[:-1]:
                raise ValueError(f"{path}:{line_number}: malformed clause")
            clauses.append(tuple(fields[:-1]))
    if header_count != 1 or variables is None or declared_count is None:
        raise ValueError(f"{path}: expected exactly one DIMACS header")
    if len(clauses) != declared_count:
        raise ValueError(f"{path}: header says {declared_count}, parsed {len(clauses)}")
    maximum = max(abs(literal) for clause in clauses for literal in clause)
    if maximum > variables:
        raise ValueError(f"{path}: maximum literal exceeds variable bound")
    return variables, declared_count, clauses, maximum


def audit(
    order: int,
    sizes: tuple[int, int, int],
    base_path: Path,
    augmented_path: Path,
) -> dict[str, object]:
    classes = root_classes(order, sizes)
    edges = edge_map(order)
    class_of = {
        vertex: class_index
        for class_index, cls in enumerate(classes)
        for vertex in cls
    }
    coordinates = tuple(
        (a, b)
        for a in range(1, order)
        for b in range(a + 1, order)
        if class_of[a] != class_of[b]
    )
    expected_coordinate_count = sum(
        len(classes[left]) * len(classes[right])
        for left, right in itertools.combinations(range(3), 2)
    )
    if len(coordinates) != expected_coordinate_count:
        raise AssertionError("free-coordinate count mismatch")

    group = full_group(order, classes)
    generators = generator_actions(order, classes)
    if not set(generators) <= group:
        raise AssertionError("a selected generator lies outside the residual group")
    closure = generated_closure(order, generators)
    if closure != group:
        raise AssertionError(
            f"selected actions generate {len(closure)} of {len(group)} group elements"
        )
    coordinate_set = set(coordinates)
    for action in group:
        image = {
            tuple(sorted((action[a], action[b]))) for a, b in coordinates
        }
        if image != coordinate_set:
            raise AssertionError("group action does not preserve free coordinates")

    base_variables, base_count, base_clauses, base_maximum = read_dimacs(base_path)
    expected_appendix: list[tuple[int, ...]] = []
    following = base_variables + 1
    widths: list[int] = []
    for action in generators:
        pairs = comparator_pairs(coordinates, action, edges)
        widths.append(len(pairs))
        emitted, following = encode_comparator(pairs, following)
        expected_appendix.extend(emitted)

    variables, count, clauses, maximum = read_dimacs(augmented_path)
    expected_variables = following - 1
    expected_count = base_count + len(expected_appendix)
    if (variables, count) != (expected_variables, expected_count):
        raise AssertionError("augmented DIMACS header mismatch")
    if clauses[: len(base_clauses)] != base_clauses:
        raise AssertionError("base clause sequence changed")
    if clauses[len(base_clauses) :] != expected_appendix:
        raise AssertionError("appended clause sequence mismatch")
    if Counter(clauses) != Counter(base_clauses) + Counter(expected_appendix):
        raise AssertionError("augmented clause multiset mismatch")
    used_new = {
        abs(literal)
        for clause in expected_appendix
        for literal in clause
        if abs(literal) > base_variables
    }
    if used_new != set(range(base_variables + 1, expected_variables + 1)):
        raise AssertionError("new auxiliary-variable range mismatch")

    checked_assignments = truth_table_audit()
    return {
        "order": order,
        "partition": list(sizes),
        "base": {
            "variables": base_variables,
            "clauses": base_count,
            "maximum_literal": base_maximum,
        },
        "augmented": {
            "variables": variables,
            "clauses": count,
            "maximum_literal": maximum,
            "clause_sequence_exact": True,
            "clause_multiset_exact": True,
        },
        "edge_map": {
            "all_edges": len(edges),
            "free_cross_class_edges": len(coordinates),
            "full_group_action_bijective": True,
        },
        "group": {
            "order": len(group),
            "selected_generators": len(generators),
            "generated_closure_order": len(closure),
            "selected_actions_inside_group": True,
            "orbit_non_elimination": (
                "a full-orbit lex minimum satisfies every selected generator inequality"
            ),
        },
        "comparators": {
            "width_min": min(widths),
            "width_max": max(widths),
            "auxiliary_variables": expected_variables - base_variables,
            "appended_clauses": len(expected_appendix),
            "prefix_gate_truth_tables_complete": True,
            "whole_comparator_assignments_checked": checked_assignments,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--order", type=int, required=True)
    parser.add_argument("--partition", required=True)
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--augmented", type=Path, required=True)
    arguments = parser.parse_args()
    print(
        json.dumps(
            audit(
                arguments.order,
                parse_partition(arguments.partition),
                arguments.base,
                arguments.augmented,
            ),
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
