#!/usr/bin/env python3
"""Independent audit of the factor lex leaders appended to the n=16 555 CNF.

This file deliberately does not import ``add_symmetry_n16_555.py``. It rebuilds
the edge numbering, residual vertex group, selected factor actions, and the
lexicographic comparator clauses from the mathematical specification.
"""

from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter
from pathlib import Path


N = 16
SUPPORTED_BASE_HEADERS = {(1800, 163294)}
LEX_AUXILIARY_VARIABLES = 757
LEX_CLAUSES = 4542

# Each root-colour class is split into neighbours and non-neighbours of root 0.
CELLS = (
    ((1, 2), (7, 8, 9)),
    ((3, 4), (10, 11, 12)),
    ((5, 6), (13, 14, 15)),
)


def build_edge_map() -> dict[tuple[int, int], int]:
    """Reproduce the C++ j-major edge-variable allocation by enumeration."""
    result: dict[tuple[int, int], int] = {}
    variable = 1
    for high in range(1, N):
        for low in range(high):
            result[(low, high)] = variable
            variable += 1
    assert variable == 121
    return result


EDGE = build_edge_map()


def edge_variable(a: int, b: int) -> int:
    if a == b:
        raise ValueError("a loop has no edge variable")
    return EDGE[tuple(sorted((a, b)))]


CLASS_OF = {
    vertex: class_index
    for class_index, class_cells in enumerate(CELLS)
    for cell in class_cells
    for vertex in cell
}

# This is the order specified for the projected adjacency vector.  Root edges
# and within-root-colour-class edges are fixed in the base normalized formula.
FREE_EDGES = tuple(
    (a, b)
    for a in range(1, N)
    for b in range(a + 1, N)
    if CLASS_OF[a] != CLASS_OF[b]
)


def make_action(
    class_image: tuple[int, int, int],
    pair_images: tuple[tuple[int, int], ...],
    triple_images: tuple[tuple[int, int, int], ...],
) -> tuple[int, ...]:
    """Map each source class/cell position to the requested target position."""
    action = list(range(N))
    for source_class in range(3):
        target_class = class_image[source_class]
        for cell_index, position_image in enumerate(
            (pair_images[source_class], triple_images[source_class])
        ):
            source_cell = CELLS[source_class][cell_index]
            target_cell = CELLS[target_class][cell_index]
            for source_position, target_position in enumerate(position_image):
                action[source_cell[source_position]] = target_cell[target_position]
    if sorted(action) != list(range(N)):
        raise ValueError("constructed action is not a permutation")
    return tuple(action)


def enumerate_full_group() -> set[tuple[int, ...]]:
    pair_group = tuple(itertools.permutations(range(2)))
    triple_group = tuple(itertools.permutations(range(3)))
    result = {
        make_action(class_image, pair_images, triple_images)
        for class_image in itertools.permutations(range(3))
        for pair_images in itertools.product(pair_group, repeat=3)
        for triple_images in itertools.product(triple_group, repeat=3)
    }
    return result


def enumerate_factor_actions() -> list[tuple[int, ...]]:
    id2 = (0, 1)
    id3 = (0, 1, 2)
    id_classes = (0, 1, 2)
    result: set[tuple[int, ...]] = set()

    for class_index in range(3):
        pair_images = [id2, id2, id2]
        pair_images[class_index] = (1, 0)
        result.add(make_action(id_classes, tuple(pair_images), (id3,) * 3))

        for nonidentity in itertools.permutations(range(3)):
            if nonidentity == id3:
                continue
            triple_images = [id3, id3, id3]
            triple_images[class_index] = nonidentity
            result.add(make_action(id_classes, (id2,) * 3, tuple(triple_images)))

    for nonidentity in itertools.permutations(range(3)):
        if nonidentity != id_classes:
            result.add(make_action(nonidentity, (id2,) * 3, (id3,) * 3))

    return sorted(result)


def comparator_pairs(action: tuple[int, ...]) -> list[tuple[int, int]]:
    pairs: list[tuple[int, int]] = []
    for a, b in FREE_EDGES:
        left = edge_variable(a, b)
        right = edge_variable(action[a], action[b])
        # Equal coordinates are tautologically equal and can be omitted without
        # changing the first unequal coordinate.
        if left != right:
            pairs.append((left, right))
    if not pairs:
        raise ValueError("a selected nonidentity action fixes every free edge")
    return pairs


def encode_comparator(
    pairs: list[tuple[int, int]], next_variable: int
) -> tuple[list[tuple[int, ...]], int]:
    """Independently encode left <=lex right, using false before true."""
    clauses: list[tuple[int, ...]] = []
    equal_prefix: int | None = None
    for position, (left, right) in enumerate(pairs):
        if equal_prefix is None:
            clauses.append((-left, right))
        else:
            clauses.append((-equal_prefix, -left, right))

        if position == len(pairs) - 1:
            continue

        new_equal_prefix = next_variable
        next_variable += 1
        if equal_prefix is None:
            # new_equal_prefix <-> (left == right)
            clauses.extend(
                [
                    (-new_equal_prefix, -left, right),
                    (-new_equal_prefix, left, -right),
                    (new_equal_prefix, left, right),
                    (new_equal_prefix, -left, -right),
                ]
            )
        else:
            # new_equal_prefix <-> equal_prefix and (left == right)
            clauses.extend(
                [
                    (-new_equal_prefix, equal_prefix),
                    (-new_equal_prefix, -left, right),
                    (-new_equal_prefix, left, -right),
                    (-equal_prefix, left, right, new_equal_prefix),
                    (-equal_prefix, -left, -right, new_equal_prefix),
                ]
            )
        equal_prefix = new_equal_prefix
    return clauses, next_variable


def clause_holds(clause: tuple[int, ...], assignment: dict[int, bool]) -> bool:
    return any(assignment[abs(literal)] == (literal > 0) for literal in clause)


def truth_table_audit() -> dict[str, int | bool]:
    """Exhaustively test the gates and whole comparators on independent bits."""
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

    assignments_checked = 0
    # Test complete comparators of widths 1..5.  Left and right coordinates use
    # independent variables; substituting permuted/repeated graph variables
    # preserves this proven equivalence.
    for width in range(1, 6):
        pairs = [(index + 1, width + index + 1) for index in range(width)]
        clauses, following = encode_comparator(pairs, 2 * width + 1)
        auxiliary_variables = list(range(2 * width + 1, following))
        for bits in itertools.product((False, True), repeat=2 * width):
            fixed = {index + 1: value for index, value in enumerate(bits)}
            left_bits = bits[:width]
            right_bits = bits[width:]
            expected = left_bits <= right_bits
            extendable = False
            for auxiliary_bits in itertools.product(
                (False, True), repeat=len(auxiliary_variables)
            ):
                assignment = dict(fixed)
                assignment.update(zip(auxiliary_variables, auxiliary_bits))
                if all(clause_holds(clause, assignment) for clause in clauses):
                    extendable = True
                    break
            assignments_checked += 1
            if extendable != expected:
                raise AssertionError(
                    f"width-{width} comparator truth table failed: "
                    f"left={left_bits}, right={right_bits}"
                )
    return {
        "first_prefix_gate_complete": True,
        "later_prefix_gate_complete": True,
        "whole_comparator_assignments_checked": assignments_checked,
    }


def read_dimacs(path: Path) -> tuple[int, int, list[tuple[int, ...]], int]:
    variables = clauses_declared = None
    clauses: list[tuple[int, ...]] = []
    header_count = 0
    with path.open() as stream:
        for line_number, raw_line in enumerate(stream, 1):
            line = raw_line.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("p"):
                fields = line.split()
                if len(fields) != 4 or fields[:2] != ["p", "cnf"]:
                    raise ValueError(f"{path}:{line_number}: malformed header")
                variables, clauses_declared = map(int, fields[2:])
                header_count += 1
                continue
            fields = [int(field) for field in line.split()]
            if not fields or fields[-1] != 0 or 0 in fields[:-1]:
                raise ValueError(f"{path}:{line_number}: malformed clause")
            clauses.append(tuple(fields[:-1]))
    if header_count != 1 or variables is None or clauses_declared is None:
        raise ValueError(f"{path}: expected exactly one DIMACS header")
    if len(clauses) != clauses_declared:
        raise ValueError(
            f"{path}: header declares {clauses_declared}, parsed {len(clauses)}"
        )
    maximum = max((abs(literal) for clause in clauses for literal in clause), default=0)
    if maximum > variables:
        raise ValueError(f"{path}: literal {maximum} exceeds header variable bound")
    return variables, clauses_declared, clauses, maximum


def audit(base_path: Path, augmented_path: Path) -> dict[str, object]:
    identity = tuple(range(N))
    full_group = enumerate_full_group()
    factor_actions = enumerate_factor_actions()
    if len(full_group) != 10368 or identity not in full_group:
        raise AssertionError("residual group enumeration is incomplete")
    if len(factor_actions) != 23 or identity in factor_actions:
        raise AssertionError("factor action enumeration is wrong")
    if not set(factor_actions) <= full_group:
        raise AssertionError("a factor action is outside the residual group")

    free_edge_set = set(FREE_EDGES)
    if len(FREE_EDGES) != 75 or len({edge_variable(*e) for e in FREE_EDGES}) != 75:
        raise AssertionError("free-edge projection is not a 75-coordinate vector")
    expected_free_set = {
        (a, b)
        for a in range(1, N)
        for b in range(a + 1, N)
        if CLASS_OF[a] != CLASS_OF[b]
    }
    if free_edge_set != expected_free_set:
        raise AssertionError("free-edge set is not exactly the cross-class edges")
    for action in full_group:
        image = {tuple(sorted((action[a], action[b]))) for a, b in FREE_EDGES}
        if image != free_edge_set:
            raise AssertionError("residual group does not preserve free edges")

    base_variables, base_count, base_clauses, base_maximum = read_dimacs(base_path)
    if (base_variables, base_count) not in SUPPORTED_BASE_HEADERS:
        raise AssertionError(
            f"unsupported base DIMACS header: variables={base_variables}, "
            f"clauses={base_count}"
        )
    expected_variables = base_variables + LEX_AUXILIARY_VARIABLES
    expected_count = base_count + LEX_CLAUSES

    expected_appendix: list[tuple[int, ...]] = []
    next_variable = base_variables + 1
    compared_widths: list[int] = []
    for action in factor_actions:
        pairs = comparator_pairs(action)
        compared_widths.append(len(pairs))
        emitted, next_variable = encode_comparator(pairs, next_variable)
        expected_appendix.extend(emitted)

    variables, count, clauses, maximum = read_dimacs(augmented_path)
    if (variables, count) != (expected_variables, expected_count):
        raise AssertionError("unexpected augmented DIMACS header")
    if next_variable - 1 != expected_variables:
        raise AssertionError("independent auxiliary-variable count disagrees")
    if len(expected_appendix) != LEX_CLAUSES:
        raise AssertionError("independent appended-clause count disagrees")
    if clauses[: len(base_clauses)] != base_clauses:
        raise AssertionError("base clauses were not retained in exact sequence")
    if clauses[len(base_clauses) :] != expected_appendix:
        raise AssertionError("appended clauses differ from independent reconstruction")
    if Counter(clauses) != Counter(base_clauses) + Counter(expected_appendix):
        raise AssertionError("augmented clause multiset is not exact")
    used_new_variables = {
        abs(literal)
        for clause in expected_appendix
        for literal in clause
        if abs(literal) > base_variables
    }
    if used_new_variables != set(range(base_variables + 1, expected_variables + 1)):
        raise AssertionError("new auxiliary variables are not exactly the declared range")

    truth_tables = truth_table_audit()
    return {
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
            "all_edges": len(EDGE),
            "free_cross_class_edges": len(FREE_EDGES),
            "free_edge_action_bijective_for_all_group_elements": True,
        },
        "group": {
            "order": len(full_group),
            "selected_nonidentity_factor_actions": len(factor_actions),
            "selected_actions_inside_group": True,
            "orbit_non_elimination": (
                "the lexicographically least member of each finite full-group orbit "
                "satisfies every selected group inequality"
            ),
        },
        "comparators": {
            "width_min": min(compared_widths),
            "width_max": max(compared_widths),
            "auxiliary_variables": LEX_AUXILIARY_VARIABLES,
            "appended_clauses": LEX_CLAUSES,
            **truth_tables,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--augmented", type=Path, required=True)
    arguments = parser.parse_args()
    print(json.dumps(audit(arguments.base, arguments.augmented), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
