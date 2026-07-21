#!/usr/bin/env python3
"""Independent exact verifier for the base Dirac944 CNFs at general order.

The variable allocator and every clause family are reconstructed from the
mathematical specification.  This file does not import the search generator.
"""

from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path


Clause = tuple[int, ...]


def canonical_clause(literals: list[int] | tuple[int, ...]) -> Clause:
    if not literals or 0 in literals:
        raise ValueError("invalid empty/zero-containing clause")
    if len(set(literals)) != len(literals):
        raise ValueError(f"duplicate literal: {literals}")
    values = set(literals)
    if any(-literal in values for literal in values):
        raise ValueError(f"tautological clause: {literals}")
    return tuple(sorted(literals))


@dataclass
class Variables:
    order: int
    edge: dict[tuple[int, int], int]
    colour: dict[tuple[int, int, int], int]
    neighbour_colour: dict[tuple[int, int, int], int]
    side: dict[tuple[int, int], int]
    count: int

    @classmethod
    def allocate(cls, order: int) -> "Variables":
        if order < 8:
            raise ValueError("this encoding audit expects order at least eight")
        following = 1
        edge: dict[tuple[int, int], int] = {}
        colour: dict[tuple[int, int, int], int] = {}
        neighbour_colour: dict[tuple[int, int, int], int] = {}
        side: dict[tuple[int, int], int] = {}

        for high in range(1, order):
            for low in range(high):
                edge[(low, high)] = following
                following += 1
        for deleted in range(order):
            for vertex in range(order):
                if vertex == deleted:
                    continue
                for colour_name in range(3):
                    colour[(deleted, vertex, colour_name)] = following
                    following += 1
        for deleted in range(order):
            for vertex in range(order):
                if vertex == deleted:
                    continue
                for colour_name in range(3):
                    neighbour_colour[(deleted, vertex, colour_name)] = following
                    following += 1
        for centre in range(order):
            for vertex in range(order):
                if vertex != centre:
                    side[(centre, vertex)] = following
                    following += 1

        expected_count = (
            order * (order - 1) // 2
            + 6 * order * (order - 1)
            + order * (order - 1)
        )
        if following - 1 != expected_count:
            raise AssertionError("variable allocation count mismatch")
        return cls(order, edge, colour, neighbour_colour, side, following - 1)

    def edge_id(self, a: int, b: int) -> int:
        if a == b:
            raise ValueError("loop has no edge variable")
        return self.edge[tuple(sorted((a, b)))]


@dataclass
class Expected:
    clauses: Counter[Clause]
    families: Counter[str]

    @classmethod
    def empty(cls) -> "Expected":
        return cls(Counter(), Counter())

    def add(self, family: str, literals: list[int] | tuple[int, ...]) -> None:
        self.clauses[canonical_clause(literals)] += 1
        self.families[family] += 1


def derive_partitions(order: int) -> set[tuple[int, int, int]]:
    """Derive all normalized class sizes from the degree-sum equations."""
    result: set[tuple[int, int, int]] = set()
    for a in range(2, order):
        for b in range(2, a + 1):
            for c in range(2, b + 1):
                if a + b + c != order - 1:
                    continue
                row_sums = (6 * a - 2, 6 * b - 2, 6 * c - 2)
                numerators = (
                    row_sums[0] + row_sums[1] - row_sums[2],
                    row_sums[0] + row_sums[2] - row_sums[1],
                    row_sums[1] + row_sums[2] - row_sums[0],
                )
                if any(value % 2 for value in numerators):
                    continue
                edge_counts = tuple(value // 2 for value in numerators)
                capacities = (a * b, a * c, b * c)
                if all(0 <= value <= capacity for value, capacity in zip(edge_counts, capacities)):
                    result.add((a, b, c))
    return result


def add_at_least_two(expected: Expected, family: str, values: list[int]) -> None:
    for omitted in range(len(values)):
        expected.add(family, values[:omitted] + values[omitted + 1 :])


def build_expected(
    variables: Variables, partition: tuple[int, int, int], cuts: list[str]
) -> Expected:
    order = variables.order
    if partition not in derive_partitions(order):
        raise ValueError(f"partition {partition} is not a derived order-{order} case")
    expected = Expected.empty()

    # Exactly six of the order-1 potential neighbours are selected.
    for vertex in range(order):
        incident = [
            variables.edge_id(vertex, other)
            for other in range(order)
            if other != vertex
        ]
        for chosen in itertools.combinations(incident, 7):
            expected.add("degree_at_most_6", [-value for value in chosen])
        for chosen in itertools.combinations(incident, order - 6):
            expected.add("degree_at_least_6", list(chosen))

    for deleted in range(order):
        # Exactly one witness colour at each surviving vertex.
        for vertex in range(order):
            if vertex == deleted:
                continue
            colours = [variables.colour[(deleted, vertex, name)] for name in range(3)]
            expected.add("witness_at_least_one_colour", colours)
            for left, right in itertools.combinations(colours, 2):
                expected.add("witness_at_most_one_colour", [-left, -right])

        # Selected edges not incident with the deletion are bichromatic.
        for high in range(1, order):
            for low in range(high):
                if deleted in (low, high):
                    continue
                edge = variables.edge_id(low, high)
                for name in range(3):
                    expected.add(
                        "witness_properness",
                        [
                            -edge,
                            -variables.colour[(deleted, low, name)],
                            -variables.colour[(deleted, high, name)],
                        ],
                    )

        # y iff (deleted--vertex is an edge and vertex has this colour), with
        # at least two neighbours in each witness colour.
        for name in range(3):
            witnesses: list[int] = []
            for vertex in range(order):
                if vertex == deleted:
                    continue
                y = variables.neighbour_colour[(deleted, vertex, name)]
                edge = variables.edge_id(deleted, vertex)
                colour = variables.colour[(deleted, vertex, name)]
                expected.add("neighbour_colour_forward_edge", [-y, edge])
                expected.add("neighbour_colour_forward_colour", [-y, colour])
                expected.add("neighbour_colour_reverse", [y, -edge, -colour])
                witnesses.append(y)
            add_at_least_two(expected, "neighbour_each_colour_at_least_2", witnesses)

    # Existential bipartitions of all induced open neighbourhoods.
    for centre in range(order):
        for high in range(1, order):
            for low in range(high):
                if centre in (low, high):
                    continue
                common = [
                    -variables.edge_id(centre, low),
                    -variables.edge_id(centre, high),
                    -variables.edge_id(low, high),
                ]
                left_side = variables.side[(centre, low)]
                right_side = variables.side[(centre, high)]
                expected.add("neighbourhood_bipartite_positive", common + [left_side, right_side])
                expected.add("neighbourhood_bipartite_negative", common + [-left_side, -right_side])

    # Normalize N(0) to vertices 1,...,6.
    for vertex in range(1, order):
        edge = variables.edge_id(0, vertex)
        expected.add("root_neighbourhood", [edge if vertex <= 6 else -edge])

    # Fix the selected colouring of G-0: paired neighbours, then consecutive
    # non-neighbour tails of the requested class sizes.
    for vertex in range(1, 7):
        expected.add(
            "root_partition",
            [variables.colour[(0, vertex, (vertex - 1) // 2)]],
        )
    next_non_neighbour = 7
    for name, size in enumerate(partition):
        for _ in range(size - 2):
            expected.add(
                "root_partition",
                [variables.colour[(0, next_non_neighbour, name)]],
            )
            next_non_neighbour += 1
    if next_non_neighbour != order:
        raise AssertionError("root partition did not consume all vertices")

    # One colour-name anchor for each independent deletion witness.
    for deleted in range(order):
        anchor = 1 if deleted == 0 else 0
        expected.add("witness_colour_anchor", [variables.colour[(deleted, anchor, 0)]])

    # Optional persisted full-colouring cuts, each requiring at least two
    # selected monochromatic graph edges.
    for encoded in cuts:
        monochromatic = [
            variables.edge_id(low, high)
            for high in range(1, order)
            for low in range(high)
            if encoded[low] == encoded[high]
        ]
        add_at_least_two(expected, "lazy_minimum_2_monochromatic", monochromatic)

    return expected


def parse_cuts(path: Path | None, order: int) -> list[str]:
    if path is None:
        return []
    result: list[str] = []
    seen: set[str] = set()
    for line_number, raw_line in enumerate(path.read_text().splitlines(), 1):
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        fields = line.split()
        if len(fields) != 4 or fields[:3] != ["CUT", str(order), "2"]:
            raise ValueError(f"{path}:{line_number}: malformed cut")
        encoded = fields[3]
        if len(encoded) != order or any(value not in "012" for value in encoded):
            raise ValueError(f"{path}:{line_number}: malformed colouring")
        if encoded in seen:
            raise ValueError(f"{path}:{line_number}: duplicate colouring")
        seen.add(encoded)
        result.append(encoded)
    return result


def parse_dimacs(path: Path) -> tuple[int, int, Counter[Clause]]:
    declared_variables: int | None = None
    declared_clauses: int | None = None
    clauses: Counter[Clause] = Counter()
    count = 0
    pending: list[int] = []
    with path.open() as stream:
        for line_number, raw_line in enumerate(stream, 1):
            line = raw_line.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("p"):
                fields = line.split()
                if len(fields) != 4 or fields[:2] != ["p", "cnf"]:
                    raise ValueError(f"{path}:{line_number}: malformed header")
                if declared_variables is not None:
                    raise ValueError(f"{path}:{line_number}: duplicate header")
                declared_variables, declared_clauses = map(int, fields[2:])
                continue
            if declared_variables is None:
                raise ValueError(f"{path}:{line_number}: clause before header")
            for field in line.split():
                literal = int(field)
                if literal:
                    pending.append(literal)
                    continue
                if not pending:
                    raise ValueError(f"{path}:{line_number}: empty clause")
                if max(map(abs, pending)) > declared_variables:
                    raise ValueError(f"{path}:{line_number}: literal outside header range")
                clauses[canonical_clause(pending)] += 1
                count += 1
                pending = []
    if declared_variables is None or declared_clauses is None:
        raise ValueError(f"{path}: missing header")
    if pending:
        raise ValueError(f"{path}: unterminated final clause")
    if count != declared_clauses:
        raise ValueError(f"{path}: header says {declared_clauses}, parsed {count}")
    return declared_variables, declared_clauses, clauses


def cardinality_schema_self_check() -> None:
    # Independent small-width exhaustive checks of the three combinational
    # schemas used above.
    values = list(range(8))
    at_most_six = [set(chosen) for chosen in itertools.combinations(values, 7)]
    at_least_six = [set(chosen) for chosen in itertools.combinations(values, 3)]
    at_least_two = [set(values[:i] + values[i + 1 :]) for i in range(len(values))]
    for bits in itertools.product((False, True), repeat=8):
        true = {index for index, bit in enumerate(bits) if bit}
        if all(not clause <= true for clause in at_most_six) != (len(true) <= 6):
            raise AssertionError("at-most-six schema failed")
        if all(bool(clause & true) for clause in at_least_six) != (len(true) >= 6):
            raise AssertionError("at-least-six schema failed")
        if all(bool(clause & true) for clause in at_least_two) != (len(true) >= 2):
            raise AssertionError("at-least-two schema failed")


def parse_partition(text: str) -> tuple[int, int, int]:
    values = tuple(int(field) for field in text.split(","))
    if len(values) != 3 or tuple(sorted(values, reverse=True)) != values:
        raise ValueError("partition must be three nonincreasing integers")
    return values  # type: ignore[return-value]


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--order", type=int, required=True)
    parser.add_argument("--partition", required=True)
    parser.add_argument("--cnf", type=Path, required=True)
    parser.add_argument("--cuts", type=Path)
    arguments = parser.parse_args()

    cardinality_schema_self_check()
    variables = Variables.allocate(arguments.order)
    partition = parse_partition(arguments.partition)
    cuts = parse_cuts(arguments.cuts, arguments.order)
    expected = build_expected(variables, partition, cuts)
    declared_variables, declared_clauses, actual = parse_dimacs(arguments.cnf)
    if declared_variables != variables.count:
        raise ValueError(
            f"expected {variables.count} variables, got {declared_variables}"
        )
    missing = expected.clauses - actual
    unexpected = actual - expected.clauses
    if missing or unexpected:
        raise ValueError(
            f"clause mismatch: missing={sum(missing.values())} "
            f"unexpected={sum(unexpected.values())} "
            f"samples={next(iter(missing.items()), None)},"
            f"{next(iter(unexpected.items()), None)}"
        )
    if declared_clauses != sum(expected.families.values()):
        raise AssertionError("family counts do not sum to DIMACS count")
    print(
        json.dumps(
            {
                "cnf": str(arguments.cnf),
                "order": arguments.order,
                "partition": list(partition),
                "complete_partition_set": [
                    list(item) for item in sorted(derive_partitions(arguments.order), reverse=True)
                ],
                "variables": declared_variables,
                "clauses": declared_clauses,
                "cuts": len(cuts),
                "cardinality_schemas_truth_table_checked": True,
                "clause_multiset_exact": True,
                "families": dict(sorted(expected.families.items())),
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
