#!/usr/bin/env python3
"""Generate the exact zero-cut base CNFs used in the order-16/17 proof.

The formula contains only necessary conditions for a simple 6-regular
(4,1)-graph.  Its variable allocation, clause order, literal order, DIMACS
comment, and whitespace reproduce the certified base artifacts byte for byte.
"""

from __future__ import annotations

import argparse
import itertools
from pathlib import Path


Clause = tuple[int, ...]


def derive_partitions(order: int) -> set[tuple[int, int, int]]:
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
                cross_edges = tuple(value // 2 for value in numerators)
                capacities = (a * b, a * c, b * c)
                if all(0 <= value <= cap for value, cap in zip(cross_edges, capacities)):
                    result.add((a, b, c))
    return result


def parse_partition(text: str) -> tuple[int, int, int]:
    values = tuple(int(field) for field in text.split(","))
    if len(values) != 3 or tuple(sorted(values, reverse=True)) != values:
        raise ValueError("partition must contain three nonincreasing integers")
    return values  # type: ignore[return-value]


class Formula:
    def __init__(self, order: int, partition: tuple[int, int, int]) -> None:
        if order not in (16, 17):
            raise ValueError("this release certifies only orders 16 and 17")
        if partition not in derive_partitions(order):
            raise ValueError(f"partition {partition} is not an order-{order} case")
        self.n = order
        self.partition = partition
        self.next_variable = 1
        self.edge: dict[tuple[int, int], int] = {}
        self.colour: dict[tuple[int, int, int], int] = {}
        self.neighbour_colour: dict[tuple[int, int, int], int] = {}
        self.side: dict[tuple[int, int], int] = {}
        self.clauses: list[Clause] = []
        self.allocate_variables()
        self.add_clauses()

    def fresh(self) -> int:
        value = self.next_variable
        self.next_variable += 1
        return value

    def allocate_variables(self) -> None:
        for high in range(1, self.n):
            for low in range(high):
                self.edge[(low, high)] = self.fresh()
        for deleted in range(self.n):
            for vertex in range(self.n):
                if vertex == deleted:
                    continue
                for colour in range(3):
                    self.colour[(deleted, vertex, colour)] = self.fresh()
        for deleted in range(self.n):
            for vertex in range(self.n):
                if vertex == deleted:
                    continue
                for colour in range(3):
                    self.neighbour_colour[(deleted, vertex, colour)] = self.fresh()
        for centre in range(self.n):
            for vertex in range(self.n):
                if vertex != centre:
                    self.side[(centre, vertex)] = self.fresh()

    @property
    def variables(self) -> int:
        return self.next_variable - 1

    def edge_id(self, a: int, b: int) -> int:
        return self.edge[tuple(sorted((a, b)))]

    def add(self, literals: list[int] | tuple[int, ...]) -> None:
        if not literals or 0 in literals:
            raise ValueError("invalid clause")
        self.clauses.append(tuple(literals))

    def add_at_least_two(self, values: list[int]) -> None:
        for omitted in range(len(values)):
            self.add(values[:omitted] + values[omitted + 1 :])

    def add_clauses(self) -> None:
        n = self.n

        # Exactly six incident edges at every vertex.
        for vertex in range(n):
            incident = [self.edge_id(vertex, other) for other in range(n) if other != vertex]
            for chosen in itertools.combinations(incident, 7):
                self.add(tuple(-value for value in chosen))
            for chosen in itertools.combinations(incident, n - 6):
                self.add(chosen)

        # A proper three-colouring witness for every vertex deletion, with at
        # least two neighbours of the deleted vertex in each witness colour.
        for deleted in range(n):
            for vertex in range(n):
                if vertex == deleted:
                    continue
                colours = [self.colour[(deleted, vertex, name)] for name in range(3)]
                self.add(colours)
                for left, right in itertools.combinations(colours, 2):
                    self.add((-left, -right))

            for high in range(1, n):
                for low in range(high):
                    if deleted in (low, high):
                        continue
                    edge = self.edge_id(low, high)
                    for name in range(3):
                        self.add(
                            (
                                -edge,
                                -self.colour[(deleted, low, name)],
                                -self.colour[(deleted, high, name)],
                            )
                        )

            for name in range(3):
                witnesses: list[int] = []
                for vertex in range(n):
                    if vertex == deleted:
                        continue
                    y = self.neighbour_colour[(deleted, vertex, name)]
                    edge = self.edge_id(deleted, vertex)
                    colour = self.colour[(deleted, vertex, name)]
                    self.add((-y, edge))
                    self.add((-y, colour))
                    self.add((y, -edge, -colour))
                    witnesses.append(y)
                self.add_at_least_two(witnesses)

        # An existential bipartition of every induced open neighbourhood.
        for centre in range(n):
            for high in range(1, n):
                for low in range(high):
                    if centre in (low, high):
                        continue
                    common = (
                        -self.edge_id(centre, low),
                        -self.edge_id(centre, high),
                        -self.edge_id(low, high),
                    )
                    left = self.side[(centre, low)]
                    right = self.side[(centre, high)]
                    self.add(common + (left, right))
                    self.add(common + (-left, -right))

        # Normalize the root neighbourhood to {1,...,6}.
        for vertex in range(1, n):
            edge = self.edge_id(0, vertex)
            self.add((edge if vertex <= 6 else -edge,))

        # Normalize one colouring of G-0 to the selected root partition.
        for vertex in range(1, 7):
            self.add((self.colour[(0, vertex, (vertex - 1) // 2)],))
        next_non_neighbour = 7
        for name, size in enumerate(self.partition):
            for _ in range(size - 2):
                self.add((self.colour[(0, next_non_neighbour, name)],))
                next_non_neighbour += 1
        if next_non_neighbour != n:
            raise AssertionError("root partition did not consume every vertex")

        # Fix one colour name in each otherwise independent deletion witness.
        for deleted in range(n):
            anchor = 1 if deleted == 0 else 0
            self.add((self.colour[(deleted, anchor, 0)],))

    def write(self, path: Path) -> None:
        with path.open("w", newline="\n") as stream:
            stream.write(
                f"c Dirac-Erdos 944, order {self.n}, 6-regular, min_mono 2\n"
            )
            stream.write(f"p cnf {self.variables} {len(self.clauses)}\n")
            for clause in self.clauses:
                stream.write("".join(f"{literal} " for literal in clause) + "0\n")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--order", type=int, required=True, choices=(16, 17))
    parser.add_argument("--partition", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    partition = parse_partition(args.partition)
    formula = Formula(args.order, partition)
    formula.write(args.output)
    print(
        f"order={args.order} partition={args.partition} "
        f"variables={formula.variables} clauses={len(formula.clauses)} "
        f"output={args.output}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
