#!/usr/bin/env python3
"""Add sound generator lex leaders for a fixed root-colour partition.

The paired root neighbours are labelled (1,2), (3,4), (5,6).  Remaining
vertices are assigned consecutively to the three root colour classes.  The
base formula is invariant under permutations within the neighbour pairs,
within each non-neighbour tail, and between equal-sized colour classes.
"""

from __future__ import annotations

import argparse
import itertools
from pathlib import Path


def edge_var(a: int, b: int) -> int:
    if a > b:
        a, b = b, a
    return b * (b - 1) // 2 + a + 1


def swap_permutation(n: int, left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    assert len(left) == len(right)
    p = list(range(n))
    for a, b in zip(left, right):
        p[a], p[b] = b, a
    assert sorted(p) == list(range(n))
    return tuple(p)


def classes_for(n: int, sizes: tuple[int, int, int]) -> tuple[tuple[int, ...], ...]:
    tails: list[tuple[int, ...]] = []
    next_vertex = 7
    for size in sizes:
        tail = tuple(range(next_vertex, next_vertex + size - 2))
        tails.append(tail)
        next_vertex += size - 2
    if next_vertex != n:
        raise ValueError("partition does not sum to n-1")
    pairs = ((1, 2), (3, 4), (5, 6))
    return tuple(pairs[i] + tails[i] for i in range(3))


def generators(n: int, classes: tuple[tuple[int, ...], ...]) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    for cls in classes:
        out.append(swap_permutation(n, (cls[0],), (cls[1],)))
        tail = cls[2:]
        for i in range(len(tail) - 1):
            out.append(swap_permutation(n, (tail[i],), (tail[i + 1],)))
    for i in range(2):
        if len(classes[i]) == len(classes[i + 1]):
            out.append(swap_permutation(n, classes[i], classes[i + 1]))
    if len(set(out)) != len(out):
        raise AssertionError("duplicate symmetry generator")
    return out


def permute_support(n: int, support: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    p = list(range(n))
    for source_position, target_position in enumerate(q):
        p[support[source_position]] = support[target_position]
    assert sorted(p) == list(range(n))
    return tuple(p)


def factor_actions(n: int, classes: tuple[tuple[int, ...], ...]) -> list[tuple[int, ...]]:
    """All nonidentity actions in each direct factor, one factor at a time."""
    out: set[tuple[int, ...]] = set()
    ident = tuple(range(n))
    for cls in classes:
        for support in (cls[:2], cls[2:]):
            for q in itertools.permutations(range(len(support))):
                p = permute_support(n, support, q)
                if p != ident:
                    out.add(p)
    by_size: dict[int, list[int]] = {}
    for index, cls in enumerate(classes):
        by_size.setdefault(len(cls), []).append(index)
    for indices in by_size.values():
        for q in itertools.permutations(range(len(indices))):
            if q == tuple(range(len(indices))):
                continue
            p = list(range(n))
            for source_position, target_position in enumerate(q):
                source = classes[indices[source_position]]
                target = classes[indices[target_position]]
                for a, b in zip(source, target):
                    p[a] = b
            assert sorted(p) == list(range(n))
            out.add(tuple(p))
    return sorted(out)


def lex_clauses(
    coordinates: tuple[tuple[int, int], ...], p: tuple[int, ...], next_var: int
) -> tuple[list[tuple[int, ...]], int]:
    pairs = [
        (edge_var(a, b), edge_var(p[a], p[b]))
        for a, b in coordinates
        if edge_var(a, b) != edge_var(p[a], p[b])
    ]
    if not pairs:
        raise AssertionError("generator fixes every coordinate")
    clauses: list[tuple[int, ...]] = []
    prefix: int | None = None
    for index, (x, y) in enumerate(pairs):
        clauses.append((-x, y) if prefix is None else (-prefix, -x, y))
        if index + 1 == len(pairs):
            break
        new_prefix = next_var
        next_var += 1
        if prefix is None:
            clauses.extend(
                ((-new_prefix, -x, y), (-new_prefix, x, -y),
                 (new_prefix, x, y), (new_prefix, -x, -y))
            )
        else:
            clauses.extend(
                ((-new_prefix, prefix), (-new_prefix, -x, y),
                 (-new_prefix, x, -y), (-prefix, x, y, new_prefix),
                 (-prefix, -x, -y, new_prefix))
            )
        prefix = new_prefix
    return clauses, next_var


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("base", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--order", type=int, required=True)
    parser.add_argument("--partition", required=True)
    parser.add_argument("--mode", choices=("generators", "factors"), default="generators")
    args = parser.parse_args()
    sizes = tuple(int(x) for x in args.partition.split(","))
    if len(sizes) != 3 or tuple(sorted(sizes, reverse=True)) != sizes:
        raise ValueError("partition must be three nonincreasing integers")
    sizes = sizes  # type: ignore[assignment]
    classes = classes_for(args.order, sizes)
    class_of = {v: i for i, cls in enumerate(classes) for v in cls}
    coordinates = tuple(
        (a, b)
        for a in range(1, args.order)
        for b in range(a + 1, args.order)
        if class_of[a] != class_of[b]
    )

    lines = args.base.read_text().splitlines()
    headers = [i for i, line in enumerate(lines) if line.startswith("p cnf ")]
    if len(headers) != 1:
        raise ValueError("expected exactly one DIMACS header")
    h = headers[0]
    _, _, variables_text, clauses_text = lines[h].split()
    variables, declared_clauses = int(variables_text), int(clauses_text)
    actual_clauses = sum(
        bool(line) and not line.startswith("c") and not line.startswith("p ")
        for line in lines
    )
    if actual_clauses != declared_clauses:
        raise ValueError("DIMACS clause count mismatch")

    appended: list[tuple[int, ...]] = []
    next_var = variables + 1
    actions = generators(args.order, classes) if args.mode == "generators" else factor_actions(args.order, classes)
    for p in actions:
        new, next_var = lex_clauses(coordinates, p, next_var)
        appended.extend(new)
    lines[h] = f"p cnf {next_var - 1} {declared_clauses + len(appended)}"
    if args.mode == "generators":
        comment = (
            f"c root symmetry order={args.order} partition={args.partition} "
            f"generators={len(actions)} coordinates={len(coordinates)}"
        )
    else:
        comment = (
            f"c root symmetry order={args.order} partition={args.partition} "
            f"mode={args.mode} actions={len(actions)} coordinates={len(coordinates)}"
        )
    lines.insert(h, comment)
    with args.output.open("w") as out:
        for line in lines:
            out.write(line + "\n")
        for clause in appended:
            out.write(" ".join(map(str, clause)) + " 0\n")
    print(
        f"order={args.order} partition={args.partition} "
        f"mode={args.mode} actions={len(actions)} coordinates={len(coordinates)} "
        f"new_variables={next_var - 1 - variables} new_clauses={len(appended)} "
        f"variables={next_var - 1} clauses={declared_clauses + len(appended)}"
    )


if __name__ == "__main__":
    main()
