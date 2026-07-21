#!/usr/bin/env python3
"""Append sound lex-leader clauses for the n=16, 5+5+5 root partition.

The base encoding fixes vertex 0, its neighbours, and one 3-colouring of G-0:

    ({1,2,7,8,9}, {3,4,10,11,12}, {5,6,13,14,15}).

Within each class, the two neighbours of 0 and the three non-neighbours of 0
may be permuted.  The three equal-sized classes may also be permuted.  These
permutations preserve the projected set of graph solutions (the existential
colouring witnesses are relabelled, and class permutations also rename their
three colours).  A lexicographically least graph in every orbit satisfies all
the lex-leader constraints emitted here.

Modes:
  factors  all nonidentity elements of each direct factor separately (default)
  generators  a small generating set only
  full  every nonidentity element of the 10,368-element group
"""

from __future__ import annotations

import argparse
import itertools
from pathlib import Path


CLASSES = ((1, 2, 7, 8, 9), (3, 4, 10, 11, 12), (5, 6, 13, 14, 15))
NEIGHBOURS = tuple(c[:2] for c in CLASSES)
NONNEIGHBOURS = tuple(c[2:] for c in CLASSES)


def edge_var(a: int, b: int) -> int:
    """Match the C++ allocation: j=1..n-1, i=0..j-1, starting at 1."""
    if a > b:
        a, b = b, a
    assert 0 <= a < b < 16
    return b * (b - 1) // 2 + a + 1


FREE_EDGES = tuple(
    (a, b)
    for a in range(1, 16)
    for b in range(a + 1, 16)
    if next(i for i, c in enumerate(CLASSES) if a in c)
    != next(i for i, c in enumerate(CLASSES) if b in c)
)
assert len(FREE_EDGES) == 75
assert len({edge_var(*e) for e in FREE_EDGES}) == 75


def identity() -> tuple[int, ...]:
    return tuple(range(16))


def make_permutation(
    class_perm: tuple[int, int, int],
    neighbour_perms: tuple[tuple[int, int], ...],
    nonneighbour_perms: tuple[tuple[int, int, int], ...],
) -> tuple[int, ...]:
    p = list(range(16))
    for source_class in range(3):
        target_class = class_perm[source_class]
        for source_pos, target_pos in enumerate(neighbour_perms[source_class]):
            p[NEIGHBOURS[source_class][source_pos]] = NEIGHBOURS[target_class][target_pos]
        for source_pos, target_pos in enumerate(nonneighbour_perms[source_class]):
            p[NONNEIGHBOURS[source_class][source_pos]] = NONNEIGHBOURS[target_class][target_pos]
    assert sorted(p) == list(range(16))
    return tuple(p)


def factor_permutations() -> list[tuple[int, ...]]:
    out: set[tuple[int, ...]] = set()
    ident2 = (0, 1)
    ident3 = (0, 1, 2)
    ident_classes = (0, 1, 2)
    for c in range(3):
        for q in itertools.permutations(range(2)):
            if q == ident2:
                continue
            qs2 = [ident2] * 3
            qs2[c] = q
            out.add(make_permutation(ident_classes, tuple(qs2), (ident3,) * 3))
        for q in itertools.permutations(range(3)):
            if q == ident3:
                continue
            qs3 = [ident3] * 3
            qs3[c] = q
            out.add(make_permutation(ident_classes, (ident2,) * 3, tuple(qs3)))
    for q in itertools.permutations(range(3)):
        if q != ident_classes:
            out.add(make_permutation(q, (ident2,) * 3, (ident3,) * 3))
    return sorted(out)


def generator_permutations() -> list[tuple[int, ...]]:
    wanted: list[tuple[int, ...]] = []
    ident2 = (0, 1)
    ident3 = (0, 1, 2)
    ident_classes = (0, 1, 2)
    for c in range(3):
        qs2 = [ident2] * 3
        qs2[c] = (1, 0)
        wanted.append(make_permutation(ident_classes, tuple(qs2), (ident3,) * 3))
        for q in ((1, 0, 2), (0, 2, 1)):
            qs3 = [ident3] * 3
            qs3[c] = q
            wanted.append(make_permutation(ident_classes, (ident2,) * 3, tuple(qs3)))
    for q in ((1, 0, 2), (0, 2, 1)):
        wanted.append(make_permutation(q, (ident2,) * 3, (ident3,) * 3))
    assert len(set(wanted)) == 11
    return wanted


def full_group() -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    p2 = tuple(itertools.permutations(range(2)))
    p3 = tuple(itertools.permutations(range(3)))
    for cp in itertools.permutations(range(3)):
        for nps in itertools.product(p2, repeat=3):
            for xps in itertools.product(p3, repeat=3):
                p = make_permutation(cp, nps, xps)
                if p != identity():
                    out.append(p)
    assert len(out) == 10367
    assert len(set(out)) == len(out)
    return out


def lex_clauses(p: tuple[int, ...], next_var: int) -> tuple[list[tuple[int, ...]], int]:
    """Encode adjacency-vector <=lex its image, with false < true."""
    pairs = []
    for a, b in FREE_EDGES:
        x = edge_var(a, b)
        y = edge_var(p[a], p[b])
        if x != y:
            pairs.append((x, y))
    assert pairs

    clauses: list[tuple[int, ...]] = []
    prefix: int | None = None  # None denotes the constant true.
    for index, (x, y) in enumerate(pairs):
        # If all earlier compared bits agree, the first difference cannot be 1,0.
        clauses.append((-x, y) if prefix is None else (-prefix, -x, y))
        if index + 1 == len(pairs):
            break
        new_prefix = next_var
        next_var += 1
        if prefix is None:
            # new_prefix iff (x iff y).
            clauses.extend(
                (
                    (-new_prefix, -x, y),
                    (-new_prefix, x, -y),
                    (new_prefix, x, y),
                    (new_prefix, -x, -y),
                )
            )
        else:
            # new_prefix iff prefix and (x iff y).
            clauses.extend(
                (
                    (-new_prefix, prefix),
                    (-new_prefix, -x, y),
                    (-new_prefix, x, -y),
                    (-prefix, x, y, new_prefix),
                    (-prefix, -x, -y, new_prefix),
                )
            )
        prefix = new_prefix
    return clauses, next_var


def read_header(path: Path) -> tuple[int, int, list[str]]:
    lines = path.read_text().splitlines()
    header_indices = [i for i, line in enumerate(lines) if line.startswith("p cnf ")]
    if len(header_indices) != 1:
        raise ValueError("expected exactly one DIMACS header")
    fields = lines[header_indices[0]].split()
    if len(fields) != 4:
        raise ValueError("malformed DIMACS header")
    variables, clauses = map(int, fields[2:])
    actual = sum(bool(line) and not line.startswith("c") and not line.startswith("p ") for line in lines)
    if actual != clauses:
        raise ValueError(f"header says {clauses} clauses but found {actual}")
    return variables, clauses, lines


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("base", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--mode", choices=("generators", "factors", "full"), default="factors")
    args = parser.parse_args()

    variables, old_clause_count, lines = read_header(args.base)
    if variables < 120:
        raise ValueError("base CNF does not contain the expected edge variables")
    permutations = {
        "generators": generator_permutations,
        "factors": factor_permutations,
        "full": full_group,
    }[args.mode]()

    new_clauses: list[tuple[int, ...]] = []
    next_var = variables + 1
    for p in permutations:
        emitted, next_var = lex_clauses(p, next_var)
        new_clauses.extend(emitted)

    header_index = next(i for i, line in enumerate(lines) if line.startswith("p cnf "))
    lines[header_index] = f"p cnf {next_var - 1} {old_clause_count + len(new_clauses)}"
    lines.insert(header_index, f"c 555 lex leaders mode={args.mode} permutations={len(permutations)}")
    with args.output.open("w") as out:
        for line in lines:
            out.write(line + "\n")
        for clause in new_clauses:
            out.write(" ".join(map(str, clause)) + " 0\n")
    print(
        f"mode={args.mode} permutations={len(permutations)} "
        f"new_variables={next_var - 1 - variables} new_clauses={len(new_clauses)} "
        f"output_variables={next_var - 1} output_clauses={old_clause_count + len(new_clauses)}"
    )


if __name__ == "__main__":
    main()
