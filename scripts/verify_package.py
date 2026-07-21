#!/usr/bin/env python3
"""Verify hashes, encodings, regeneration, and optional UNSAT proofs."""

from __future__ import annotations

import argparse
import hashlib
import json
import shlex
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        while block := stream.read(1024 * 1024):
            digest.update(block)
    return digest.hexdigest()


def run(
    command: list[str], expect_verified: bool = False, verbose: bool = False
) -> None:
    result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
    combined = result.stdout + result.stderr
    if verbose:
        print(f"$ {shlex.join(command)}")
        if result.stdout:
            print(result.stdout, end="" if result.stdout.endswith("\n") else "\n")
        if result.stderr:
            print("[stderr]")
            print(result.stderr, end="" if result.stderr.endswith("\n") else "\n")
        print(f"[exit_status={result.returncode}]")
    if result.returncode != 0:
        raise RuntimeError(
            f"command failed ({result.returncode}): {' '.join(command)}\n{combined[-4000:]}"
        )
    if expect_verified and "VERIFIED" not in combined:
        raise RuntimeError(f"checker did not report VERIFIED: {' '.join(command)}")


def compare_files(left: Path, right: Path) -> None:
    if left.read_bytes() != right.read_bytes():
        raise AssertionError(f"byte mismatch: {left} != {right}")


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--proofs", choices=("none", "lrat", "drat", "all"), default="none"
    )
    parser.add_argument(
        "--regenerate", action="store_true", help="regenerate every CNF and compare bytes"
    )
    parser.add_argument(
        "--verbose", action="store_true", help="print every child command and its full output"
    )
    args = parser.parse_args()

    manifest = json.loads((ROOT / "cases.json").read_text())
    cases = manifest["cases"]
    print(f"cases={len(cases)}")

    # Bind every mathematical case to its exact base, proof CNF, DRAT, and LRAT.
    for case in cases:
        proof_cnf = ROOT / case["proof_cnf"]
        base_cnf = ROOT / case["base_cnf"]
        expected_base = case.get("base_sha256", case["cnf_sha256"])
        checks = (
            (base_cnf, expected_base),
            (proof_cnf, case["cnf_sha256"]),
            (ROOT / case["drat"], case["drat_sha256"]),
            (ROOT / case["lrat"], case["lrat_sha256"]),
        )
        for path, expected in checks:
            actual = sha256(path)
            if actual != expected:
                raise AssertionError(f"SHA-256 mismatch for {path}: {actual} != {expected}")

    print("case_hashes=verified")

    # The independent base verifier derives the complete partition list,
    # reallocates every variable, and reconstructs every base clause family.
    for case in cases:
        partition = ",".join(map(str, case["partition"]))
        run(
            [
                "python3",
                "scripts/verify_base_cnf.py",
                "--order",
                str(case["order"]),
                "--partition",
                partition,
                "--cnf",
                case["base_cnf"],
            ],
            verbose=args.verbose,
        )
    print("base_encodings=verified")

    # Independently reconstruct each nontrivial symmetry appendix.
    for case in cases:
        partition = ",".join(map(str, case["partition"]))
        if case["symmetry"] == "n16_factors":
            run(
                [
                    "python3",
                    "scripts/verify_symmetry_n16_555.py",
                    "--base",
                    case["base_cnf"],
                    "--augmented",
                    case["proof_cnf"],
                ],
                verbose=args.verbose,
            )
        elif case["symmetry"] == "n17_generators":
            run(
                [
                    "python3",
                    "scripts/verify_symmetry_n17.py",
                    "--order",
                    str(case["order"]),
                    "--partition",
                    partition,
                    "--base",
                    case["base_cnf"],
                    "--augmented",
                    case["proof_cnf"],
                ],
                verbose=args.verbose,
            )
    print("symmetry_encodings=verified")

    if args.regenerate:
        with tempfile.TemporaryDirectory(prefix="dirac944-release-") as temporary:
            temp = Path(temporary)
            for index, case in enumerate(cases):
                partition = ",".join(map(str, case["partition"]))
                regenerated_base = temp / f"base-{index}.cnf"
                run(
                    [
                        "python3",
                        "scripts/generate_base_cnf.py",
                        "--order",
                        str(case["order"]),
                        "--partition",
                        partition,
                        "--output",
                        str(regenerated_base),
                    ],
                    verbose=args.verbose,
                )
                compare_files(regenerated_base, ROOT / case["base_cnf"])

                if case["symmetry"] is None:
                    continue
                regenerated_proof = temp / f"proof-{index}.cnf"
                if case["symmetry"] == "n16_factors":
                    command = [
                        "python3",
                        "scripts/add_symmetry_n16_555.py",
                        str(regenerated_base),
                        str(regenerated_proof),
                        "--mode",
                        "factors",
                    ]
                else:
                    command = [
                        "python3",
                        "scripts/add_symmetry_n17.py",
                        str(regenerated_base),
                        str(regenerated_proof),
                        "--order",
                        str(case["order"]),
                        "--partition",
                        partition,
                    ]
                run(command, verbose=args.verbose)
                compare_files(regenerated_proof, ROOT / case["proof_cnf"])
        print("byte_regeneration=verified")

    drat_trim = str(ROOT / "tools/drat-trim/drat-trim")
    lrat_check = str(ROOT / "tools/drat-trim/lrat-check")
    if args.proofs in ("drat", "all"):
        for case in cases:
            run(
                [drat_trim, case["proof_cnf"], case["drat"]],
                expect_verified=True,
                verbose=args.verbose,
            )
        print("drat_proofs=verified")
    if args.proofs in ("lrat", "all"):
        for case in cases:
            run(
                [lrat_check, case["proof_cnf"], case["lrat"]],
                expect_verified=True,
                verbose=args.verbose,
            )
        print("lrat_proofs=verified")

    print("status=VERIFIED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
